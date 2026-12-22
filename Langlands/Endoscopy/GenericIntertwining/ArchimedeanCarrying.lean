import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRegularProduct
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSpecialization

/-! # Weyl integrals for lifts carrying the parabolic -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis.Meromorphic
open MeasureTheory Set
open scoped Manifold _root_.Topology

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R}

namespace WeylLift

def unitLift (P : ParabolicPair R) : WeylLift P P where
  rep := 1
  levi := ContinuousMulEquiv.refl _
  split := LinearEquiv.refl _ _
  conjM _ := by simp
  conjA _ := by simp

theorem carries_unitLift (P : ParabolicPair R) : (unitLift P).Carries where
  radical n := by simp [unitLift]
  rho _ := rfl

variable (w : WeylLift P Q)

def inverseLift : WeylLift Q P where
  rep := w.rep⁻¹
  levi := w.levi.symm
  split := w.split.symm
  conjM m := by
    have h := w.conjM (w.levi.symm m)
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    rw [h]
    group
  conjA X := by
    have h := w.conjA (w.split.symm X)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [h]
    group

theorem carries_inverseLift (hw : w.Carries)
    (hr : ∀ n : radical P, w.rep * (n : G) * w.rep⁻¹ ∈ radical Q) : w.inverseLift.Carries where
  radical n := by simpa only [inverseLift, inv_inv] using hr n
  rho X := by simpa only [inverseLift, LinearEquiv.apply_symm_apply] using
    (hw.rho (w.split.symm X)).symm

theorem subsingleton_domain (hw : w.Carries) : Subsingleton w.domain := by
  constructor
  intro x y
  induction x, y using Quotient.inductionOn₂ with
  | _ m n =>
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    change w.rep⁻¹ * ((n : G) * (m : G)⁻¹) * (w.rep⁻¹)⁻¹ ∈ radical P
    rw [inv_inv]
    exact hw.radical (n * m⁻¹)

variable (σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup) (ν x : P.ComplexDual)

theorem left_unitLift (F : P.normalizedInductionSmooth σ ν) :
    (unitLift P).left σ ν (carries_unitLift P) F = F := by
  apply Subtype.ext
  funext g
  exact congrArg F.val (mul_one g)

/-- On the singleton quotient the mass-one operator is just translation. -/
theorem realizes_left [MeasurableSpace w.domain] (μ : Measure w.domain) [IsProbabilityMeasure μ]
    (hw : w.Carries) : w.Realizes μ (w.left σ ν hw) := by
  let : Subsingleton w.domain := w.subsingleton_domain hw
  intro F g
  have he : w.kernel F g = fun _ => F.val (g * w.rep) := by
    funext z
    rw [Subsingleton.elim z (Quotient.mk _ (1 : radical Q)), kernel_mk]
    simp
  rw [he, integral_const, probReal_univ, one_smul]
  exact ⟨integrable_const _, rfl⟩

theorem inPicture_left (hw : w.Carries) (hk : w.rep ∈ R.maximalCompact)
    (F : P.normalizedInductionSmooth σ x) :
    inPicture x (w.parameter x) (w.left σ ν hw) F = w.left σ x hw F := by
  rw [inPicture_apply, flatTransport_left σ ν x w hw hk, flatTransport_trans,
    flatTransport_self]

/-- For a compact representative the fixed-picture family is constant. -/
def leftFamily (hw : w.Carries) (hk : w.rep ∈ R.maximalCompact) : w.MeromorphicFamily σ x where
  regular := univ
  op t := w.left σ t hw
  mero := by
    intro F _ L
    have he : pictureCoefficient x (w.parameter x) (fun t => w.left σ t hw) F L =
        fun _ => L (Q.normalizedInductionEmbed (w.act σ) (w.parameter x) (w.left σ x hw F)) :=
      funext fun t => by rw [pictureCoefficient, w.inPicture_left σ t x hw hk]
    rw [he]
    exact isMeromorphicOn_const _

theorem fromIntegral_leftFamily [MeasurableSpace w.domain] (μ : Measure w.domain)
    [IsProbabilityMeasure μ] (hw : w.Carries) (hk : w.rep ∈ R.maximalCompact) :
    (w.leftFamily σ x hw hk).FromIntegral μ :=
  fun t _ _ => w.realizes_left σ t μ hw

theorem regularAt_leftFamily (hσ : σ.IsUnitary) (hw : w.Carries) (hk : w.rep ∈ R.maximalCompact) :
    (w.leftFamily σ x hw hk).RegularAt ν :=
  MeromorphicFamily.regularAt_of_mem (mem_univ _) (w.continuous_left hσ hw hk)

theorem eq_left_of_fromIntegral [MeasurableSpace w.domain] {μ : Measure w.domain}
    [IsProbabilityMeasure μ] (hw : w.Carries) {A : w.MeromorphicFamily σ x}
    (hA : A.FromIntegral μ) (hν : ν ∈ A.regular) : A.op ν = w.left σ ν hw := by
  let : Subsingleton w.domain := w.subsingleton_domain hw
  have hi : ∀ t, Integrable (w.weight t) μ := by
    intro t
    have he : w.weight t = fun _ => w.weight t (Quotient.mk _ (1 : radical Q)) :=
      funext fun _ => congrArg _ (Subsingleton.elim _ _)
    rw [he]
    exact integrable_const _
  apply w.unique_realizes _ (w.realizes_left σ ν μ hw)
  apply hA ν hν
  exact interior_maximal (fun t _ => hi t) isOpen_univ (mem_univ _)

/-- A multiplication chart for composing a parabolic transport with its
inverse. The first quotient contributes the identity representative. -/
def inverseProduct (hw : w.Carries) : Product w w.inverseLift (unitLift P) where
  z := 1
  rep := by simp [unitLift, inverseLift]
  u _ := 1
  v t := Quotient.out t
  section_u _ := (w.subsingleton_domain hw).elim _ _
  section_v _ := Quotient.out_eq _
  mem _ _ := by simp

end WeylLift

namespace Product

variable {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S}
  (p : Product a b w) (σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup) (ν : P.ComplexDual)

/-- Composition accounts for the full right zero-Levi discrepancy,
without any centrality assumption on it. -/
theorem join_left (ha : a.Carries) (hb : b.Carries) (hw : w.Carries) :
    p.join (a.left σ ν ha) (b.left (a.act σ) (a.parameter ν) hb) = w.left σ ν hw := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  apply Subtype.ext
  funext g
  change σ.action p.z⁻¹ (F.val (g * b.rep * a.rep)) = F.val (g * w.rep)
  rw [p.rep, ← mul_assoc, ← mul_assoc]
  let m : P.coverM (MonoidHom.id G) := ⟨p.z, p.z.property⟩
  have h := F.property.2 (g * b.rep * a.rep) m 0 1
  rw [P.coverA_id_zero, Subgroup.coe_one, mul_one, mul_one, map_zero, map_zero,
    Complex.ofReal_zero, add_zero, neg_zero, Complex.exp_zero, one_smul] at h
  exact h.symm

end Product

namespace WeylLift

theorem left_inverse (w : WeylLift P Q) (σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) (hw : w.Carries) (hi : w.inverseLift.Carries)
    (F : P.normalizedInductionSmooth σ ν) :
    (w.inverseProduct hw).join (w.left σ ν hw)
      (w.inverseLift.left (w.act σ) (w.parameter ν) hi) F = F := by
  rw [(w.inverseProduct hw).join_left σ ν hw hi (carries_unitLift P), left_unitLift]

variable (w : WeylLift P Q) (σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup)
  (ν : P.ComplexDual) (hw : w.Carries) (hi : w.inverseLift.Carries)

/-- Undo the translation, identifying the twice transported representation
with the original representation by the product correction. -/
def undoLeft : (Ind Q (w.act σ) (w.parameter ν)).IntertwiningMap (Ind P σ ν) :=
  ((w.inverseProduct hw).align σ ν).comp
    (w.inverseLift.left (w.act σ) (w.parameter ν) hi)

theorem undoLeft_apply (F : Q.normalizedInductionSmooth (w.act σ) (w.parameter ν)) (g : G) :
    (w.undoLeft σ ν hw hi F).val g = F.val (g * w.rep⁻¹) := by
  change σ.action (1 : P.zeroLeviSubgroup)⁻¹ (F.val (g * w.rep⁻¹)) = _
  rw [inv_one, map_one]
  rfl

theorem undoLeft_left : Function.LeftInverse (w.undoLeft σ ν hw hi) (w.left σ ν hw) :=
  w.left_inverse σ ν hw hi

theorem left_undoLeft : Function.RightInverse (w.undoLeft σ ν hw hi) (w.left σ ν hw) := by
  intro F
  apply Subtype.ext
  funext g
  rw [left_apply, undoLeft_apply, mul_inv_cancel_right]

theorem continuous_undoLeft (hσ : σ.IsUnitary) (hk : w.rep ∈ R.maximalCompact) :
    Continuous[Q.smoothInductionTopology (w.act σ) (w.parameter ν),
      P.smoothInductionTopology σ ν] (w.undoLeft σ ν hw hi) := by
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth (w.act σ) (w.parameter ν)) :=
    Q.smoothInductionTopology (w.act σ) (w.parameter ν)
  apply ParabolicPair.continuous_smoothInduction_of_compact (w.act σ) (w.parameter ν)
    σ ν (w.act_unitary hσ) hσ (w.undoLeft σ ν hw hi).toLinearMap
  intro k
  simp only [Representation.IntertwiningMap.coe_toLinearMap, undoLeft_apply]
  exact (Q.continuous_normalizedInductionCompactRestriction (w.act σ) (w.parameter ν)).eval
    (continuous_const (y := k * (⟨w.rep, hk⟩ : R.maximalCompact)⁻¹))

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
