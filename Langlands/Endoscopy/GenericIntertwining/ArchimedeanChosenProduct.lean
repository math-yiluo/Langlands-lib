import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRatioTransport
import Langlands.Endoscopy.GenericIntertwining.LiftScalarProof

/-! # Products of smooth normalized operators with chosen representatives -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Analysis.Meromorphic
open scoped Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.CompactLabel

universe u v d i r k x w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S Q : ParabolicPair R} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}

/-- The label with the indicated lift to a fixed target. -/
abbrev atLift (a : WeylLift S Q) (ha : a.rep ∈ R.maximalCompact) : CompactLabel S := ⟨Q, a, ha⟩

/-- Append a specified lift to a compact label, using the exact composite. -/
def follow (j : CompactLabel S) (b : WeylLift j.pair Q) (hb : b.rep ∈ R.maximalCompact) :
    CompactLabel S :=
  atLift (j.lift.inverseLift.ratio b) (by
    change b.rep * j.lift.rep⁻¹⁻¹ ∈ R.maximalCompact
    rw [inv_inv]
    exact R.maximalCompact.mul_mem hb j.compact)

theorem ratio_follow (j : CompactLabel S) (b : WeylLift j.pair Q) (hb : b.rep ∈ R.maximalCompact) :
    j.lift.ratio (j.follow b hb).lift = b := by
  apply eq_of_rep
  change b.rep * j.lift.rep⁻¹⁻¹ * j.lift.rep⁻¹ = b.rep
  rw [inv_inv, mul_inv_cancel_right]

/-- A right discrepancy between two representatives with the same target.
Its inverse acts on the source coefficient by the specified scalar. -/
structure RightDefect (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup)
    (a b : WeylLift S Q) where
  z : S.zeroLeviSubgroup
  rep : b.rep = a.rep * (z : G)
  scalar : ℂˣ
  action : ∀ v : σ.Space, σ.action z⁻¹ v = (scalar : ℂ) • v

namespace RightDefect

variable {a b : WeylLift S Q} (e : RightDefect σ a b)
  {ha : a.rep ∈ R.maximalCompact} {hb : b.rep ∈ R.maximalCompact}
  {D : ∀ i j, RatioIntegral σ i j} (h : IntegralSystem D)

private def unitPrefix : Product (unitLift S) a b where
  z := e.z
  rep := by rw [e.rep]; simp [unitLift]
  u _ := 1
  v s := Quotient.out s
  section_u _ := ((unitLift S).subsingleton_domain (carries_unitLift S)).elim _ _
  section_v _ := Quotient.out_eq _
  mem _ _ := by simp

include e in
/-- The split parameters, and hence the directions at the target, agree. -/
theorem same : (labeling S).pos (atLift a ha) = (labeling S).pos (atLift b hb) := by
  have he : b.split Q.regularElement = a.split Q.regularElement :=
    e.unitPrefix.split_eq Q.regularElement
  change {α | α ∈ S.rootDirections.roots ∧ 0 < α (a.split Q.regularElement)} =
    {α | α ∈ S.rootDirections.roots ∧ 0 < α (b.split Q.regularElement)}
  rw [he]

private theorem ratio_rep : (a.ratio b).rep = (a.levi.symm e.z : G) := by
  change b.rep * a.rep⁻¹ = _
  have hm := a.conjM (a.levi.symm e.z)
  rw [ContinuousMulEquiv.apply_symm_apply] at hm
  rw [e.rep, hm]
  group

theorem transport_apply (t : S.ComplexDual)
    (F : Q.normalizedInductionSmooth (a.act σ) (a.parameter t)) (g : G) :
    (h.chamberTransport (e.same (ha := ha) (hb := hb)) t F).val g = (e.scalar : ℂ) • F.val g := by
  rw [h.chamberTransport_apply]
  change F.val (g * (a.ratio b).rep) = _
  rw [e.ratio_rep, Q.apply_mul_of_mem_normalizedInductionSmooth F.property g _
    (a.levi.symm e.z).property]
  change σ.action (a.levi ((a.levi.symm e.z)⁻¹)) (F.val g) = _
  rw [map_inv, ContinuousMulEquiv.apply_symm_apply, e.action]

/-- Identify the two targets by the identity on coefficient-valued sections. -/
def cast (t : S.ComplexDual) :
    (Ind Q (a.act σ) (a.parameter t)).IntertwiningMap (Ind Q (b.act σ) (b.parameter t)) :=
  (↑e.scalar⁻¹ : ℂ) • h.chamberTransport (e.same (ha := ha) (hb := hb)) t

theorem cast_apply (t : S.ComplexDual)
    (F : Q.normalizedInductionSmooth (a.act σ) (a.parameter t)) (g : G) :
    (e.cast (ha := ha) (hb := hb) h t F).val g = F.val g := by
  change (↑e.scalar⁻¹ : ℂ) • (h.chamberTransport (e.same (ha := ha) (hb := hb)) t F).val g = _
  rw [e.transport_apply, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

end RightDefect

namespace Normalization

variable {D : ∀ i j, RatioIntegral σ i j} (A : Normalization D) (h : IntegralSystem D)
  {a b : WeylLift S Q} {ha : a.rep ∈ R.maximalCompact} {hb : b.rep ∈ R.maximalCompact}
  (e : RightDefect σ a b)

/-- Multiply the ratio families by entire scalar factors, retaining the same
regular domains, including every imaginary twist. -/
def withMultiplier (c : CompactLabel S → CompactLabel S → S.ComplexDual → ℂ)
    (hc : ∀ i j, IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) (c i j) Set.univ) :
    RegularSystem (fun i : CompactLabel S => i.pair) (fun i => i.lift.act σ)
      (fun i => i.lift.parameter) where
  op i j t := c i j t • A.system.op i j t
  domain := A.system.domain
  imaginary := A.system.imaginary
  mero i j := (A.system.mero i j).smul fun f hf => by
    simpa only [Set.univ_inter] using (hc i j).mul hf
  continuous i j t ht := by
    let : TopologicalSpace ↥(i.pair.normalizedInductionSmooth (i.lift.act σ) (i.lift.parameter t)) :=
      i.pair.smoothInductionTopology (i.lift.act σ) (i.lift.parameter t)
    apply (j.pair.continuous_smoothInduction_iff (j.lift.act σ) (j.lift.parameter t)).mpr
    intro l
    have he := (j.pair.continuous_smoothInduction_iff (j.lift.act σ) (j.lift.parameter t)).mp
      (A.system.continuous i j t ht) l
    refine (he.const_smul (c i j t)).congr fun F => ?_
    rw [Representation.IntertwiningMap.smul_apply, map_smul]
    rfl

include h in
/-- A multiplier equal to one on the diagonal preserves the identity law. -/
theorem withMultiplier_identity (c : CompactLabel S → CompactLabel S → S.ComplexDual → ℂ)
    (hc : ∀ i j, IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) (c i j) Set.univ)
    (i : CompactLabel S) {t : S.ComplexDual} (ht : t ∈ A.system.domain i i)
    (he : c i i t = 1) :
    (A.withMultiplier c hc).op i i t = Representation.IntertwiningMap.id _ := by
  change c i i t • A.system.op i i t = _
  rw [he, one_smul, A.identity h i ht]

/-- Product on the common regular domain of the three chosen operators. The
physical second lift is the ratio from `j` to the exact endpoint `atLift a ha`;
the chosen endpoint `atLift b hb` differs from the exact one by `e`. -/
theorem product_of_defect (i j : CompactLabel S) {t : S.ComplexDual}
    (hij : t ∈ A.system.domain i j) (hja : t ∈ A.system.domain j (atLift a ha))
    (hib : t ∈ A.system.domain i (atLift b hb)) (κ₁ κ₂ κ : ℂˣ)
    (hk : κ₁ * κ₂ = κ * e.scalar) :
    (κ : ℂ) • A.system.op i (atLift b hb) t =
      (e.cast (ha := ha) (hb := hb) h t).comp
        (((κ₂ : ℂ) • A.system.op j (atLift a ha) t).comp ((κ₁ : ℂ) • A.system.op i j t)) := by
  let B := A.extendTranslations h
  have hs := e.same (ha := ha) (hb := hb)
  have ht : t ∈ B.system.domain (atLift a ha) (atLift b hb) := by
    rw [A.extendTranslations_domain h hs]
    exact Set.mem_univ _
  have hp := B.product_three h i j (atLift a ha) (atLift b hb)
    (A.mem_extendTranslations h hij) (A.mem_extendTranslations h hja) ht
    (A.mem_extendTranslations h hib)
  dsimp only [B] at hp
  rw [A.extendTranslations_op h hs, A.extendTranslations_eq h hij,
    A.extendTranslations_eq h hja, A.extendTranslations_eq h hib] at hp
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  apply Subtype.ext
  funext g
  have he := congrArg (fun L => (L F).val g) hp
  change (h.chamberTransport hs t (A.system.op j (atLift a ha) t (A.system.op i j t F))).val g =
    (A.system.op i (atLift b hb) t F).val g at he
  rw [e.transport_apply] at he
  change (κ : ℂ) • (A.system.op i (atLift b hb) t F).val g =
    (e.cast (ha := ha) (hb := hb) h t ((κ₂ : ℂ) • A.system.op j (atLift a ha) t
      ((κ₁ : ℂ) • A.system.op i j t F))).val g
  rw [e.cast_apply, ← he, map_smul]
  let v := (A.system.op j (atLift a ha) t (A.system.op i j t F)).val g
  change (κ : ℂ) • ((e.scalar : ℂ) • v) = (κ₂ : ℂ) • ((κ₁ : ℂ) • v)
  rw [smul_smul, smul_smul, mul_comm (κ₂ : ℂ), ← Units.val_mul, ← Units.val_mul, hk]

/-- If the chosen endpoint is the starting label, no regularity assumption
on the diagonal family is needed to obtain the inverse law. -/
theorem inverse_of_defect (j : CompactLabel S) {t : S.ComplexDual}
    (hij : t ∈ A.system.domain (atLift b hb) j) (hja : t ∈ A.system.domain j (atLift a ha))
    (κ₁ κ₂ : ℂˣ) (hk : κ₁ * κ₂ = e.scalar) :
    (e.cast (ha := ha) (hb := hb) h t).comp
        (((κ₂ : ℂ) • A.system.op j (atLift a ha) t).comp
          ((κ₁ : ℂ) • A.system.op (atLift b hb) j t)) = Representation.IntertwiningMap.id _ := by
  let B := A.extendTranslations h
  have hs : (labeling S).pos (atLift b hb) = (labeling S).pos (atLift b hb) := rfl
  have ht : t ∈ B.system.domain (atLift b hb) (atLift b hb) := by
    rw [A.extendTranslations_domain h hs]
    exact Set.mem_univ _
  have hp := B.product_of_defect h e (atLift b hb) j (A.mem_extendTranslations h hij)
    (A.mem_extendTranslations h hja) ht κ₁ κ₂ 1 (by rw [one_mul]; exact hk)
  rw [Units.val_one, one_smul, B.identity h _ ht] at hp
  dsimp only [B] at hp
  rw [A.extendTranslations_eq h hij, A.extendTranslations_eq h hja] at hp
  exact hp.symm

open LiftScalar in
/-- The phase identity in the chosen-representative product follows from the
compatibility of the root and determinant data. -/
theorem product_of_factors
    {I : Type i} {U : Type r} {T : Type k} {X : Type x} {V : Type w}
    [AddCommGroup I] [DecidableEq I] [AddCommGroup U] [DecidableEq U]
    [AddCommGroup T] [AddCommGroup X] [AddCommGroup V]
    (F : Factors I U V) (C : LiftScalar.Comparison I T X V) (hF : Compatible F C)
    (he : e.scalar = (C.character C.x).toMul) (i j : CompactLabel S) {t : S.ComplexDual}
    (hij : t ∈ A.system.domain i j) (hja : t ∈ A.system.domain j (atLift a ha))
    (hib : t ∈ A.system.domain i (atLift b hb)) :
    (F.direct : ℂ) • A.system.op i (atLift b hb) t =
      (e.cast (ha := ha) (hb := hb) h t).comp
        (((F.second : ℂ) • A.system.op j (atLift a ha) t).comp
          ((F.first : ℂ) • A.system.op i j t)) :=
  A.product_of_defect h e i j hij hja hib F.first F.second F.direct (by
    rw [he]
    exact liftScalar F C hF)

end Normalization
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.CompactLabel
