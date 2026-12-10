import Langlands.Representation.Plancherel.UnramifiedNormalizedSpecialization
import Langlands.Representation.Plancherel.RationalUnramifiedScalarCancellation
import Langlands.Representation.Jacquet.CharacterAveraging
import Langlands.Representation.Jacquet.CoefficientScalarRestriction
import Langlands.Representation.Jacquet.LocalizationExactnessProof
import Langlands.Representation.Twist.AlgebraProof
import Mathlib.Topology.Baire.Lemmas

/-!
# Universal Jacquet support from support in the complex fibres
-/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open scoped NNReal TensorProduct
open Set

namespace Langlands.Plancherel.UnramifiedNormalized

open Aubert.General Induction
open Jacquet.CoefficientRestriction

universe uG uI uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)
  (hU : IsClosed (U : Set G)) {I : Type uI} (ν : I → M →* ℝ≥0ˣ)
  (A : SmoothRep.{0, uG, uV} ℂ M)

local notation "R" => unramifiedRegularFunctions ν
local notation "X" => unramifiedCharacters ν
local notation "Iu" => UniversalInduced ν h hU A.representation
local notation "ρu" => universalInducedRepresentation ν h hU A.representation
local notation "ρc" => complexInducedRepresentation ν h hU A.representation
local notation "evu" => Induction.eval P (universalInducingRepresentation ν h hU A.representation)
local notation "evc" => fun χ : X =>
  Induction.eval P (complexInducingRepresentation ν h hU A.representation χ)

local instance supportTensorAddCommGroup : AddCommGroup (R ⊗[ℂ] A) :=
  TensorProduct.addCommGroup

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem isClosed_tensorSpecialization_zero (t : R ⊗[ℂ] A) :
    IsClosed {χ : X | unramifiedTensorEvaluation ν A t χ = 0} := by
  classical
  let e := Module.Free.chooseBasis ℂ A
  have he :
      {χ : X | unramifiedTensorEvaluation ν A t χ = 0} =
        ⋂ i, {χ : X | (TensorProduct.equivFinsuppOfBasisRight e t i).val χ = 0} := by
    ext χ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, unramifiedTensorEvaluation_basisCoord,
      Module.Basis.coord_apply, e.ext_elem_iff (y := 0), map_zero, Finsupp.zero_apply]
  rw [he]
  exact isClosed_iInter (fun i => isClosed_eq
    (continuous_unramifiedRegularFunction ν (TensorProduct.equivFinsuppOfBasisRight e t i))
    continuous_const)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem tensor_eq_zero_of_specialization_on_open
    (hregular : ∀ (b : R) (D : Set X), IsOpen D → D.Nonempty →
      (∀ χ ∈ D, b.val χ = 0) → b = 0)
    {D : Set X} (hD : IsOpen D) (hne : D.Nonempty) (t : R ⊗[ℂ] A)
    (ht : ∀ χ ∈ D, unramifiedTensorEvaluation ν A t χ = 0) : t = 0 := by
  classical
  let e := Module.Free.chooseBasis ℂ A
  apply (TensorProduct.equivFinsuppOfBasisRight e).injective
  apply Finsupp.ext
  intro i
  have hzero : (TensorProduct.equivFinsuppOfBasisRight e t i) = 0 :=
    hregular _ D hD hne (fun χ hχ => by
      rw [unramifiedTensorEvaluation_basisCoord, ht χ hχ, map_zero])
  rw [(TensorProduct.equivFinsuppOfBasisRight e).map_zero, Finsupp.zero_apply]
  exact hzero

/-- In a countable family of universal sections, if at each character some
specialization is supported in a fixed region, one of the universal
sections has support there throughout the parameter space. -/
theorem exists_universalSupport_of_fibrewise [BaireSpace X]
    (hregular : ∀ (b : R) (D : Set X), IsOpen D → D.Nonempty →
      (∀ χ ∈ D, b.val χ = 0) → b = 0)
    (O : Set (LeftQuotient P)) (f : ℕ → Iu)
    (hf : ∀ χ : X, ∃ n,
      quotientSupport P ((evc) χ (inducedEvaluation ν h hU A.representation χ (f n))) ⊆ O) :
    ∃ n, quotientSupport P (evu (f n)) ⊆ O := by
  let C (n : ℕ) : Set X :=
    ⋂ x : {g : G // quotientMap P g ∉ O},
      {χ | unramifiedTensorEvaluation ν A (evu (f n) x.val) χ = 0}
  have hclosed (n : ℕ) : IsClosed (C n) :=
    isClosed_iInter (fun x => isClosed_tensorSpecialization_zero ν A (evu (f n) x.val))
  have hcover : ⋃ n, C n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro χ
    obtain ⟨n, hχ⟩ := hf χ
    refine Set.mem_iUnion.2 ⟨n, Set.mem_iInter.2 fun x => ?_⟩
    change (evc) χ (inducedEvaluation ν h hU A.representation χ (f n)) x.val = 0
    by_contra hval
    exact x.property (hχ ⟨x.val, hval, rfl⟩)
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  refine ⟨n, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_contra ho
  exact hx (tensor_eq_zero_of_specialization_on_open ν A hregular isOpen_interior hn
    (evu (f n) x) (fun χ hχ => Set.mem_iInter.1 (interior_subset hχ) ⟨x, ho⟩))

section Average

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false

variable (N : Subgroup G) (K : ℕ → OpenSubgroup N)
  (hK : ∀ n, IsCompact (K n : Set N))

local notation "ru" => (complexRepresentation ρu).comp N.subtype
local notation "rc" => fun χ : X => (ρc χ).comp N.subtype
local notation "qu" => Jacquet.Localization.mk ρu N 1
local notation "qc" => fun χ : X => Jacquet.Localization.mk (ρc χ) N 1

private theorem universalSmoothOnRadical : IsSmooth ru :=
  isSmooth_comp N.subtype continuous_subtype_val
    ((isSmooth_complexRepresentation ρu).2 (smoothInduced_smooth P _))

private theorem complexSmoothOnRadical (χ : X) : IsSmooth ((rc) χ) :=
  isSmooth_comp N.subtype continuous_subtype_val (smoothInduced_smooth P _)

local notation "averageU" => fun n =>
  Compact.averageMap ru (universalSmoothOnRadical h hU ν A N) (K n) (hK n)
local notation "averageC" => fun χ n =>
  Compact.averageMap ((rc) χ) (complexSmoothOnRadical h hU ν A N χ) (K n) (hK n)

private theorem inducedEvaluation_average (χ : X) (n : ℕ) (f : Iu) :
    inducedEvaluation ν h hU A.representation χ ((averageU) n f) =
      (averageC) χ n (inducedEvaluation ν h hU A.representation χ f) := by
  let E := inducedEvaluation ν h hU A.representation χ
  let L : Representation.IntertwiningMap ru ((rc) χ) :=
    { toLinearMap := {
        toFun := E
        map_add' := E.map_add
        map_smul' := fun c v => (E.map_smulₛₗ (algebraMap ℂ R c) v).trans
          (congrArg (fun z : ℂ => z • E v) (evaluation_algebraMap ν χ c)) }
      isIntertwining' := fun g => LinearMap.ext
        (fun v => inducedEvaluation_action ν h hU A.representation χ (g : G) v) }
  exact LinearMap.congr_fun (Compact.averageMap_commute ru ((rc) χ)
    (universalSmoothOnRadical h hU ν A N) (complexSmoothOnRadical h hU ν A N χ)
    (K n) (hK n) L) f

omit [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem sub_translate_mem_relations {S Y : Type*} [CommRing S]
    [AddCommGroup Y] [Module S Y] (ρ : Representation S G Y) (N : Subgroup G)
    (u : N) (y : Y) : y - ρ u y ∈ Jacquet.Localization.relations ρ N 1 := by
  have hr := Jacquet.Localization.sub_mem_relations ρ N 1 u y
  simpa only [MonoidHom.one_apply, Units.val_one, one_smul, neg_sub] using
    (Jacquet.Localization.relations ρ N 1).neg_mem hr

private theorem universalAverage_jacquetClass (n : ℕ) (f : Iu) :
    qu ((averageU) n f) = qu f := by
  let ruK := MonoidHom.comp ru (K n).toSubgroup.subtype
  let _ := Compact.finite_orbit_of_smooth ru (universalSmoothOnRadical h hU ν A N)
    (K n) (hK n) f
  have hr : f - Compact.orbitMean ruK f ∈
      (Jacquet.Localization.relations ρu N 1).restrictScalars ℂ := by
    apply Jacquet.Localization.sub_orbitMean_mem
    intro k
    exact sub_translate_mem_relations ρu N (k : N) f
  exact ((Jacquet.Localization.mk_eq_iff ρu N 1 f ((averageU) n f)).2 hr).symm

private def sameFibreClass (χ : X) (v w : ComplexInduced ν h hU A.representation χ) : Prop :=
  (qc) χ v = (qc) χ w

private theorem exists_complexAverage_eq_of_jacquetClass_eq (χ : X)
    (hcofinal : ∀ C : Set N, IsCompact C → ∃ n, C ⊆ K n)
    (v w : ComplexInduced ν h hU A.representation χ)
    (he : sameFibreClass h hU ν A N χ v w) :
    ∃ n, (averageC) χ n v = (averageC) χ n w := by
  have hr := (Jacquet.Localization.mk_eq_iff (ρc χ) N 1 v w).mp he
  have hker : v - w ∈ Representation.Coinvariants.ker ((rc) χ) := by
    have h1 : (1 : N →* ℂˣ)⁻¹ = 1 := MonoidHom.ext fun g => by
      change (1 : ℂˣ)⁻¹ = 1
      exact inv_one
    rwa [Jacquet.Localization.relations_eq_twisted_ker, h1, Langlands.twist_one] at hr
  obtain ⟨L, hL, hLker⟩ := (coinvariants_mem_ker_iff_compact
    (fun s => by
      obtain ⟨n, hn⟩ := hcofinal (s : Set N) s.finite_toSet.isCompact
      exact ⟨K n, hK n, fun g hg => hn hg⟩) ((rc) χ) (v - w)).mp hker
  obtain ⟨n, hn⟩ := hcofinal (L : Set N) hL
  refine ⟨n, ?_⟩
  have hNKer : v - w ∈
      Representation.Coinvariants.ker (((rc) χ).comp (K n).toSubgroup.subtype) := by
    apply (Submodule.span_le.2 ?_) hLker
    rintro _ ⟨⟨g, x⟩, rfl⟩
    exact Representation.Coinvariants.sub_mem_ker
      (ρ := ((rc) χ).comp (K n).toSubgroup.subtype) ⟨g.val, hn g.property⟩ x
  have hz := (Compact.averageMap_eq_zero_iff ((rc) χ)
    (complexSmoothOnRadical h hU ν A N χ) (K n) (hK n) (v - w)).2 hNKer
  exact sub_eq_zero.mp ((map_sub ((averageC) χ n) v w).symm.trans hz)

private theorem complexAverage_support_subset (χ : X) (n : ℕ)
    (O : Set (LeftQuotient P))
    (hO : ∀ (g : G) (u : N), quotientMap P g ∈ O → quotientMap P (g * (u : G)) ∈ O)
    (f : ComplexInduced ν h hU A.representation χ)
    (hf : quotientSupport P ((evc) χ f) ⊆ O) :
    quotientSupport P ((evc) χ ((averageC) χ n f)) ⊆ O := by
  rintro _ ⟨g, hg, rfl⟩
  by_contra hng
  let ev : ComplexInduced ν h hU A.representation χ →ₗ[ℂ] A :=
    ⟨⟨fun f => (evc) χ f g, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let rcK := ((rc) χ).comp (K n).toSubgroup.subtype
  let _ := Compact.finite_orbit_of_smooth ((rc) χ)
    (complexSmoothOnRadical h hU ν A N χ) (K n) (hK n) f
  have hz : Compact.orbitMean rcK f ∈ LinearMap.ker ev := by
    apply Jacquet.Localization.orbitMean_mem
    intro k
    change (evc) χ f (g * (k.val : G)) = 0
    by_contra hk
    have hs := hO (g * (k.val : G)) k.val⁻¹ (hf ⟨g * (k.val : G), hk, rfl⟩)
    exact hng (by simpa only [Subgroup.coe_inv, mul_inv_cancel_right] using hs)
  exact hg hz

/-- If each specialization of a universal Jacquet class has a representative
supported in the same radical-stable region, some compact radical average
represents the universal class and has support in that region. -/
def UniversalJacquetSupportFromFibresStatement (O : Set (LeftQuotient P)) (f : Iu) : Prop :=
  BaireSpace X →
  (∀ (b : R) (D : Set X), IsOpen D → D.Nonempty → (∀ χ ∈ D, b.val χ = 0) → b = 0) →
  (∀ n, IsCompact (K n : Set N)) →
  (∀ C : Set N, IsCompact C → ∃ n, C ⊆ K n) →
  (∀ (g : G) (u : N), quotientMap P g ∈ O → quotientMap P (g * (u : G)) ∈ O) →
  (∀ χ : X, ∃ w : ComplexInduced ν h hU A.representation χ,
    quotientSupport P ((evc) χ w) ⊆ O ∧ sameFibreClass h hU ν A N χ w
      (inducedEvaluation ν h hU A.representation χ f)) →
  ∃ w : Iu, quotientSupport P (evu w) ⊆ O ∧ qu w = qu f

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 6000000 in
theorem universalJacquetSupportFromFibres (O : Set (LeftQuotient P)) (f : Iu) :
    UniversalJacquetSupportFromFibresStatement h hU ν A N K O f := by
  intro hBaire hregular hCompact hcofinal hO hf
  let _ : BaireSpace X := hBaire
  let avg (n : ℕ) := Compact.averageMap ru (universalSmoothOnRadical h hU ν A N)
    (K n) (hCompact n)
  have hχ (χ : X) : ∃ n,
      quotientSupport P ((evc) χ
        (inducedEvaluation ν h hU A.representation χ (avg n f))) ⊆ O := by
    obtain ⟨w, hw, hq⟩ := hf χ
    have havg := exists_complexAverage_eq_of_jacquetClass_eq h hU ν A N K hCompact χ
      hcofinal w (inducedEvaluation ν h hU A.representation χ f)
    have heq : sameFibreClass h hU ν A N χ w
        (inducedEvaluation ν h hU A.representation χ f) := hq
    obtain ⟨n, hn⟩ := havg heq
    have he := (inducedEvaluation_average h hU ν A N K hCompact χ n f).trans hn.symm
    have hs := complexAverage_support_subset h hU ν A N K hCompact χ n O hO w hw
    exact ⟨n, Eq.mpr (congrArg (fun v => quotientSupport P ((evc) χ v) ⊆ O) he) hs⟩
  obtain ⟨n, hn⟩ := exists_universalSupport_of_fibrewise h hU ν A hregular O
    (fun n => avg n f) hχ
  exact ⟨avg n f, hn, universalAverage_jacquetClass h hU ν A N K hCompact n f⟩

end Average

end Langlands.Plancherel.UnramifiedNormalized
