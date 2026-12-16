import Langlands.Covering.KazhdanPatterson.KPRankTwoLeviIsometry
import Langlands.Covering.KazhdanPatterson.KPRankTwoJointBasis
import Langlands.Global.AdelicInducedRestrictionFaithful
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter TopologicalSpace
open scoped CategoryTheory.MonObj ENNReal
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.QuotientIntegration

open Submodule in
private theorem finite_restrictions {I X Y : Type*} [MeasurableSpace X] (m : Measure X)
    (r : X → Y) (v : I → Y → ℂ) (f : I → Lp ℂ 2 m)
    (hf : ∀ i, ⇑(f i) =ᵐ[m] v i ∘ r) (hv : FiniteDimensional ℂ (span ℂ (range v))) :
    FiniteDimensional ℂ (span ℂ (range f)) := by
  obtain ⟨s,hs,he⟩ := (fg_span_iff_fg_span_finset_subset (range v)).mp
    (Module.Finite.iff_fg.mp hv)
  choose j hj using fun z : s => hs z.property
  let W := span ℂ (range fun z : s => f (j z))
  have hW : FiniteDimensional ℂ W := Module.Finite.span_of_finite ℂ (finite_range _)
  have hmem (u : Y → ℂ) (hu : u ∈ span ℂ (s : Set (Y → ℂ))) :
      ∃ g ∈ W, ⇑g =ᵐ[m] u ∘ r := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      refine ⟨_, subset_span (mem_range_self (f := fun z : s => f (j z)) ⟨u,hu⟩), ?_⟩
      simpa only [hj] using hf (j ⟨u,hu⟩)
    | zero => exact ⟨0, W.zero_mem, Lp.coeFn_zero ℂ 2 m⟩
    | add u v _ _ hu hv =>
      obtain ⟨g,hg,he⟩ := hu
      obtain ⟨g',hg',he'⟩ := hv
      exact ⟨_, W.add_mem hg hg', (Lp.coeFn_add g g').trans (he.add he')⟩
    | smul c u _ hu =>
      obtain ⟨g,hg,he⟩ := hu
      exact ⟨_, W.smul_mem c hg, (Lp.coeFn_smul c g).trans (he.const_smul c)⟩
  refine finiteDimensional_of_le (show span ℂ (range f) ≤ W from span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  obtain ⟨g,hg,hge⟩ := hmem (v i) (he ▸ subset_span (mem_range_self i))
  rwa [show f i = g from Lp.ext ((hf i).trans hge.symm)]

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  (p : P ⟶ G) (iU : U ⟶ P) (l : M ⟶ P)
local notation "H" => AdelicGroupPoints F G
local notation "D" => AdelicGroupPoints F M
local notation "D₁" => normOneSubgroup F M

/-- A scalar inducing vector transforming by a continuous unitary character on
the norm-one Levi. -/
def LeviEigenform (v : H → ℂ) : Prop :=
  ∃ c : D₁ →* ℂ, Continuous c ∧ ∀ a, ‖c a‖ = 1 ∧ leviShift p l a v = c a • v

private theorem leviEigenform_of_equations [IsAffine G.X.left] {v : H → ℂ} (hv : Continuous v) (hv0 : v ≠ 0)
    (c : D₁ → ℂ) (he : ∀ a, leviShift p l a v = c a • v) (hu : ∀ a, ‖c a‖ = 1) :
    LeviEigenform p l v := by
  obtain ⟨g,hg⟩ := Function.ne_iff.mp hv0
  change v g ≠ 0 at hg
  have hx (a : D₁) (y : H) : v (map F P G p (map F M P l a) * y) = c a * v y :=
    congrFun (he a) y
  have hone : c 1 = 1 := by
    apply mul_right_cancel₀ hg
    simpa using (hx 1 g).symm
  have hmul (a b : D₁) : c (a * b) = c a * c b := by
    apply mul_right_cancel₀ hg
    rw [← hx, Subgroup.coe_mul, map_mul, map_mul, mul_assoc, hx a, hx b, mul_assoc]
  refine ⟨⟨⟨c,hone⟩,hmul⟩, ?_, fun a => ⟨hu a,he a⟩⟩
  have eq : c = fun a : D₁ => v (map F P G p (map F M P l a) * g) / v g := by
    funext a
    rw [hx, mul_div_cancel_right₀ _ hg]
  change Continuous c
  rw [eq]
  exact (hv.comp (((map F P G p).continuous.comp ((map F M P l).continuous.comp
    continuous_subtype_val)).mul continuous_const)).div_const _

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure] {n : ℕ}
  (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (β : (Fin n → ℝ) → ℝ)
  [IsAffineHom G.X.hom] [IsAffine U.X.left]
  [IsClosedImmersion p.hom.hom.left] [IsClosedImmersion (iU ≫ p).hom.hom.left]
local notation "V" => inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β
local notation "dV" => inducedL2Measure K hK.isCompact l μM e β
local notation "Sq" => IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l

local notation "S₀" => inducingRestrictions p iU l hK.isCompact rho hs hc μM e β

omit [IsClosedImmersion (iU ≫ p).hom.hom.left] [IsAffine U.X.left] in
private theorem local_leviAction (hG : IsConnectedReductive G) (hp : IsParabolicSubgroup p)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hl : IsRationalLeviSubgroup l)
    (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    (hcomm : ∀ a b : D, a * b = b * a) (hβ : Continuous β) :
    let R := leviIsometry l hK.isCompact μM e β hβ hcomm
    ∀ f ∈ S₀, FiniteDimensional ℂ (Submodule.span ℂ (range fun a => R a f)) ∧
      ∀ a, R a f ∈ S₀ := by
  intro R
  have hshift {v : H → ℂ} (hv : Sq v) (a : D₁) : Sq (leviShift p l a v) :=
    leviShift_squareIntegrable p iU l rho hs hc hK.isCompact hl.isConnectedReductive hU hcomm hv a
  have hres {v : H → ℂ} (hv : Sq v) {f : Lp ℂ 2 dV}
      (hf : ⇑f =ᵐ[dV] inducedRestriction K p l v) (a : D₁) :
      ⇑(R a f) =ᵐ[dV] inducedRestriction K p l (leviShift p l a v) :=
    leviIsometry_restriction p iU l hK.isCompact μM e β hβ hcomm a hv.1.1 hf
  rintro f ⟨v,hv,hf⟩
  constructor
  · exact finite_restrictions dV (fun z => map F P G p (map F M P l z.2.out) * (z.1 : H))
      (fun a => leviShift p l a v) (fun a => R a f) (hres hv hf)
      (leviShift_finite p iU l rho hs hc hG hp hU hl hcomm hk hK hr hv.1)
  · exact fun a => ⟨_,hshift hv a,hres hv hf a⟩

private theorem basis_of_orbits {I E : Type*} [Monoid I] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [SecondCountableTopology E]
    (comm : ∀ a b : I, a * b = b * a) (R : I → E →ₗᵢ[ℂ] E)
    (hone : ∀ f, R 1 f = f) (hmul : ∀ a b f, R (a*b) f = R a (R b f)) (S : Set E)
    (h : ∀ f ∈ S, FiniteDimensional ℂ (Submodule.span ℂ (range fun a => R a f)) ∧
      ∀ a, R a f ∈ S) :
    ∃ (s : Set ℕ) (b : HilbertBasis s ℂ (Submodule.span ℂ S).topologicalClosure),
      ∀ j, (b j).val ∈ jointVectors R (Submodule.span ℂ S) := by
  apply exists_jointBasis
  · intro a b f
    rw [← hmul, ← hmul, comm]
  intro f hf
  let W := Submodule.span ℂ (range fun a => R a f)
  refine ⟨W, (h f hf).1, Submodule.subset_span ⟨1,hone f⟩, ?_, ?_⟩
  · exact Submodule.span_mono (range_subset_iff.mpr (h f hf).2)
  · intro a
    suffices W ≤ W.comap (R a).toLinearMap from fun g hg => this hg
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b,rfl⟩
    exact Submodule.subset_span ⟨a*b, hmul a b f⟩

private theorem eigenform_of_class (hG : IsConnectedReductive G) (hp : IsParabolicSubgroup p)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hl : IsRationalLeviSubgroup l)
    (hcomm : ∀ a b : D, a * b = b * a) (hβ : Continuous β) (hβs : HasCompactSupport β)
    (hβ0 : ∀ x, 0 ≤ β x) (hβint : ∫ x, β x = 1)
    {v : H → ℂ} (hv : Sq v) {f : Lp ℂ 2 dV} (hf : ⇑f =ᵐ[dV] inducedRestriction K p l v)
    (hn : ‖f‖ = 1) (c : D₁ → ℂ)
    (he : ∀ a, leviIsometry l hK.isCompact μM e β hβ hcomm a f = c a • f) :
    LeviEigenform p l v := by
  have hv0 : v ≠ 0 := by
    intro h
    have hz : f = 0 := by
      apply Lp.ext
      refine hf.trans ?_
      rw [h]
      exact (Lp.coeFn_zero ℂ 2 dV).symm
    simp [hz] at hn
  refine leviEigenform_of_equations p l hv.1.2.1.1 hv0 c (fun a => ?_) (fun a => ?_)
  · have hs' := leviShift_squareIntegrable p iU l rho hs hc hK.isCompact
      hl.isConnectedReductive hU hcomm hv a
    let A := squareIntegrableInducedForms p l hK.isCompact rho hs hc iU
    have hv' : Sq (c a • v) := A.smul_mem (c a) hv
    apply eq_of_ae_inducedRestriction (μM := μM) (e := e) hK hG hp hU hl
      (hl.isIso_subgroupMultiplication_of_radical hU) hβ hβs hβ0 hβint hs' hv'
    have hu := leviIsometry_restriction p iU l hK.isCompact μM e β hβ hcomm a hv.1.1 hf
    rw [he a] at hu
    exact hu.symm.trans ((Lp.coeFn_smul (c a) f).trans (hf.const_smul (c a)))
  · have h := (leviIsometry l hK.isCompact μM e β hβ hcomm a).norm_map f
    rwa [he, norm_smul, hn, mul_one] at h

omit [IsClosedImmersion p.hom.hom.left] [IsClosedImmersion (iU ≫ p).hom.hom.left]
  [IsAffineHom G.X.hom] [IsAffine U.X.left] [μM.IsHaarMeasure] in
private theorem represent_inducing (f : Lp ℂ 2 dV) (hf : f ∈ Submodule.span ℂ S₀) :
    ∃ v, Sq v ∧ ⇑f =ᵐ[dV] inducedRestriction K p l v := by
  let A := squareIntegrableInducedForms p l hK.isCompact rho hs hc iU
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨0, A.zero_mem, Lp.coeFn_zero ℂ 2 dV⟩
  | add f g _ _ hf hg =>
    obtain ⟨v,hv,he⟩ := hf
    obtain ⟨u,hu,he'⟩ := hg
    exact ⟨v+u, A.add_mem hv hu, (Lp.coeFn_add f g).trans (he.add he')⟩
  | smul c f _ hf =>
    obtain ⟨v,hv,he⟩ := hf
    exact ⟨c • v, A.smul_mem c hv, (Lp.coeFn_smul c f).trans (he.const_smul c)⟩

/-- A countable inducing basis whose representatives satisfy the norm-one
Levi eigenvalue equations pointwise. -/
theorem exists_leviBasis (hG : IsConnectedReductive G) (hp : IsParabolicSubgroup p)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hl : IsRationalLeviSubgroup l)
    (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    (hcomm : ∀ a b : D, a * b = b * a) (hβ : Continuous β) (hβs : HasCompactSupport β)
    (hβ0 : ∀ x, 0 ≤ β x) (hβint : ∫ x, β x = 1) :
    ∃ (s : Set ℕ) (b : HilbertBasis s ℂ V) (v : s → H → ℂ),
      (∀ j, Sq (v j) ∧ ⇑(b j : Lp ℂ 2 dV) =ᵐ[dV] inducedRestriction K p l (v j)) ∧
      ∀ j, LeviEigenform p l (v j) := by
  let : SecondCountableTopology (Lp ℂ 2 dV) := by
    let : BorelSpace (RationalQuotient F M) := LeftCosetSpace.quotient_borelSpace (rationalSubgroup F M)
    let := LeftCosetSpace.isLocallyFiniteMeasure_discreteQuotientMeasure (rationalSubgroup F M)
      (isDiscrete_rationalSubgroup F M) μM
    let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
    let : SFinite dV := by unfold inducedL2Measure; infer_instance
    infer_instance
  let S := inducingRestrictions p iU l hK.isCompact rho hs hc μM e β
  let R := leviIsometry l hK.isCompact μM e β hβ hcomm
  have hs₀ := local_leviAction p iU l hK rho hs hc μM e β hG hp hU hl hr hk hcomm hβ
  have hb := basis_of_orbits (fun a b : D₁ => Subtype.ext (hcomm a b)) R
    (leviIsometry_one l hK.isCompact μM e β hβ hcomm)
    (leviIsometry_mul l hK.isCompact μM e β hβ hcomm) S hs₀
  obtain ⟨s,b,hb⟩ := hb
  choose v hv using fun j => represent_inducing p iU l hK rho hs hc μM e β (b j).val (hb j).1
  refine ⟨s,b,v,hv,fun j => ?_⟩
  obtain ⟨c,he⟩ := (hb j).2
  have hn : ‖(b j).val‖ = 1 := b.orthonormal.1 j
  exact eigenform_of_class p iU l hK rho hs hc μM e β hG hp hU hl hcomm hβ hβs hβ0 hβint
    (hv j).1 (hv j).2 hn c he

end Langlands.KazhdanPatterson.RankTwoMoments
