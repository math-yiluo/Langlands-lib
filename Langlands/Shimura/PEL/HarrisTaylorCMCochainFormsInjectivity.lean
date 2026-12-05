import Langlands.Shimura.PEL.HarrisTaylorCMCochainForms
import Langlands.Shimura.PEL.HarrisTaylorCMCompactComponentsProof
import Langlands.Shimura.PEL.HarrisTaylorCMCentralWeightsProof
import Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar

/-! # Injectivity of the map from relative cohomology to global forms on the Harris CM cover -/

noncomputable section

open Set
open scoped ContDiff TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Analysis Langlands.QuotientIntegration

section LeftTranslation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G¹" => HarrisUnitaryGroup n I d
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "hexp" => Langlands.LinearLieGroup.isExpLieAlgebra_of_isClosed (HarrisUnitaryGroup n I d)
  (isClosed_harrisUnitaryGroup n I d)

/-- The exponential of the norm-one group intertwines the adjoint action with conjugation. -/
theorem harrisUnitaryExp_adjoint (g : G¹) (Y : HarrisUnitaryLieModel n I d) :
    harrisUnitaryExp n I d ((hexp).adjoint g Y) = g * harrisUnitaryExp n I d Y * g⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  change NormedSpace.exp ((hexp).adjoint g Y : M) =
    ((g : Mˣ) : M) * NormedSpace.exp (Y : M) * (((g : Mˣ)⁻¹ : Mˣ) : M)
  rw [Langlands.LinearLieGroup.IsExpLieAlgebra.adjoint_val, NormedSpace.exp_units_conj]

variable (Δ Δ' : Subgroup (HarrisUnitaryGroup n I d)) (g : HarrisUnitaryGroup n I d)
  (hg : ∀ δ ∈ Δ', g * δ * g⁻¹ ∈ Δ)

omit [Fintype I] in
theorem harrisUnitary_leftQuotientMap_mul {a : G¹} (ha : a ∈ Δ) (y : G¹) :
    leftQuotientMap Δ (a * y) = leftQuotientMap Δ y := by
  apply Quotient.sound
  refine QuotientGroup.rightRel_apply.mpr ?_
  rw [mul_inv_rev, mul_inv_cancel_left]
  exact Δ.inv_mem ha

include hg in
theorem harrisUnitarySmoothLeftTranslate_invariant (f : harrisUnitarySmoothQuotient n I d Δ)
    (δ : Δ') (x : G¹) :
    f.val (leftQuotientMap Δ (g * (δ.val * x))) = f.val (leftQuotientMap Δ (g * x)) := by
  have h : g * (δ.val * x) = (g * δ.val * g⁻¹) * (g * x) := by group
  rw [h, harrisUnitary_leftQuotientMap_mul Δ (hg δ.val δ.property)]

/-- Left translation by `g` from smooth functions on `Δ \ G¹` to smooth functions on `Δ' \ G¹`,
for `g Δ' g⁻¹ ⊆ Δ`: `(L f)(Δ' x) = f(Δ g x)`. -/
def harrisUnitarySmoothLeftTranslate :
    harrisUnitarySmoothQuotient n I d Δ →ₗ[ℂ] harrisUnitarySmoothQuotient n I d Δ' where
  toFun f := ⟨descend Δ' (fun x => f.val (leftQuotientMap Δ (g * x)))
      (harrisUnitarySmoothLeftTranslate_invariant Δ Δ' g hg f), fun x => by
    show ContDiffAt ℝ ∞ (fun Y => f.val (leftQuotientMap Δ (g * (harrisUnitaryExp n I d Y * x)))) 0
    have key : ∀ Y, g * (harrisUnitaryExp n I d Y * x) =
        harrisUnitaryExp n I d ((hexp).adjoint g Y) * (g * x) := fun Y => by
      rw [harrisUnitaryExp_adjoint]
      group
    simp_rw [key]
    have hA : ContDiff ℝ ∞ (fun Y : HarrisUnitaryLieModel n I d => (hexp).adjoint g Y) :=
      (LinearMap.toContinuousLinearMap ((hexp).adjoint g).toLinearMap).contDiff
    have hf : ContDiffAt ℝ ∞
        (fun Y => f.val (leftQuotientMap Δ (harrisUnitaryExp n I d Y * (g * x))))
        ((hexp).adjoint g 0) := by
      rw [map_zero]
      exact f.property (g * x)
    exact hf.comp 0 hA.contDiffAt⟩
  map_add' f f' := by
    apply Subtype.ext
    funext q
    exact Quotient.inductionOn' q fun _ => rfl
  map_smul' c f := by
    apply Subtype.ext
    funext q
    exact Quotient.inductionOn' q fun _ => rfl

theorem harrisUnitarySmoothLeftTranslate_apply (f : harrisUnitarySmoothQuotient n I d Δ) (x : G¹) :
    (harrisUnitarySmoothLeftTranslate Δ Δ' g hg f).val (leftQuotientMap Δ' x) =
      f.val (leftQuotientMap Δ (g * x)) :=
  rfl

/-- Left translation commutes with the compact action by right translation. -/
theorem harrisUnitarySmoothLeftTranslate_compact (k : harrisUnitaryCompact n I d)
    (f : harrisUnitarySmoothQuotient n I d Δ) :
    harrisUnitarySmoothLeftTranslate Δ Δ' g hg (harrisUnitarySmoothCompactAction n I d Δ k f) =
      harrisUnitarySmoothCompactAction n I d Δ' k (harrisUnitarySmoothLeftTranslate Δ Δ' g hg f) := by
  apply Subtype.ext
  funext q
  refine Quotient.inductionOn' q fun x => ?_
  change f.val (leftQuotientMap Δ (g * x * k.1)) = f.val (leftQuotientMap Δ (g * (x * k.1)))
  rw [mul_assoc]

private theorem harrisUnitarySmoothLeftTranslate_lie_real (Y : HarrisUnitaryLieModel n I d)
    (f : harrisUnitarySmoothQuotient n I d Δ) :
    harrisUnitarySmoothLeftTranslate Δ Δ' g hg
        (harrisUnitarySmoothLieAction Δ (HarrisUnitaryLieAlgebra.mk (Y : M)) f) =
      harrisUnitarySmoothLieAction Δ' (HarrisUnitaryLieAlgebra.mk (Y : M))
        (harrisUnitarySmoothLeftTranslate Δ Δ' g hg f) := by
  apply Subtype.ext
  funext q
  refine Quotient.inductionOn' q fun x => ?_
  have h1 := isHarrisUnitarySmoothQuotientDifferential_harrisUnitarySmoothLieAction (Δ := Δ)
    _ _ (isHarrisUnitaryTangent_exp Y) f (leftQuotientMap Δ (g * x))
  have h2 := isHarrisUnitarySmoothQuotientDifferential_harrisUnitarySmoothLieAction (Δ := Δ')
    _ _ (isHarrisUnitaryTangent_exp Y) (harrisUnitarySmoothLeftTranslate Δ Δ' g hg f)
    (leftQuotientMap Δ' x)
  have hfun : (fun t : ℝ => (harrisUnitarySmoothLeftTranslate Δ Δ' g hg f).val
      (rightTranslate Δ' (harrisUnitaryExp n I d (t • Y)) (leftQuotientMap Δ' x))) =
      fun t : ℝ => f.val (rightTranslate Δ (harrisUnitaryExp n I d (t • Y))
        (leftQuotientMap Δ (g * x))) := by
    funext t
    change f.val (leftQuotientMap Δ (g * (x * _))) = f.val (leftQuotientMap Δ (g * x * _))
    rw [mul_assoc]
  rw [hfun] at h2
  exact h1.unique h2

/-- Left translation commutes with the complexified Lie action. -/
theorem harrisUnitarySmoothLeftTranslate_lie (X : HarrisUnitaryLieAlgebra n I)
    (f : harrisUnitarySmoothQuotient n I d Δ) :
    harrisUnitarySmoothLeftTranslate Δ Δ' g hg (harrisUnitarySmoothLieAction Δ X f) =
      harrisUnitarySmoothLieAction Δ' X (harrisUnitarySmoothLeftTranslate Δ Δ' g hg f) := by
  obtain ⟨Y, Z, rfl⟩ := exists_harrisUnitaryRealDirections (d := d) X
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    harrisUnitarySmoothLeftTranslate_lie_real]

/-- Left translation as a map of modules over the norm-one pair. -/
def harrisUnitarySmoothLeftTranslateIntertwiner :
    HarishChandraPair.coefficientIntertwiners (harrisUnitarySmoothCompactAction n I d Δ)
      (harrisUnitarySmoothLieAction Δ) (harrisUnitarySmoothCompactAction n I d Δ')
      (harrisUnitarySmoothLieAction Δ') :=
  ⟨harrisUnitarySmoothLeftTranslate Δ Δ' g hg, HarishChandraPair.mem_coefficientIntertwiners.mpr
    ⟨fun k f => harrisUnitarySmoothLeftTranslate_compact Δ Δ' g hg k f,
      fun X f => harrisUnitarySmoothLeftTranslate_lie Δ Δ' g hg X f⟩⟩

end LeftTranslation

section Family

attribute [local instance 100] LieRing.ofAssociativeRing

open HarishChandraPair

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {ι : Type} [DecidableEq ι] (Δ : ι → Subgroup (HarrisUnitaryGroup n I d))

/-- The projection of a family of smooth quotient functions to one member, as a map of modules
over the norm-one pair. -/
def harrisUnitaryFamilyProj (i : ι) :
    coefficientIntertwiners (harrisUnitaryFamilyCompactAction Δ)
      (harrisUnitaryFamilyDifferential Δ) (harrisUnitarySmoothCompactAction n I d (Δ i))
      (harrisUnitarySmoothLieAction (Δ i)) :=
  ⟨LinearMap.proj i, mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun X v => by
    change harrisUnitarySmoothDifferential (Δ i) X (v i) = harrisUnitarySmoothLieAction (Δ i) X (v i)
    rw [harrisUnitarySmoothDifferential_eq_lieAction]⟩⟩

/-- The inclusion of one member into a family of smooth quotient functions, as a map of modules
over the norm-one pair. -/
def harrisUnitaryFamilySingle (i : ι) :
    coefficientIntertwiners (harrisUnitarySmoothCompactAction n I d (Δ i))
      (harrisUnitarySmoothLieAction (Δ i)) (harrisUnitaryFamilyCompactAction Δ)
      (harrisUnitaryFamilyDifferential Δ) :=
  ⟨LinearMap.single ℂ (fun i => harrisUnitarySmoothQuotient n I d (Δ i)) i, mem_coefficientIntertwiners.mpr ⟨fun k v => by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h], fun X v => by
    funext j
    by_cases h : j = i
    · subst h
      simp [harrisUnitarySmoothDifferential_eq_lieAction]
    · simp [h]⟩⟩

end Family

section CohomologyClasses

open HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Kg : Type} [Group Kg] {Lg : Type} [LieRing Lg] [LieAlgebra ℂ Lg]
  (P : HarishChandraPair Kg Lg) {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ Kg V} {π : Lg →ₗ⁅ℂ⁆ Module.End ℂ V}
  {V' : Type} [AddCommGroup V'] [Module ℂ V']
  {ρ' : Representation ℂ Kg V'} {π' : Lg →ₗ⁅ℂ⁆ Module.End ℂ V'}

/-- Induction on relative cohomology classes: every class is the class of a cocycle. -/
@[elab_as_elim]
theorem relativeCohomology_induction {q : ℕ} {motive : P.cohomology ρ π q → Prop}
    (h : ∀ u : P.cocycles ρ π q, motive (Submodule.Quotient.mk u)) (c : P.cohomology ρ π q) :
    motive c := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact h u

/-- In degree `0`, a coefficient map kills the class of a cocycle whose image vanishes. -/
theorem relativeCohomologyMap_mk_eq_zero_of_eq_zero (f : coefficientIntertwiners ρ π ρ' π')
    (u : P.cocycles ρ π 0) (h : f.1.compAlternatingMap u.1 = 0) :
    P.cohomologyMap f 0 (Submodule.Quotient.mk u) = 0 := by
  rw [HarishChandraPair.cohomologyMap, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
  change _ ∈ (⊥ : Submodule ℂ _)
  rw [Submodule.mem_bot]
  exact Subtype.ext h

/-- In degree `n + 1`, a coefficient map kills the class of a cocycle whose image is the
differential of a relative cochain. -/
theorem relativeCohomologyMap_mk_eq_zero_of_differential (f : coefficientIntertwiners ρ π ρ' π')
    (n : ℕ) (u : P.cocycles ρ π (n + 1)) {w : Lg [⋀^Fin n]→ₗ[ℂ] V'}
    (hw : w ∈ P.cochains ρ' π' n)
    (hd : chevalleyEilenbergDifferential π' n w = ⇑(f.1.compAlternatingMap u.1)) :
    P.cohomologyMap f (n + 1) (Submodule.Quotient.mk u) = 0 := by
  rw [HarishChandraPair.cohomologyMap, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨w, hw, hd⟩

private theorem cohomologyMap_comp_eq_zero {V'' : Type} [AddCommGroup V''] [Module ℂ V'']
    {ρ'' : Representation ℂ Kg V''} {π'' : Lg →ₗ⁅ℂ⁆ Module.End ℂ V''}
    (f : coefficientIntertwiners ρ π ρ' π') (g : coefficientIntertwiners ρ' π' ρ'' π'')
    {q : ℕ} (c : P.cohomology ρ π q) (hc : P.cohomologyMap f q c = 0) :
    P.cohomologyMap (coefficientIntertwinersComp f g) q c = 0 := by
  rw [cohomologyMap_comp, LinearMap.comp_apply, hc, map_zero]

private theorem cohomologyMap_smul_comp_eq_zero {V'' : Type} [AddCommGroup V''] [Module ℂ V'']
    {ρ'' : Representation ℂ Kg V''} {π'' : Lg →ₗ⁅ℂ⁆ Module.End ℂ V''}
    (f : coefficientIntertwiners ρ π ρ' π') (g : coefficientIntertwiners ρ' π' ρ'' π'')
    (a : ℂ) {q : ℕ} (c : P.cohomology ρ π q) (hc : P.cohomologyMap f q c = 0) :
    P.cohomologyMap (a • coefficientIntertwinersComp f g) q c = 0 := by
  change P.cohomologyMapLinear q (a • coefficientIntertwinersComp f g) c = 0
  rw [map_smul]
  change a • P.cohomologyMap (coefficientIntertwinersComp f g) q c = 0
  rw [cohomologyMap_comp_eq_zero P f g c hc, smul_zero]

private theorem cohomologyMap_sum_eq_zero {J : Type} [Fintype J]
    (f : J → coefficientIntertwiners ρ π ρ' π') {q : ℕ} (c : P.cohomology ρ π q)
    (hc : ∀ i, P.cohomologyMap (f i) q c = 0) :
    P.cohomologyMap (∑ i, f i) q c = 0 := by
  change P.cohomologyMapLinear q (∑ i, f i) c = 0
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => hc i

end CohomologyClasses

section WeightProjection

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {M : ℤ → Submodule ℂ V} (h : DirectSum.IsInternal M)

private def centralWeightProjection (m : ℤ) : V →ₗ[ℂ] V :=
  (M m).subtype.comp ((DirectSum.component ℂ ℤ (fun j => M j) m).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap M) h).symm.toLinearMap)

private theorem centralWeightProjection_mem (m : ℤ) (v : V) :
    centralWeightProjection h m v ∈ M m :=
  ((LinearEquiv.ofBijective (DirectSum.coeLinearMap M) h).symm v m).property

private theorem centralWeightProjection_of_mem (m j : ℤ) {v : V} (hv : v ∈ M j) :
    centralWeightProjection h m v = if m = j then v else 0 := by
  change (((LinearEquiv.ofBijective (DirectSum.coeLinearMap M) h).symm v m : M m) : V) = _
  split_ifs with hm
  · subst m
    rw [h.ofBijective_coeLinearMap_of_mem hv]
  · rw [h.ofBijective_coeLinearMap_of_mem_ne (Ne.symm hm) hv, Submodule.coe_zero]

private theorem centralWeightProjection_comm (m : ℤ) (a : V →ₗ[ℂ] V)
    (ha : ∀ j v, v ∈ M j → a v ∈ M j) (v : V) :
    a (centralWeightProjection h m v) = centralWeightProjection h m (a v) := by
  have hv : v ∈ ⨆ j, M j := by rw [h.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction M
    (motive := fun w => a (centralWeightProjection h m w) = centralWeightProjection h m (a w))
    hv ?_ ?_ ?_
  · intro j w hw
    rw [centralWeightProjection_of_mem h m j hw, centralWeightProjection_of_mem h m j (ha j w hw)]
    split_ifs <;> simp only [map_zero]
  · simp
  · intro w u hw hu
    simp only [map_add, hw, hu]

private theorem sum_centralWeightProjection [Module.Finite ℂ V] :
    ∃ S : Finset ℤ, ∀ v : V, ∑ m ∈ S, centralWeightProjection h m v = v := by
  classical
  have hfin := Submodule.finite_ne_bot_of_iSupIndep h.submodule_iSupIndep
  let S := hfin.toFinset
  refine ⟨S, fun v => ?_⟩
  have hv : v ∈ ⨆ j, M j := by rw [h.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction M
    (motive := fun w => ∑ m ∈ S, centralWeightProjection h m w = w) hv ?_ ?_ ?_
  · intro j w hw
    rw [Finset.sum_eq_single j]
    · rw [centralWeightProjection_of_mem h j j hw, ite_eq_left rfl]
    · intro m _ hm
      rw [centralWeightProjection_of_mem h m j hw, ite_eq_right hm]
    · intro hj
      have hb : M j = ⊥ := by
        by_contra hn
        exact hj (hfin.mem_toFinset.mpr hn)
      rw [hb, Submodule.mem_bot] at hw
      rw [hw, map_zero]
  · simp
  · intro w u hw hu
    simp only [map_add, Finset.sum_add_distrib, hw, hu]

end WeightProjection

namespace PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal Langlands.QuotientIntegration
open Langlands.Archimedean.HarishChandraPair NumberField _root_.Algebra
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] cmHarrisCochainNestedAddCommGroup

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  (χ : positiveRealScalars →* ℂˣ) (U : SmallCMLevel D)
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup (r + 1) I d
local notation "G¹" => HarrisUnitaryGroup (r + 1) I d
local notation "σ" => D.rationalInvolution
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "j" => (harrisArchimedeanInvolution (r + 1) I d).unitaryInclusion
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "Aχ" => D.automorphicCharacterForms C z χ
local notation "Forms" => fixedVectors (R := ℂ) (V := D.automorphicCharacterForms C z χ)
  (D.automorphicCharacterFiniteAction C z χ) Kf
local notation "Q" => harrisUnitaryStabilizerPair (r + 1) I d
local notation "ιQ" => D.actualUnitaryPairInclusion C
local notation "Kc" => harrisUnitaryCompact (r + 1) I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra (r + 1) I
local notation "Wℂ" => ℂ ⊗[K] W
local notation "Wχ" => D.coefficientCharacterVectors C z χ⁻¹ ρ
local notation "ρQ" => cmHarrisLevelUnitaryKAction D C χ (U := U)
local notation "πQ" => cmHarrisLevelUnitaryLieAction D C χ (U := U)
local notation "ρW" => (D.coefficientCharacterKAction C z χ⁻¹
  (D.positiveRealScalarStabilizer_commute C) ρ).comp (ιQ).groupHom
local notation "πW" => (D.coefficientCharacterLieAction C z χ⁻¹
  (D.positiveRealScalarStabilizer_ad C) ρ).comp (ιQ).lieHom
local notation "ρc" => cmHarrisUnitaryCoefficientRep D C ρ
local notation "ξc" => cmHarrisUnitaryCoefficientLie D C ρ
local notation "Δ(" t "," g ")" => cmHarrisComponentLattice D C U t g

attribute [local instance] cmHarrisCochainFintypeEmb cmHarrisCochainCharacterFormsAddCommGroup
  cmHarrisCochainFormsAddCommGroup

/-! ## Slices at arbitrary real frames -/

/-- Restriction of fixed-level forms to the slice `x ↦ f(t x, g)`, as a map of modules over the
norm-one pair. -/
def cmHarrisSliceIntertwinerAt (t : Gℝ) (g : Gf) :
    coefficientIntertwiners ρQ πQ (harrisUnitarySmoothCompactAction (r + 1) I d (Δ(t, g)))
      (harrisUnitarySmoothLieAction (Δ(t, g))) :=
  ⟨cmHarrisSliceRestriction D C χ t g, mem_coefficientIntertwiners.mpr
    ⟨fun k f => cmHarrisSliceRestriction_compact D C χ t g k f,
      fun X f => cmHarrisSliceRestriction_lie D C χ t g X f⟩⟩

omit [IsCMField F] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A] in
/-- The norm-one element of a norm-one real point is the point itself. -/
theorem harrisNormOne_unitaryInclusion
    (hpos : ∀ a : HarrisRealGroup (r + 1) (E →+* ℝ) C.distinguished,
      0 < (AlgebraInvolution.multiplier
        (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished) a : ℝˣ).val)
    (h : G¹) : harrisNormOne hpos (j h) = h := by
  apply (harrisArchimedeanInvolution (r + 1) I d).unitaryInclusion_injective
  have hν : AlgebraInvolution.multiplier (harrisArchimedeanInvolution (r + 1) I d) (j h) = 1 :=
    ((harrisArchimedeanInvolution (r + 1) I d).unitaryEquivKernel h).2
  have h1 : harrisAbsMultiplierRoot (r + 1) I d (j h) = 1 := by
    apply Units.ext
    change √|((AlgebraInvolution.multiplier (harrisArchimedeanInvolution (r + 1) I d) (j h) : ℝˣ) :
      ℝ)| = 1
    rw [hν]
    simp
  rw [harrisNormOne_inclusion, h1, _root_.map_one, inv_one, mul_one]

variable (hpos : ∀ a : HarrisRealGroup (r + 1) (E →+* ℝ) C.distinguished,
  0 < (AlgebraInvolution.multiplier
    (harrisArchimedeanInvolution (r + 1) (E →+* ℝ) C.distinguished) a : ℝˣ).val)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- With `n` the norm-one normalization of `t`, `n Δ(t, g) n⁻¹ ⊆ Δ(1, g)`. -/
theorem cmHarrisComponentLattice_conj_mem (t : Gℝ) (g : Gf) (δ : G¹) (hδ : δ ∈ Δ(t, g)) :
    harrisNormOne hpos t * δ * (harrisNormOne hpos t)⁻¹ ∈ Δ(1, g) := by
  obtain ⟨γ, rfl⟩ := hδ
  refine ⟨γ, ?_⟩
  apply (harrisArchimedeanInvolution (r + 1) I d).unitaryInclusion_injective
  rw [cmHarrisRealComponentMap_inclusion, _root_.map_mul, _root_.map_mul, _root_.map_inv,
    cmHarrisRealComponentMap_inclusion, harrisNormOne_inclusion]
  set S := harrisSplitCentralScalar (r + 1) I d (harrisAbsMultiplierRoot (r + 1) I d t)
  have h1 : t * S⁻¹ = S⁻¹ * t :=
    ((harrisSplitCentralScalar_commute (r + 1) I d _ t).inv_left).eq.symm
  have h2 : C.rationalMap γ.val * S = S * C.rationalMap γ.val :=
    (harrisSplitCentralScalar_commute (r + 1) I d _ _).eq.symm
  rw [h1]
  calc (1 : Gℝ)⁻¹ * C.rationalMap γ.val * 1 = S⁻¹ * (S * C.rationalMap γ.val) := by group
    _ = S⁻¹ * (C.rationalMap γ.val * S) := by rw [h2]
    _ = S⁻¹ * t * (t⁻¹ * C.rationalMap γ.val * t) * (S⁻¹ * t)⁻¹ := by group

/-- Left translation by the norm-one normalization of `t`, from smooth functions on
`Δ(1, g) \ G¹` to smooth functions on `Δ(t, g) \ G¹`. -/
abbrev cmHarrisSliceTranslate (t : Gℝ) (g : Gf) :=
  harrisUnitarySmoothLeftTranslateIntertwiner (Δ(1, g)) (Δ(t, g)) (harrisNormOne hpos t)
    (cmHarrisComponentLattice_conj_mem D C U hpos t g)

omit [IsScalarTower ℚ F A] in
/-- The slice at `(t, g)` is `χ(√|ν(t)|)` times the left translate of the slice at `(1, g)`. -/
theorem cmHarrisSliceRestriction_eq_translate (t : Gℝ) (g : Gf) (f : Forms) :
    cmHarrisSliceRestriction D C χ t g f = ((χ (cmHarrisRootScalar D C t) : ℂˣ) : ℂ) •
      (cmHarrisSliceTranslate D C U hpos t g).1 (cmHarrisSliceRestriction D C χ 1 g f) := by
  apply Subtype.ext
  funext q
  refine Quotient.inductionOn' q fun x => ?_
  change f.1.1.1 (cmHarrisRealPoint D C (t * j x), g) = ((χ (cmHarrisRootScalar D C t) : ℂˣ) : ℂ) *
    f.1.1.1 (cmHarrisRealPoint D C (1 * j (harrisNormOne hpos t * x)), g)
  set S := harrisSplitCentralScalar (r + 1) I d (harrisAbsMultiplierRoot (r + 1) I d t)
  have hc : S⁻¹ * j x * S = j x := by
    rw [((harrisSplitCentralScalar_commute (r + 1) I d _ (j x)).inv_left).eq, mul_assoc,
      inv_mul_cancel, mul_one]
  have ht : t * j x = j (harrisNormOne hpos t * x) *
      harrisSplitCentralScalar (r + 1) I d (cmHarrisRootScalar D C t).1 := by
    change t * j x = j (harrisNormOne hpos t * x) * S
    rw [_root_.map_mul, harrisNormOne_inclusion, mul_assoc t, mul_assoc t, hc]
  rw [ht, cmHarrisRealPoint_mul, cmHarrisRealPoint_splitScalar, one_mul]
  exact D.automorphicPositiveRealScalar_apply C χ f.1 _ (_, g)

/-! ## Vanishing on slices -/

local notation "Ball" => harrisNegativeBallSet r
local notation "Vc" => (CoefficientIndex K W → ℂ)
local notation "ρF" => cmHarrisComplexCoefficientAction D ρ
local notation "eW" => cmHarrisCoefficientCoordinates K W
local notation "hξc" => isHarrisUnitaryDifferential_cmHarrisUnitaryCoefficientLie D C ρ
local notation "ρT" => Representation.tprod ρQ ρW
local notation "πT" => lieTensorRepresentation πQ πW

open Langlands.Sheaf.Equivariant SmoothFormDescent SmoothFormComplex LocalSectionDescent
  SmoothFormExactness Langlands.Cohomology.CompactScalarExtensionMap

local notation "Ωs" => sectionsComplex (cmHarrisFormComplex D C U hpos ρF)
local notation "Sec" q => sections (cmHarrisBallProjection D C U)
  (forms (F := Vc) Ball Gf (isOpen_harrisNegativeBallSet r) q)
  (labelRel (actInv (cmHarrisCoverAction D C U hpos)) (actRT (CMHarrisCoverGroup D U) Gf))
  (fun k _ y => transform (actInv (cmHarrisCoverAction D C U hpos))
    (actCoeff (cmHarrisCoverCoefficient D U ρF)) q k y) ⊤
local notation "Otop" => (TopologicalSpace.Opens.map (cmHarrisBallProjection D C U)).obj ⊤

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The slice at `g` of a global equivariant form on the ball cover is a form on the ball
invariant under the lattice `Δ(1, g)`. -/
theorem slice_mem_harrisInvariantForms {q : ℕ} (b : Sec q) (g : Gf) :
    slice _ b.1 g ∈ harrisInvariantForms (Δ(1, g)) ρc eW q := by
  refine ⟨fun x0 hz => ?_, fun δ x0 hz w => ?_⟩
  · exact (IsSmooth.contDiffAt b.2.1 (⟨(⟨x0, hz⟩, g), trivial⟩ : Otop)).contDiffWithinAt
  obtain ⟨γ, hγ⟩ := δ.2
  rw [← hγ]
  set δ' := cmHarrisRealComponentMap D C U 1 g γ
  have hm := (mem_cmHarrisRationalComponentGroup D U g γ.val).mp γ.property
  let k : CMHarrisCoverGroup D U := (γ.val, ⟨g⁻¹ * (σ).finiteAdelicDiagonal γ.val * g, hm.1⟩)
  have hj : j δ' = C.rationalMap γ.val := by
    rw [cmHarrisRealComponentMap_inclusion, inv_one, one_mul, mul_one]
  have hn : harrisNormOne hpos (C.rationalMap k.1) = δ' := by
    change harrisNormOne hpos (C.rationalMap γ.val) = δ'
    rw [← hj]
    exact harrisNormOne_unitaryInclusion D C hpos δ'
  have hinv : actInv (cmHarrisCoverAction D C U hpos) k = harrisBallMap δ'⁻¹ := by
    change harrisBallMap (harrisNormOne hpos (C.rationalMap (k⁻¹).1)) = _
    rw [Prod.fst_inv, map_inv, map_inv, hn]
  have hz' : harrisBallMap δ' x0 ∈ Ball := (δ' • (⟨x0, hz⟩ : HarrisNegativeBall r)).2
  have hxy : labelRel (actInv (cmHarrisCoverAction D C U hpos)) (actRT (CMHarrisCoverGroup D U) Gf)
      k ((⟨x0, hz⟩, g) : Space Ball Gf) ((⟨harrisBallMap δ' x0, hz'⟩, g) : Space Ball Gf) := by
    refine ⟨?_, ?_⟩
    · change x0 = actInv (cmHarrisCoverAction D C U hpos) k (harrisBallMap δ' x0)
      rw [hinv]
      change x0 = harrisBallMap δ'⁻¹ (δ' • (⟨x0, hz⟩ : HarrisNegativeBall r)).val
      rw [harrisBallMap_val, inv_smul_smul]
    · change g = (σ).finiteAdelicDiagonal γ.val * g *
        (g⁻¹ * (σ).finiteAdelicDiagonal γ.val * g)⁻¹
      group
  have hb2 : b.1 ⟨(⟨harrisBallMap δ' x0, hz'⟩, g), trivial⟩
      (fun i => fderiv ℝ (harrisBallMap δ') x0 (w i)) =
      ρF γ.val (b.1 ⟨(⟨x0, hz⟩, g), trivial⟩ (fun i => fderiv ℝ (harrisBallMap δ'⁻¹)
        (harrisBallMap δ' x0) (fderiv ℝ (harrisBallMap δ') x0 (w i)))) := by
    have h := DFunLike.congr_fun (b.2.2 k ⟨_, trivial⟩ ⟨_, trivial⟩ hxy)
      (fun i => fderiv ℝ (harrisBallMap δ') x0 (w i))
    rw [transform_apply, hinv] at h
    exact h
  simp only [fderiv_harrisBallMap_inv_apply δ' hz] at hb2
  rw [slice_of_mem _ _ hz' (show _ ∈ Otop from trivial), slice_of_mem _ _ hz
    (show _ ∈ Otop from trivial), hb2]
  apply (eW).injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = eW (cmHarrisRealCoefficientRep D C ρ (j δ') ((eW).symm _))
  rw [hj, cmHarrisCoefficientCoordinates_rational, LinearEquiv.apply_symm_apply]

local instance cmHarrisSliceSmoothAddCommGroup {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {i : J} (Δ : Subgroup (HarrisUnitaryGroup n J i)) :
    AddCommGroup (harrisUnitarySmoothQuotient n J i Δ) :=
  Submodule.addCommGroup _

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem cmHarrisFormSections_d_val {n : ℕ} (b : Sec n) :
    (((Ωs).d n (n + 1)).hom b).1 = formDeriv _ b.1 := by
  rw [CategoryTheory.Functor.mapHomologicalComplex_obj_d, formComplex_d]
  rfl

set_option maxHeartbeats 3200000 in
omit [IsScalarTower ℚ F A] in
/-- If the global form of a relative cocycle is exact, the class of its slice at `g` vanishes. -/
theorem cmHarrisSliceTensor_cohomologyMap_eq_zero (g : Gf) {q : ℕ} (c : (Q).cohomology ρT πT q)
    (hc : cmHarrisCochainCohomologyMap D C χ U ρ hpos q c = 0) :
    (Q).cohomologyMap (W := ↥(harrisUnitarySmoothQuotient (r + 1) I d (Δ(1, g))) ⊗[ℂ] Wℂ)
      (cmHarrisSliceTensor D C χ U ρ g) q c = 0 := by
  revert hc
  refine relativeCohomology_induction (Q) (fun u hu => ?_) c
  have hT := cmHarrisSliceTensor_comp_mem_cochains D C χ U ρ u.2.1 g
  have hmem := harrisCochainForm_mem (Δ := Δ(1, g)) (e := eW) (hξ := hξc)
    hT.1.1 fun k hk x => hT.2 ⟨k, hk⟩ x
  have hinv := harrisFormCochain_harrisCochainForm (Δ := Δ(1, g)) (e := eW) (hξ := hξc)
    hT.1.1 fun k hk x => hT.2 ⟨k, hk⟩ x
  cases q with
  | zero =>
    have h0 := eq_zero_of_relativeCocycleHomology_eq_zero (Q) (Ωs)
      (fun q => cmHarrisCochainSection D C χ U ρ hpos q)
      (fun _ _ _ hd => cmHarrisCochainSection_d D C χ U ρ hpos hd) u hu
    have hg : cmHarrisCochainGlobalForm D C χ U ρ u.1 = 0 := congrArg Subtype.val h0
    have hs := slice_cmHarrisCochainGlobalForm D C χ U ρ u.1 g
    rw [hg, slice_zero] at hs
    have h0' : (⟨_, hmem⟩ : harrisInvariantForms (Δ(1, g)) ρc eW 0) = 0 := Subtype.ext hs.symm
    have hz : (cmHarrisSliceTensor D C χ U ρ g).1.compAlternatingMap u.1 = 0 := by
      rw [← hinv, h0', map_zero]
    exact relativeCohomologyMap_mk_eq_zero_of_eq_zero (Q) _ u hz
  | succ n =>
    obtain ⟨b, hb⟩ : ∃ b : Sec n, ((Ωs).d n (n + 1)).hom b =
        cmHarrisCochainSection D C χ U ρ hpos (n + 1) ⟨u.1, u.2.1⟩ :=
      exists_d_eq_of_relativeCocycleHomology_eq_zero (Q) (Ωs)
        (fun q => cmHarrisCochainSection D C χ U ρ hpos q)
        (fun _ _ _ hd => cmHarrisCochainSection_d D C χ U ρ hpos hd) n u hu
    have hb' : formDeriv _ b.1 = cmHarrisCochainGlobalForm D C χ U ρ u.1 :=
      (cmHarrisFormSections_d_val D C U ρ hpos b).symm.trans <|
        (congrArg (fun a : Sec (n + 1) => a.1) hb).trans
          (cmHarrisCochainSection_apply D C χ U ρ hpos ⟨u.1, u.2.1⟩)
    have hα := slice_mem_harrisInvariantForms D C U ρ hpos b g
    have hd : formDerivative (U := Ball) (slice _ b.1 g) =
        harrisCochainForm eW hξc ((cmHarrisSliceTensor D C χ U ρ g).1.compAlternatingMap u.1) := by
      funext x
      by_cases hx : x ∈ Ball
      · rw [formDerivative, Set.indicator_of_mem hx]
        exact congrFun hb' ⟨(⟨x, hx⟩, g), trivial⟩
      · rw [formDerivative, Set.indicator_of_notMem hx, harrisCochainForm_of_not_mem _ _ _ hx]
    have hdmem : formDerivative (U := Ball) (slice _ b.1 g) ∈
        harrisInvariantForms (Δ(1, g)) ρc eW (n + 1) := by
      rw [hd]
      exact hmem
    have hCE := chevalleyEilenbergDifferential_harrisFormCochain hξc ⟨_, hα⟩ hdmem
    have heq : harrisFormCochain (Δ(1, g)) eW hξc (n + 1) ⟨_, hdmem⟩ =
        (cmHarrisSliceTensor D C χ U ρ g).1.compAlternatingMap u.1 :=
      (congrArg (harrisFormCochain (Δ(1, g)) eW hξc (n + 1)) (Subtype.ext hd)).trans hinv
    refine relativeCohomologyMap_mk_eq_zero_of_differential (Q) _ n u
      ⟨mem_relativeCochains_of_differential _ _
        (fun x i hx => harrisFormCochain_eq_zero_of_mem hξc _ x i hx) (fun x hx => ?_),
        fun k x => harrisFormCochain_ad hξc _ k.property x⟩
      (hCE.trans (congrArg DFunLike.coe heq))
    rw [hCE]
    exact harrisFormCochain_eq_zero_of_mem hξc _ x 0 hx

local notation "inclW" => cmHarrisCharacterCoefficientInclusion D C χ ρ
local notation "idW" => coefficientIntertwinersId ((ρc).comp (Kc).subtype) ξc

omit [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem cmHarrisSliceTensorAt_eq_smul (t : Gℝ) (g : Gf) :
    tensorMapCoefficientIntertwiners (cmHarrisSliceIntertwinerAt D C χ U t g) inclW =
      ((χ (cmHarrisRootScalar D C t) : ℂˣ) : ℂ) •
        coefficientIntertwinersComp (cmHarrisSliceTensor D C χ U ρ g)
          (tensorMapCoefficientIntertwiners (cmHarrisSliceTranslate D C U hpos t g) idW) := by
  apply Subtype.ext
  refine TensorProduct.ext' fun f w => ?_
  change TensorProduct.map (cmHarrisSliceRestriction D C χ t g) (Wχ).subtype (f ⊗ₜ[ℂ] w) =
    ((χ (cmHarrisRootScalar D C t) : ℂˣ) : ℂ) •
      TensorProduct.map (cmHarrisSliceTranslate D C U hpos t g).1 LinearMap.id
        (TensorProduct.map (cmHarrisSliceRestriction D C χ 1 g) (Wχ).subtype (f ⊗ₜ[ℂ] w))
  simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
  rw [cmHarrisSliceRestriction_eq_translate D C χ U hpos, TensorProduct.smul_tmul']

omit [IsScalarTower ℚ F A] in
private theorem cmHarrisSliceTensorAt_cohomologyMap_eq_zero (t : Gℝ) (g : Gf) {q : ℕ}
    (c : (Q).cohomology ρT πT q)
    (hc : cmHarrisCochainCohomologyMap D C χ U ρ hpos q c = 0) :
    (Q).cohomologyMap (tensorMapCoefficientIntertwiners
      (cmHarrisSliceIntertwinerAt D C χ U t g) inclW) q c = 0 := by
  have hg := cmHarrisSliceTensor_cohomologyMap_eq_zero D C χ U ρ hpos g c hc
  rw [cmHarrisSliceTensorAt_eq_smul D C χ U ρ hpos]
  exact cohomologyMap_smul_comp_eq_zero (Q) (cmHarrisSliceTensor D C χ U ρ g)
    (tensorMapCoefficientIntertwiners (cmHarrisSliceTranslate D C U hpos t g) idW) _ c hg

local notation "τ" => cmHarrisRealCoefficientRep D C ρ
local notation "Wgt" => harrisSplitCentralWeightSpace τ
local notation "charValue(" s ")" => (((χ⁻¹) s : ℂˣ) : ℂ)
local notation "weightValue(" s "," m ")" => (((s : positiveRealScalars).1.val : ℂ) ^ (m : ℤ))

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] [Module.Finite K W] in
private theorem cmHarrisSplitScalar_coefficient_apply (a : positiveRealScalars) (v : Wℂ) :
    τ (harrisSplitCentralScalar (r + 1) I d a.1) v =
      D.coefficientKRepresentation C ρ (z a) v := by
  rw [← coefficientRepresentation_cmHarrisRealPoint, cmHarrisRealPoint_splitScalar]
  rfl

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] [Module.Finite K W] in
private theorem cmHarrisUnitaryCoefficientLie_mem_weight (X : 𝔤¹) (m : ℤ) {v : Wℂ}
    (hv : v ∈ Wgt m) : ξc X v ∈ Wgt m := by
  intro a ha
  let s : positiveRealScalars := ⟨a, ha⟩
  have hcomm : D.coefficientKRepresentation C ρ (z s) * ξc X =
      ξc X * D.coefficientKRepresentation C ρ (z s) :=
    D.coefficientCentralKAction_commute_lie C z (D.positiveRealScalarStabilizer_ad C)
      ρ s ((ιQ).lieHom X)
  have he : D.coefficientKRepresentation C ρ (z s) (ξc X v) =
      ξc X (D.coefficientKRepresentation C ρ (z s) v) := LinearMap.congr_fun hcomm v
  change τ (harrisSplitCentralScalar (r + 1) I d s.1) (ξc X v) = weightValue(s, m) • ξc X v
  rw [cmHarrisSplitScalar_coefficient_apply D C ρ s, he,
    ← cmHarrisSplitScalar_coefficient_apply D C ρ s v, hv a ha, map_smul]

set_option maxHeartbeats 3200000 in
omit [IsScalarTower ℚ F A] in
/-- The inclusion of the inverse-character coefficient space has a retraction commuting
with the compact and Lie actions of the norm-one pair. -/
theorem exists_cmHarrisCharacterCoefficientRetraction :
    ∃ p : coefficientIntertwiners ((ρc).comp (Kc).subtype) ξc ρW πW,
      ∀ w, p.1 (inclW.1 w) = w := by
  obtain ⟨_, _, hW⟩ := cmHarrisCoefficientCentralWeights D C ρ
  obtain ⟨S, hsum⟩ := sum_centralWeightProjection hW.1
  let chosen := S.filter fun m => ∀ s : positiveRealScalars, charValue(s) = weightValue(s, m)
  let p : Wℂ →ₗ[ℂ] Wℂ := ∑ m ∈ chosen, centralWeightProjection hW.1 m
  have hmem (v : Wℂ) : p v ∈ Wχ := by
    simp only [p, LinearMap.sum_apply]
    refine Submodule.sum_mem _ (fun m hm => ?_)
    intro s
    have hv := centralWeightProjection_mem hW.1 m v s.1 s.2
    change D.coefficientKRepresentation C ρ (z s) (centralWeightProjection hW.1 m v) =
      charValue(s) • centralWeightProjection hW.1 m v
    rw [← cmHarrisSplitScalar_coefficient_apply D C ρ s, hv, (Finset.mem_filter.mp hm).2 s]
  have hp_comm (a : Wℂ →ₗ[ℂ] Wℂ) (ha : ∀ m v, v ∈ Wgt m → a v ∈ Wgt m) (v : Wℂ) :
      a (p v) = p (a v) := by
    simp only [p, LinearMap.sum_apply, map_sum, centralWeightProjection_comm hW.1 _ a ha v]
  have hzero (w : Wχ) (m : ℤ) (hm : m ∈ S) (hm' : m ∉ chosen) :
      centralWeightProjection hW.1 m w.1 = 0 := by
    have hex : ∃ s : positiveRealScalars, charValue(s) ≠ weightValue(s, m) :=
      not_forall.mp (fun he => hm' (Finset.mem_filter.mpr ⟨hm, he⟩))
    obtain ⟨s, hs⟩ := hex
    have hact : τ (harrisSplitCentralScalar (r + 1) I d s.1) w.1 = charValue(s) • w.1 :=
      (cmHarrisSplitScalar_coefficient_apply D C ρ s w.1).trans (w.2 s)
    have he := centralWeightProjection_comm hW.1 m
      (τ (harrisSplitCentralScalar (r + 1) I d s.1))
      (fun l v hv => harrisSplitCentralWeightSpace_invariant τ l _ v hv) w.1
    rw [centralWeightProjection_mem hW.1 m w.1 s.1 s.2, hact, map_smul] at he
    have hsub : (weightValue(s, m) - charValue(s)) • centralWeightProjection hW.1 m w.1 = 0 := by
      rw [sub_smul, he, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hs.symm)
  refine ⟨⟨p.codRestrict Wχ hmem, mem_coefficientIntertwiners.mpr ⟨?_, ?_⟩⟩, ?_⟩
  · intro k v
    apply Subtype.ext
    change p (ρc k.1 v) = D.coefficientKRepresentation C ρ ((ιQ).groupHom k) (p v)
    rw [coefficientKRepresentation_actualUnitaryPairInclusion]
    exact (hp_comm (ρc k.1) (fun m w hw =>
      harrisSplitCentralWeightSpace_invariant τ m (j k.1) w hw) v).symm
  · intro X v
    apply Subtype.ext
    exact (hp_comm (ξc X) (fun m _ hv => cmHarrisUnitaryCoefficientLie_mem_weight D C ρ X m hv) v).symm
  · intro w
    apply Subtype.ext
    change p w.1 = w.1
    simp only [p, LinearMap.sum_apply]
    rw [Finset.sum_subset (Finset.filter_subset _ _) (fun m hm hm' => hzero w m hm hm'), hsum]

section Components

variable (S : CMHarrisCompactComponents D C U)

private local instance : Fintype S.index := @Fintype.ofFinite _ S.finite_index

local notation "restrictAt" i =>
  tensorMapCoefficientIntertwiners
    (cmHarrisSliceIntertwinerAt D C χ U (S.archimedean i) (S.finiteAdelic i)) inclW
local notation "insertAt" i =>
  tensorMapCoefficientIntertwiners
    (harrisUnitaryFamilySingle (cmHarrisComponentLatticeFamily D C S) i) idW

omit [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem cmHarrisComponentRestrictionTensor_eq_sum :
    tensorMapCoefficientIntertwiners (cmHarrisComponentRestrictionIntertwiner D C χ S) inclW =
      ∑ i : S.index, coefficientIntertwinersComp (restrictAt i) (insertAt i) := by
  apply Subtype.ext
  refine TensorProduct.ext' fun f w => ?_
  simp only [Submodule.coe_sum, LinearMap.sum_apply, coefficientIntertwinersComp, LinearMap.comp_apply,
    tensorMapCoefficientIntertwiners_coe, TensorProduct.map_tmul]
  change (cmHarrisAutomorphicSmoothRestriction D C χ S f) ⊗ₜ[ℂ] inclW.1 w =
    ∑ i : S.index, Pi.single i
      (cmHarrisSliceRestriction D C χ (S.archimedean i) (S.finiteAdelic i) f) ⊗ₜ[ℂ] inclW.1 w
  rw [← TensorProduct.sum_tmul]
  exact congrArg (fun v => v ⊗ₜ[ℂ] inclW.1 w)
    (Finset.univ_sum_single (cmHarrisAutomorphicSmoothRestriction D C χ S f)).symm

set_option maxHeartbeats 3200000 in
omit [IsScalarTower ℚ F A] in
private theorem cmHarrisComponentRestrictionCohomologyMap_eq_zero {q : ℕ}
    (c : (Q).cohomology ρT πT q)
    (hc : cmHarrisCochainCohomologyMap D C χ U ρ hpos q c = 0) :
    (Q).cohomologyMap
      (tensorMapCoefficientIntertwiners (cmHarrisComponentRestrictionIntertwiner D C χ S) inclW)
      q c = 0 := by
  rw [cmHarrisComponentRestrictionTensor_eq_sum D C χ U ρ S]
  refine cohomologyMap_sum_eq_zero (Q) (fun i => coefficientIntertwinersComp
    (restrictAt i) (insertAt i)) c (fun i => ?_)
  exact cohomologyMap_comp_eq_zero (Q) (restrictAt i) (insertAt i) c
    (cmHarrisSliceTensorAt_cohomologyMap_eq_zero D C χ U ρ hpos (S.archimedean i)
      (S.finiteAdelic i) c hc)

end Components

set_option maxHeartbeats 3200000 in
omit [IsScalarTower ℚ F A] in
/-- **Injectivity of the global-form map.** For division data, a relative cohomology
class whose global form is exact restricts trivially to the whole compact component atlas.
Component restriction detects the class using the split inclusion of coefficients. -/
theorem cmHarrisCochainCohomologyMap_injective (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (q : ℕ) :
    Function.Injective (cmHarrisCochainCohomologyMap D C χ U ρ hpos q) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨S⟩ := cmHarrisCompactComponents D C U hdiv
  obtain ⟨p, hp⟩ := exists_cmHarrisCharacterCoefficientRetraction D C χ ρ
  have hi := cmHarrisComponentRestriction_cohomologyMap_injective D C χ S inclW p hp q
  apply hi
  rw [map_zero]
  exact cmHarrisComponentRestrictionCohomologyMap_eq_zero D C χ U ρ hpos S c hc

end PEL.HarrisTaylorCMWeilLevel

end Langlands.Shimura
