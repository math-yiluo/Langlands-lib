import Langlands.Shimura.PEL.HarrisTaylorCMComponentSpectralLifts

/-! # The fixed-character comparison for the norm-one pair at small level -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct DirectSum

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 80000
set_option Elab.async false
set_option cleanup.letToHave false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 2000] quotientBorel

private theorem mem_range_of_spectral_sum {J X A B : Type*} [DecidableEq J]
    {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    (f : A →ₗ[ℂ] B) (g : X →ₗ[ℂ] B) (inc : ∀ j, V j →ₗ[ℂ] X)
    (lift : ∀ j, V j →ₗ[ℂ] A) (hf : ∀ j, f.comp (lift j) = g.comp (inc j))
    (hs : Function.Surjective (DirectSum.toModule ℂ J X inc)) (x : X) :
    g x ∈ LinearMap.range f := by
  obtain ⟨y, rfl⟩ := hs x
  have he : f.comp (DirectSum.toModule ℂ J A lift) = g.comp (DirectSum.toModule ℂ J X inc) := by
    apply DirectSum.linearMap_ext
    intro j
    ext v
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof]
    exact LinearMap.congr_fun (hf j) v
  exact ⟨DirectSum.toModule ℂ J A lift y, LinearMap.congr_fun he y⟩

private theorem surjective_of_sum_mem_range {J A B : Type*} [Fintype J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (f : A →ₗ[ℂ] B) (u : J → B →ₗ[ℂ] B) (hu : ∑ i, u i = LinearMap.id)
    (hmem : ∀ i x, u i x ∈ LinearMap.range f) : Function.Surjective f := by
  intro x
  have hx : ∑ i, u i x ∈ LinearMap.range f :=
    Submodule.sum_mem _ (fun i _ => hmem i x)
  rwa [← LinearMap.sum_apply, hu, LinearMap.id_apply] at hx

private theorem mem_range_of_comp {A B X : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup X] [Module ℂ X]
    (f : A →ₗ[ℂ] B) (u : B →ₗ[ℂ] B) (a : B →ₗ[ℂ] X) (b : X →ₗ[ℂ] B)
    (h : u = b.comp a) (hb : ∀ y, b y ∈ LinearMap.range f) (x : B) :
    u x ∈ LinearMap.range f := by
  rw [h, LinearMap.comp_apply]
  exact hb (a x)

private theorem subsingleton_cohomology {K 𝔤 V : Type*} [Group K] [LieRing 𝔤]
    [LieAlgebra ℂ 𝔤] [AddCommGroup V] [Module ℂ V] [Subsingleton V]
    (P : HarishChandraPair K 𝔤) (ρ : Representation ℂ K V)
    (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (q : ℕ) : Subsingleton (P.cohomology ρ π q) := by
  haveI : Subsingleton (P.cocycles ρ π q) :=
    ⟨fun a b => Subtype.ext (AlternatingMap.ext fun _ => Subsingleton.elim _ _)⟩
  exact (Submodule.Quotient.mk_surjective _).subsingleton

private theorem surjective_cohomology_with_split_coefficients
    {K 𝔤 V X E₁ E₂ : Type*} [Group K] [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    (P : HarishChandraPair K 𝔤)
    {ρV : Representation ℂ K V} {πV : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V}
    {ρX : Representation ℂ K X} {πX : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ X}
    {σ₁ : Representation ℂ K E₁} {τ₁ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ E₁}
    {σ₂ : Representation ℂ K E₂} {τ₂ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ E₂}
    (f : coefficientIntertwiners ρV πV ρX πX)
    (g : coefficientIntertwiners σ₁ τ₁ σ₂ τ₂) (s : coefficientIntertwiners σ₂ τ₂ σ₁ τ₁)
    (hs : ∀ w, s.val (g.val w) = w) (q : ℕ)
    (hf : Function.Surjective (P.cohomologyMap (tensorRightCoefficientIntertwiners σ₂ τ₂ f) q)) :
    Function.Surjective (P.cohomologyMap (tensorRightCoefficientIntertwiners σ₁ τ₁ f) q) := by
  let f₁ := tensorRightCoefficientIntertwiners σ₁ τ₁ f
  let f₂ := tensorRightCoefficientIntertwiners σ₂ τ₂ f
  let gX := tensorMapCoefficientIntertwiners (coefficientIntertwinersId ρX πX) g
  let sX := tensorMapCoefficientIntertwiners (coefficientIntertwinersId ρX πX) s
  let sV := tensorMapCoefficientIntertwiners (coefficientIntertwinersId ρV πV) s
  have hcomp : coefficientIntertwinersComp sV f₁ = coefficientIntertwinersComp f₂ sX := by
    apply Subtype.ext
    exact TensorProduct.ext' (fun _ _ => rfl)
  have hsplit : coefficientIntertwinersComp gX sX =
      coefficientIntertwinersId (ρX.tprod σ₁) (lieTensorRepresentation πX τ₁) := by
    apply Subtype.ext
    refine TensorProduct.ext' fun v w => ?_
    change v ⊗ₜ[ℂ] s.val (g.val w) = v ⊗ₜ[ℂ] w
    rw [hs]
  intro x
  obtain ⟨y, hy⟩ := hf (P.cohomologyMap gX q x)
  refine ⟨P.cohomologyMap sV q y, ?_⟩
  change ((P.cohomologyMap f₁ q).comp (P.cohomologyMap sV q)) y = x
  rw [← cohomologyMap_comp, hcomp, cohomologyMap_comp, LinearMap.comp_apply, hy]
  change ((P.cohomologyMap sX q).comp (P.cohomologyMap gX q)) x = x
  rw [← cohomologyMap_comp, hsplit, cohomologyMap_id, LinearMap.id_apply]

private theorem injective_tensor_cohomology_of_factor
    {K 𝔤 V X Y E₁ E₂ : Type*} [Group K] [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] (P : HarishChandraPair K 𝔤)
    {ρV : Representation ℂ K V} {πV : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V}
    {ρX : Representation ℂ K X} {πX : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ X}
    {ρY : Representation ℂ K Y} {πY : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ Y}
    {σ₁ : Representation ℂ K E₁} {τ₁ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ E₁}
    {σ₂ : Representation ℂ K E₂} {τ₂ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ E₂}
    (f : coefficientIntertwiners ρV πV ρX πX)
    (g : coefficientIntertwiners ρX πX ρY πY)
    (t : coefficientIntertwiners ρV πV ρY πY) (h : t.val = g.val.comp f.val)
    (e : coefficientIntertwiners σ₁ τ₁ σ₂ τ₂) (q : ℕ)
    (hinj : Function.Injective (P.cohomologyMap (tensorMapCoefficientIntertwiners t e) q)) :
    Function.Injective (P.cohomologyMap (tensorRightCoefficientIntertwiners σ₁ τ₁ f) q) := by
  let F := tensorRightCoefficientIntertwiners σ₁ τ₁ f
  let G := tensorMapCoefficientIntertwiners g e
  have he : tensorMapCoefficientIntertwiners t e = coefficientIntertwinersComp F G := by
    apply Subtype.ext
    refine TensorProduct.ext' fun v w => ?_
    change t.val v ⊗ₜ[ℂ] e.val w = g.val (f.val v) ⊗ₜ[ℂ] e.val w
    rw [h, LinearMap.comp_apply]
  rw [he, cohomologyMap_comp] at hinj
  intro x y hxy
  exact hinj (congrArg (P.cohomologyMap G q) hxy)

attribute [local instance] cmHarrisCochainNestedAddCommGroup cmHarrisCochainFintypeEmb

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  (χ : positiveRealScalars →* ℂˣ)
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "n" => r + 1
local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "z" => D.positiveRealScalarStabilizer C
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "had" => D.positiveRealScalarStabilizer_ad C
local notation "Kc" => harrisUnitaryCompact n I d
local notation "Q" => harrisUnitaryStabilizerPair n I d
local notation "ιQ" => D.actualUnitaryPairInclusion C

private local instance : AddCommGroup (D.automorphicCharacterForms C z χ) := Submodule.addCommGroup _
private local instance : AddCommGroup (D.rationalCharacterFunctions C z χ) := Submodule.addCommGroup _

local notation "Wχ" => D.coefficientCharacterVectors C z χ⁻¹ ρ
local notation "σχ" => (D.coefficientCharacterKAction C z χ⁻¹ hz ρ).comp (ιQ).groupHom
local notation "τχ" => (D.coefficientCharacterLieAction C z χ⁻¹ had ρ).comp (ιQ).lieHom
local notation "σc" => (cmHarrisUnitaryCoefficientRep D C ρ).comp (Kc).subtype
local notation "τc" => cmHarrisUnitaryCoefficientLie D C ρ
local notation "inclW" => cmHarrisCharacterCoefficientInclusion D C χ ρ
local notation "TC" => tensorRightCoefficientIntertwiners σc τc
local notation "Tχ" => tensorRightCoefficientIntertwiners σχ τχ

variable {U : SmallCMLevel D} (S : CMHarrisCompactComponents D C U)

local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "Forms" => fixedVectors (R := ℂ)
  (V := D.automorphicCharacterForms C z χ) (D.automorphicCharacterFiniteAction C z χ) Kf
local notation "Level" => CMHarrisSmoothLevel D C χ Kf
local notation "κ" => (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom.comp
  (harrisUnitaryCompactInclusion n I d)
local notation "ι" => (D.complexLieChartEquiv C).symm.toLieHom.comp
  (harrisUnitaryLieInclusion n I)
local notation "σs" => (cmHarrisSmoothLevelKAction D C χ Kf).comp κ
local notation "τs" => (cmHarrisSmoothLevelLieAction D C χ Kf).comp ι
local notation "σf" => cmHarrisLevelUnitaryKAction D C χ (U := U)
local notation "τf" => cmHarrisLevelUnitaryLieAction D C χ (U := U)
local notation "Bc" => Level ⊗[ℂ] (ℂ ⊗[K] W)
local notation "σBc" => Representation.tprod σs σc
local notation "τBc" => lieTensorRepresentation τs τc
local notation "Φ" => cmHarrisFormsToSmoothUnitaryLevel D C χ Kf
local notation "res" => cmHarrisSmoothComponentIntertwiner D C χ S
local notation "Γ" => cmHarrisComponentLatticeFamily D C S
local notation "Family" => ∀ i : S.index, harrisUnitarySmoothQuotient n I d (Γ i)
local notation "liftAt" i => cmHarrisSmoothComponentLift D C χ S i
local notation "projAt" i => coefficientIntertwinersComp res (harrisUnitaryFamilyProj Γ i)

private theorem component_lift_cohomology_mem_range [Nontrivial Level] (i : S.index) (q : ℕ) :
    ∀ x, (Q).cohomologyMap (TC (liftAt i)) q x ∈
      LinearMap.range ((Q).cohomologyMap (TC Φ) q) := by
  letI := S.discrete i
  letI := S.compact i
  have hπ : IsHarrisUnitarySmoothQuotientDifferential n I d (Γ i)
      (harrisUnitarySmoothLieAction (Γ i)) :=
    isHarrisUnitarySmoothQuotientDifferential_harrisUnitarySmoothLieAction
  have hdecomp := exists_harrisUnitaryMatsushimaInclusions (Δ := Γ i) C.rank_gt_one hπ
  obtain ⟨H, J, T, hT⟩ := hdecomp
  have hsurj := hT (ℂ ⊗[K] W) (cmHarrisUnitaryCoefficientRep D C ρ) τc
    (isHarrisUnitaryDifferential_cmHarrisUnitaryCoefficientLie D C ρ) q
  have hLift (j : J) := exists_cmHarrisComponentSpectralLift D C χ S i H (T j)
  let a := fun j => Classical.choose (hLift j)
  have ha (j : J) := Classical.choose_spec (hLift j)
  let inc := fun j => (Q).cohomologyMap (tensorCoefficientIntertwiners σc τc (T j).inclusion) q
  let lifts := fun j => (Q).cohomologyMap (TC (a j)) q
  have hfactor (j : J) : ((Q).cohomologyMap (TC Φ) q).comp (lifts j) =
      ((Q).cohomologyMap (TC (liftAt i)) q).comp (inc j) := by
    letI : AddCommGroup (T j).space := Submodule.addCommGroup _
    have he : coefficientIntertwinersComp (TC (a j)) (TC Φ) =
        coefficientIntertwinersComp (tensorCoefficientIntertwiners σc τc (T j).inclusion)
          (TC (liftAt i)) := by
      apply Subtype.ext
      refine TensorProduct.ext' fun v w => ?_
      change ((Φ).val ((a j).val v)) ⊗ₜ[ℂ] w = ((liftAt i).val ((T j).inclusion.val v)) ⊗ₜ[ℂ] w
      exact congrArg (fun u : Level => u ⊗ₜ[ℂ] w) (LinearMap.congr_fun (ha j) v)
    have h₁ := (Q).cohomologyMap_comp (TC (a j)) (TC Φ) q
    have h₂ := (Q).cohomologyMap_comp (tensorCoefficientIntertwiners σc τc (T j).inclusion)
      (TC (liftAt i)) q
    have hc := congrArg (fun t => (Q).cohomologyMap
      (V := (T j).space ⊗[ℂ] (ℂ ⊗[K] W)) (W := Bc) t q) he
    exact h₁.symm.trans (hc.trans h₂)
  have hmem := mem_range_of_spectral_sum (J := J)
    (V := fun j => (Q).tensorCohomology (T j).compactAction (T j).lieAction σc τc q)
    (X := (Q).tensorCohomology (harrisUnitarySmoothCompactAction n I d (Γ i))
      (harrisUnitarySmoothLieAction (Γ i)) σc τc q)
    (A := (Q).tensorCohomology σf τf σc τc q) (B := (Q).tensorCohomology σs τs σc τc q)
    ((Q).cohomologyMap (TC Φ) q) ((Q).cohomologyMap (TC (liftAt i)) q)
    inc lifts hfactor hsurj
  exact hmem

include S in
private theorem cmHarrisUnitaryFullCoefficient_surjective (q : ℕ) :
    Function.Surjective ((Q).cohomologyMap (TC Φ) q) := by
  by_cases h : Nontrivial Level
  · letI := h
    letI : Fintype S.index := @Fintype.ofFinite _ S.finite_index
    let endo (i : S.index) : coefficientIntertwiners σBc τBc σBc τBc :=
      coefficientIntertwinersComp (TC (projAt i)) (TC (liftAt i))
    have he : ∑ i, endo i = coefficientIntertwinersId σBc τBc := by
      apply Subtype.ext
      refine TensorProduct.ext' fun v w => ?_
      simp only [Submodule.coe_sum, LinearMap.sum_apply]
      change (∑ i : S.index, ((liftAt i).val ((projAt i).val v)) ⊗ₜ[ℂ] w) = v ⊗ₜ[ℂ] w
      rw [← TensorProduct.sum_tmul]
      apply congrArg (fun u : Level => u ⊗ₜ[ℂ] w)
      apply (cmHarrisSmoothComponentEquiv D C S χ).injective
      change (res).val (∑ i : S.index, (liftAt i).val ((projAt i).val v)) = (res).val v
      rw [map_sum]
      have hpart (i : S.index) : (res).val ((liftAt i).val ((projAt i).val v)) =
          Pi.single i ((res).val v i) :=
        cmHarrisSmoothComponentRestriction_gluing D C χ S
          ((harrisUnitaryFamilySingle Γ i).val ((projAt i).val v))
      simp only [hpart]
      exact Finset.univ_sum_single ((res).val v)
    let M := (Q).cohomologyMapLinear (V := Bc) (W := Bc)
      (ρV := σBc) (πV := τBc) (ρW := σBc) (πW := τBc) q
    have hid := (Q).cohomologyMap_id (ρV := σBc) (πV := τBc) q
    have hre : (∑ i, M (endo i)) = LinearMap.id :=
      (map_sum M endo Finset.univ).symm.trans ((congrArg M he).trans hid)
    refine surjective_of_sum_mem_range ((Q).cohomologyMap (TC Φ) q) (M ∘ endo) hre ?_
    intro i x
    let a := (Q).cohomologyMap (TC (projAt i)) q
    let b := (Q).cohomologyMap (TC (liftAt i)) q
    have hcomp : M (endo i) = b.comp a :=
      (Q).cohomologyMap_comp (TC (projAt i)) (TC (liftAt i)) q
    exact mem_range_of_comp ((Q).cohomologyMap (TC Φ) q) (M (endo i)) a b hcomp
      (component_lift_cohomology_mem_range D C χ ρ S i q) x
  · letI : Subsingleton Level := not_nontrivial_iff_subsingleton.mp h
    letI : Subsingleton Bc := inferInstance
    have hzero := subsingleton_cohomology (Q) σBc τBc q
    intro x
    exact ⟨0, hzero.elim _ x⟩

include S in
private theorem cmHarrisUnitarySmoothComparison_injective
    (p : coefficientIntertwiners σc τc σχ τχ)
    (hp : ∀ w, p.val ((inclW).val w) = w) (q : ℕ) :
    Function.Injective ((Q).cohomologyMap (Tχ Φ) q) := by
  let e := inclW
  let t := cmHarrisComponentRestrictionIntertwiner D C χ S
  have he : t.val = (res).val.comp ((Φ).val) := by
    refine LinearMap.ext fun v => ?_
    funext i
    apply Subtype.ext
    funext x
    exact Quotient.inductionOn' x fun _ => rfl
  have hinj := cmHarrisComponentRestriction_cohomologyMap_injective D C χ S
    (W₁ := Wχ) (W₂ := ℂ ⊗[K] W) (σ₁ := σχ) (τ₁ := τχ) (σ₂ := σc) (τ₂ := τc) e p hp q
  have hi := injective_tensor_cohomology_of_factor (Q)
    (V := Forms) (X := Level) (Y := Family) (E₁ := Wχ) (E₂ := ℂ ⊗[K] W)
    (ρV := σf) (πV := τf) (ρX := σs) (πX := τs)
    (ρY := harrisUnitaryFamilyCompactAction Γ) (πY := harrisUnitaryFamilyDifferential Γ)
    (σ₁ := σχ) (τ₁ := τχ) (σ₂ := σc) (τ₂ := τc) Φ res t he e q hinj
  exact hi

include S in
/-- At small level the inclusion of fixed-character forms into smooth functions is bijective
on relative cohomology of the norm-one pair with the inverse-character coefficients. -/
theorem cmHarrisUnitarySmoothComparison (q : ℕ) :
    Function.Bijective ((Q).cohomologyMap (Tχ Φ) q) := by
  have hsplit := exists_cmHarrisCharacterCoefficientRetraction D C χ ρ
  obtain ⟨p, hp⟩ := hsplit
  refine ⟨cmHarrisUnitarySmoothComparison_injective D C χ ρ S p hp q, ?_⟩
  have hfull := cmHarrisUnitaryFullCoefficient_surjective D C χ ρ S q
  have hsurj := surjective_cohomology_with_split_coefficients (Q) Φ inclW p hp q hfull
  exact hsurj

/-- The norm-one comparison equivalence whose forward map is induced by inclusion. -/
abbrev cmHarrisUnitarySmoothComparisonEquiv (q : ℕ) :=
  LinearEquiv.ofBijective ((Q).cohomologyMap (Tχ Φ) q)
    (cmHarrisUnitarySmoothComparison D C χ ρ S q)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
