import Langlands.Cohomology.CompactScalarExtension
import Langlands.Cohomology.AcyclicResolution.Composition
import Langlands.Cohomology.ExactBaseChange.ResolutionMap

/-! # The extension-of-scalars map on ordinary cohomology, computed by a resolution

For a field extension `K → L`, a compact Hausdorff space `X`, a sheaf `F_K` of `K`-modules and
`φ : F_K ⟶ res F_L`, `baseChangeMap` is the `L`-linear extension of the map induced by `φ`.
`bijective_baseChangeMap` proves it bijective when `F_L` is the sheaf of locally finite families
of sections of `F_K` indexed by a basis of `L`, as in
`CompactScalarExtension.nonempty_baseChange_linearEquiv`. `baseChangeEquiv` computes the target
with any resolution of `F_L` by sheaves acyclic for ordinary cohomology.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

set_option autoImplicit false

universe u

namespace Langlands.Cohomology.CompactScalarExtensionMap

open Langlands.Sheaf TopologicalDerivedSections CompactDirectSum CompactScalarExtension

variable {X : TopCat.{u}} {K L : Type u} [Field K] [Field L] [Algebra K L]

section Abstract

variable {FK : TopCat.Sheaf (ModuleCat.{u} K) X} {FL : TopCat.Sheaf (ModuleCat.{u} L) X}
  (φ : FK ⟶ (res X K L).obj FL) {M : ModuleCat.{u} L} (n : ℕ)
  (ρ : ((Γ X K).rightDerived n).obj ((res X K L).obj FL) ⟶
    (ModuleCat.restrictScalars.{u} (algebraMap K L)).obj M)

/-- The `K`-linear map `Hⁿ(X, F_K) → M` induced by `φ` followed by `ρ`. -/
def cohomologyToModule : ((Γ X K).rightDerived n).obj FK ⟶
    (ModuleCat.restrictScalars.{u} (algebraMap K L)).obj M :=
  ((Γ X K).rightDerived n).map φ ≫ ρ

/-- The `L`-linear extension `L ⊗[K] Hⁿ(X, F_K) → M` of `cohomologyToModule φ n ρ`. -/
def baseChangeMap : L ⊗[K] ((Γ X K).rightDerived n).obj FK →ₗ[L] M :=
  letI : Module K M := Module.compHom M (algebraMap K L)
  haveI : IsScalarTower K L M :=
    ⟨fun k l x => by
      change (k • l) • x = (algebraMap K L k) • (l • x)
      rw [Algebra.smul_def, mul_smul]⟩
  LinearMap.liftBaseChange L
    { toFun := fun x => ((cohomologyToModule φ n ρ).hom x : M)
      map_add' := fun x y => map_add (cohomologyToModule φ n ρ).hom x y
      map_smul' := fun k x => map_smul (cohomologyToModule φ n ρ).hom k x }

theorem baseChangeMap_tmul (l : L) (x : ((Γ X K).rightDerived n).obj FK) :
    baseChangeMap φ n ρ (l ⊗ₜ[K] x) =
      l • ((ρ.hom ((((Γ X K).rightDerived n).map φ).hom x) : M)) := by
  let : Module K M := Module.compHom M (algebraMap K L)
  have : IsScalarTower K L M :=
    ⟨fun k l x => by
      change (k • l) • x = (algebraMap K L k) • (l • x)
      rw [Algebra.smul_def, mul_smul]⟩
  exact LinearMap.liftBaseChange_tmul _ _ _ _

variable [CompactSpace X] [T2Space X]

open LocallyFiniteSum in
/-- The extension-of-scalars map is bijective when `ρ` is an isomorphism turning
multiplication by scalars on `F_L` into multiplication on `M`, and `φ` identifies the locally
finite families of sections of `F_K` indexed by a basis of `L` with `F_L`. -/
theorem bijective_baseChangeMap [IsIso ρ]
    (hρ : ∀ (z : L) (x : ((Γ X K).rightDerived n).obj ((res X K L).obj FL)),
      ((ρ.hom ((((Γ X K).rightDerived n).map ((res X K L).map (smulEnd FL z))).hom x) : M)) =
        z • (ρ.hom x : M))
    {B : Type u} (b : Module.Basis B K L) (e : sheaf B FK ≅ (res X K L).obj FL)
    (he : ∀ i : B, (singleNat i).app FK ≫ e.hom = φ ≫ (res X K L).map (smulEnd FL (b i))) :
    Function.Bijective (baseChangeMap φ n ρ) := by
  classical
  let HK := ((Γ X K).rightDerived n).obj FK
  let : Module K M := Module.compHom M (algebraMap K L)
  have : IsScalarTower K L M :=
    ⟨fun k l x => by
      change (k • l) • x = (algebraMap K L k) • (l • x)
      rw [Algebra.smul_def, mul_smul]⟩
  let Hφ := ((Γ X K).rightDerived n).map φ
  let β : (B →₀ HK) ≃ₗ[K] L ⊗[K] HK :=
    (TensorProduct.finsuppScalarLeft K HK B).symm ≪≫ₗ b.repr.symm.rTensor HK
  have hβ (i : B) (c : HK) : β (Finsupp.single i c) = b i ⊗ₜ[K] c := by
    simp [β, TensorProduct.finsuppScalarLeft_symm_apply_single]
  let HKs := ((Γ X K).rightDerived n).obj (sheaf B FK)
  let Ψ : (B →₀ HK) →ₗ[K] HKs := Finsupp.lsum ℕ (fun i : B =>
    (((Γ X K).rightDerived n).map ((singleNat i).app FK)).hom)
  have hΨ : Function.Bijective Ψ := lsum_cohomology_bijective B FK n
  let ρe : HKs →ₗ[K] M := ((((Γ X K).rightDerived n).map e.hom ≫ ρ).hom : HKs →ₗ[K] M)
  have hρe : Function.Bijective ρe :=
    ConcreteCategory.bijective_of_isIso (((Γ X K).rightDerived n).map e.hom ≫ ρ)
  have hcomp : ((baseChangeMap φ n ρ).restrictScalars K) ∘ₗ β.toLinearMap = ρe ∘ₗ Ψ := by
    apply Finsupp.lhom_ext
    intro i c
    change baseChangeMap φ n ρ (β (Finsupp.single i c)) = ρe (Ψ (Finsupp.single i c))
    rw [hβ, baseChangeMap_tmul]
    have hΨi : Ψ (Finsupp.single i c) =
        (((Γ X K).rightDerived n).map ((singleNat i).app FK)).hom c :=
      Finsupp.lsum_single _ _ _ _
    rw [hΨi]
    change b i • (ρ.hom (Hφ.hom c) : M) = (ρ.hom ((((Γ X K).rightDerived n).map e.hom).hom
      ((((Γ X K).rightDerived n).map ((singleNat i).app FK)).hom c)) : M)
    rw [← hρ (b i) (Hφ.hom c)]
    congr 1
    have h := congrArg (fun ψ => (((Γ X K).rightDerived n).map ψ).hom c) (he i)
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h.symm.trans (congrArg (fun ψ => ψ.hom c)
      (((Γ X K).rightDerived n).map_comp ((singleNat i).app FK) e.hom))
  have h : Function.Bijective (((baseChangeMap φ n ρ).restrictScalars K) ∘ₗ β.toLinearMap) := by
    rw [hcomp]
    exact hρe.comp hΨ
  exact (Function.Bijective.of_comp_iff (baseChangeMap φ n ρ) β.bijective).mp h

end Abstract

section Resolution

instance res_preservesHomology : (res X K L).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (RestrictScalarsSheaf.map_exact (algebraMap K L))

variable [CompactSpace X] [T2Space X]

/-- On a compact Hausdorff space, restriction of scalars keeps a sheaf acyclic for ordinary
cohomology in a positive degree. -/
theorem isZero_rightDerived_res (G : TopCat.Sheaf (ModuleCat.{u} L) X) (n : ℕ)
    (hG : IsZero (((Γ X L).rightDerived (n + 1)).obj G)) :
    IsZero (((Γ X K).rightDerived (n + 1)).obj ((res X K L).obj G)) := by
  let J := injectiveResolution G
  have h₁ : IsZero ((Lcomplex J).homology (n + 1)) :=
    hG.of_iso (J.isoRightDerivedObj (Γ X L) (n + 1)).symm
  have h₂ : IsZero ((ModuleCat.restrictScalars.{u} (algebraMap K L)).obj
      ((Lcomplex J).homology (n + 1))) :=
    Functor.map_isZero _ h₁
  exact h₂.of_iso (asIso (rho (K := K) J (n + 1)))

variable {FL : TopCat.Sheaf (ModuleCat.{u} L) X}
  {Ω : CochainComplex (TopCat.Sheaf (ModuleCat.{u} L) X) ℕ}
  (ε : (CochainComplex.single₀ _).obj FL ⟶ Ω) [QuasiIso ε]

/-- The restriction of scalars of the resolution `ε`. -/
abbrev resAug : (CochainComplex.single₀ _).obj ((res X K L).obj FL) ⟶
    ((res X K L).mapHomologicalComplex _).obj Ω :=
  AcyclicResolution.mapResolutionAugmentation (res X K L) ε

instance quasiIso_resAug : QuasiIso (resAug (K := K) ε) := by
  unfold resAug AcyclicResolution.mapResolutionAugmentation
  infer_instance

/-- Global sections of the resolution, a complex of `L`-modules. -/
abbrev sectionsComplex (Ω : CochainComplex (TopCat.Sheaf (ModuleCat.{u} L) X) ℕ) :
    CochainComplex (ModuleCat.{u} L) ℕ :=
  ((Γ X L).mapHomologicalComplex _).obj Ω

variable (hΩ : ∀ i n : ℕ, IsZero (((Γ X L).rightDerived (n + 1)).obj (Ω.X i)))

include hΩ in
theorem isIso_resolutionComparison_resAug (n : ℕ) :
    IsIso (AcyclicResolution.resolutionComparison (Γ X K) (resAug (K := K) ε) n) :=
  ExactBaseChange.isIso_resolutionComparison_of_acyclic (Γ X K) (resAug (K := K) ε)
    (fun i k => isZero_rightDerived_res (Ω.X i) k (hΩ i k)) n

/-- The `K`-linear isomorphism from the cohomology of the restriction of scalars of `F_L` to
the cohomology of the global sections of the `L`-resolution `Ω`. -/
def resRho (n : ℕ) : ((Γ X K).rightDerived n).obj ((res X K L).obj FL) ⟶
    (ModuleCat.restrictScalars.{u} (algebraMap K L)).obj ((sectionsComplex Ω).homology n) :=
  haveI := isIso_resolutionComparison_resAug (K := K) ε hΩ n
  inv (AcyclicResolution.resolutionComparison (Γ X K) (resAug (K := K) ε) n) ≫
    (((sectionsComplex Ω).sc n).mapHomologyIso
      (ModuleCat.restrictScalars.{u} (algebraMap K L))).hom

instance isIso_resRho (n : ℕ) : IsIso (resRho (K := K) ε hΩ n) := by
  have := isIso_resolutionComparison_resAug (K := K) ε hΩ n
  exact IsIso.comp_isIso' inferInstance (Iso.isIso_hom _)

omit [CompactSpace X] [T2Space X] [QuasiIso ε] in
/-- Multiplication by a scalar on a complex of sheaves of `L`-modules. -/
def smulChain' (Ω : CochainComplex (TopCat.Sheaf (ModuleCat.{u} L) X) ℕ) (z : L) : Ω ⟶ Ω where
  f n := smulEnd (Ω.X n) z
  comm' i j _ := (smulEnd_naturality (Ω.d i j) z).symm

omit [CompactSpace X] [T2Space X] [QuasiIso ε] in
theorem ε_smulChain (z : L) :
    ε ≫ smulChain' Ω z = (CochainComplex.single₀ _).map (smulEnd FL z) ≫ ε := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero]
  change ε.f 0 ≫ smulEnd (Ω.X 0) z = smulEnd _ z ≫ ε.f 0
  exact smulEnd_naturality (ε.f 0) z

theorem resRho_smul (n : ℕ) (z : L) (x : ((Γ X K).rightDerived n).obj ((res X K L).obj FL)) :
    (((resRho (K := K) ε hΩ n).hom
      ((((Γ X K).rightDerived n).map ((res X K L).map (smulEnd FL z))).hom x)) :
        (sectionsComplex Ω).homology n) =
      z • ((resRho (K := K) ε hΩ n).hom x : (sectionsComplex Ω).homology n) := by
  have := isIso_resolutionComparison_resAug (K := K) ε hΩ n
  let rc := AcyclicResolution.resolutionComparison (Γ X K) (resAug (K := K) ε) n
  let Hg := ((Γ X K).mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map
    (((res X K L).mapHomologicalComplex _).map (smulChain' Ω z))
  have hsq : resAug (K := K) ε ≫ ((res X K L).mapHomologicalComplex _).map (smulChain' Ω z) =
      (CochainComplex.single₀ _).map ((res X K L).map (smulEnd FL z)) ≫ resAug (K := K) ε :=
    AcyclicResolution.mapResolutionAugmentation_naturality (res X K L) ε ε (smulEnd FL z)
      (smulChain' Ω z) (ε_smulChain ε z)
  have h1 : Hg ≫ rc = rc ≫ ((Γ X K).rightDerived n).map ((res X K L).map (smulEnd FL z)) :=
    AcyclicResolution.resolutionComparison_naturality (Γ X K) (resAug (K := K) ε)
      (resAug (K := K) ε) ((res X K L).map (smulEnd FL z))
      (((res X K L).mapHomologicalComplex _).map (smulChain' Ω z)) hsq n
  have h1' : ((Γ X K).rightDerived n).map ((res X K L).map (smulEnd FL z)) ≫ inv rc =
      inv rc ≫ Hg := by
    rw [IsIso.comp_inv_eq, Category.assoc, h1, IsIso.inv_hom_id_assoc]
  let S := (sectionsComplex Ω).sc n
  let φS : S ⟶ S := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} L)
    (ComplexShape.up ℕ) n).map (((Γ X L).mapHomologicalComplex _).map (smulChain' Ω z))
  have hφS : φS = z • 𝟙 S := by
    ext <;> rfl
  have h3 : ShortComplex.homologyMap φS = z • 𝟙 _ := by
    rw [hφS, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
  have h2 := ShortComplex.mapHomologyIso_hom_naturality φS
    (ModuleCat.restrictScalars.{u} (algebraMap K L))
  have e₁ := congrArg (fun ψ => ψ.hom x) h1'
  have e₂ := congrArg (fun ψ => ψ.hom ((inv rc).hom x)) h2
  change (S.mapHomologyIso (ModuleCat.restrictScalars.{u} (algebraMap K L))).hom.hom
      ((inv rc).hom ((((Γ X K).rightDerived n).map ((res X K L).map (smulEnd FL z))).hom x)) =
    z • (S.mapHomologyIso (ModuleCat.restrictScalars.{u} (algebraMap K L))).hom.hom
      ((inv rc).hom x)
  rw [show (inv rc).hom ((((Γ X K).rightDerived n).map ((res X K L).map (smulEnd FL z))).hom x) =
    Hg.hom ((inv rc).hom x) from e₁]
  refine e₂.trans ?_
  change ((ModuleCat.restrictScalars.{u} (algebraMap K L)).map
    (ShortComplex.homologyMap φS)).hom _ = _
  rw [h3]
  rfl

open LocallyFiniteSum in
/-- **Extension of scalars through an acyclic resolution.** For a resolution `Ω` of `F_L` by
sheaves acyclic for ordinary cohomology, and `φ`, `b`, `e` as in
`CompactScalarExtension.nonempty_baseChange_linearEquiv`, the `L`-linear map
`L ⊗[K] Hⁿ(X, F_K) → Hⁿ(Γ(X, Ω))` induced by `φ` is bijective. -/
theorem bijective_baseChangeMap_resRho {FK : TopCat.Sheaf (ModuleCat.{u} K) X}
    (φ : FK ⟶ (res X K L).obj FL) (n : ℕ) {B : Type u} (b : Module.Basis B K L)
    (e : sheaf B FK ≅ (res X K L).obj FL)
    (he : ∀ i : B, (singleNat i).app FK ≫ e.hom = φ ≫ (res X K L).map (smulEnd FL (b i))) :
    Function.Bijective (baseChangeMap φ n (resRho (K := K) ε hΩ n)) :=
  bijective_baseChangeMap φ n (resRho (K := K) ε hΩ n) (resRho_smul ε hΩ n) b e he

open LocallyFiniteSum in
/-- The `L`-linear isomorphism `L ⊗[K] Hⁿ(X, F_K) ≃ Hⁿ(Γ(X, Ω))` given by
`baseChangeMap φ n (resRho ε hΩ n)`. -/
def baseChangeEquiv {FK : TopCat.Sheaf (ModuleCat.{u} K) X}
    (φ : FK ⟶ (res X K L).obj FL) (n : ℕ) {B : Type u} (b : Module.Basis B K L)
    (e : sheaf B FK ≅ (res X K L).obj FL)
    (he : ∀ i : B, (singleNat i).app FK ≫ e.hom = φ ≫ (res X K L).map (smulEnd FL (b i))) :
    L ⊗[K] ((Γ X K).rightDerived n).obj FK ≃ₗ[L] (sectionsComplex Ω).homology n :=
  LinearEquiv.ofBijective _ (bijective_baseChangeMap_resRho ε hΩ φ n b e he)

open LocallyFiniteSum in
theorem baseChangeEquiv_apply {FK : TopCat.Sheaf (ModuleCat.{u} K) X}
    (φ : FK ⟶ (res X K L).obj FL) (n : ℕ) {B : Type u} (b : Module.Basis B K L)
    (e : sheaf B FK ≅ (res X K L).obj FL)
    (he : ∀ i : B, (singleNat i).app FK ≫ e.hom = φ ≫ (res X K L).map (smulEnd FL (b i)))
    (x : L ⊗[K] ((Γ X K).rightDerived n).obj FK) :
    baseChangeEquiv ε hΩ φ n b e he x = baseChangeMap φ n (resRho (K := K) ε hΩ n) x :=
  rfl

end Resolution

end Langlands.Cohomology.CompactScalarExtensionMap
