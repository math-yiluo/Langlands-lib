import Langlands.Cohomology.CompactDirectSum
import Langlands.Sheaf.RestrictScalarsSheaf
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Homology.Linear
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-! # Extension of scalars for ordinary cohomology on compact Hausdorff spaces -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct

set_option autoImplicit false

universe u

namespace Langlands.Cohomology.CompactScalarExtension

open Langlands.Sheaf TopologicalDerivedSections CompactDirectSum

variable {X : TopCat.{u}} {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- Restriction of scalars from `L` to `K` on module sheaves. -/
abbrev res (X : TopCat.{u}) (K L : Type u) [Field K] [Field L] [Algebra K L] :
    TopCat.Sheaf (ModuleCat.{u} L) X ⥤ TopCat.Sheaf (ModuleCat.{u} K) X :=
  RestrictScalarsSheaf.functor (algebraMap K L)

theorem res_map_injective {F G : TopCat.Sheaf (ModuleCat.{u} L) X} (φ : F ⟶ G) [Mono φ]
    (U : (Opens X)ᵒᵖ) : Function.Injective (((res X K L).map φ).hom.app U) := by
  have h₁ : @Mono (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} L)) _ F G φ := ‹Mono φ›
  have h₂ : Mono ((sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} L)).map φ) :=
    (sheafToPresheaf _ _).map_mono φ
  have : Mono (((sheafToPresheaf (Opens.grothendieckTopology X)
      (ModuleCat.{u} L)).map φ).app U) := inferInstance
  have hinj : Function.Injective (φ.hom.app U) := (ModuleCat.mono_iff_injective _).1 this
  exact hinj

instance res_mono {F G : TopCat.Sheaf (ModuleCat.{u} L) X} (φ : F ⟶ G) [Mono φ] :
    Mono ((res X K L).map φ) := by
  have : ∀ U, Mono (((res X K L).map φ).hom.app U) := fun U =>
    (ModuleCat.mono_iff_injective _).2 (res_map_injective φ U)
  have : ∀ U, Mono (((sheafToPresheaf _ (ModuleCat.{u} K)).map ((res X K L).map φ)).app U) := this
  have : Mono ((sheafToPresheaf _ (ModuleCat.{u} K)).map ((res X K L).map φ)) :=
    NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf _ (ModuleCat.{u} K)).mono_of_mono_map this

variable {F : TopCat.Sheaf (ModuleCat.{u} L) X} (J : InjectiveResolution F)

/-- The restriction of scalars of an injective resolution. -/
abbrev resComplex : CochainComplex (TopCat.Sheaf (ModuleCat.{u} K) X) ℕ :=
  ((res X K L).mapHomologicalComplex _).obj J.cocomplex

/-- Its augmentation. -/
def resAug : (res X K L).obj F ⟶ (resComplex (K := K) J).X 0 :=
  (res X K L).map (augZero J)

theorem resAug_comp_d : resAug (K := K) J ≫ (resComplex (K := K) J).d 0 1 = 0 := by
  change (res X K L).map (augZero J) ≫ (res X K L).map (J.cocomplex.d 0 1) = 0
  rw [← Functor.map_comp, augZero_comp_d, Functor.map_zero]

/-- The augmentation of the restricted resolution. -/
def resι : (CochainComplex.single₀ _).obj ((res X K L).obj F) ⟶ resComplex (K := K) J :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨resAug J, resAug_comp_d J⟩

theorem resι_f_zero : (resι (K := K) J).f 0 = resAug J :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

instance quasiIso_resι : QuasiIso (resι (K := K) J) :=
  ⟨fun n => by
    rcases n with _ | n
    · rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · have hmono : Mono (augZero J) := show Mono (J.ι.f 0) from inferInstance
        refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨RestrictScalarsSheaf.map_exact (algebraMap K L)
            (ShortComplex.mk _ _ (augZero_comp_d J)) J.exact₀,
            res_mono (augZero J)⟩
        refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
        · change 𝟙 ((res X K L).obj F) ≫ resAug J =
            (((CochainComplex.fromSingle₀Equiv (resComplex (K := K) J)
              ((res X K L).obj F)).symm ⟨resAug J, resAug_comp_d J⟩).f 0 :
                (res X K L).obj F ⟶ _) ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id]
          exact (resι_f_zero J).symm
        · change 𝟙 _ ≫ (resComplex (K := K) J).d 0 1 = (resComplex (K := K) J).d 0 1 ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id]
      all_goals first
        | rfl
        | exact (resComplex (K := K) J).shape 0 0 (fun h : 0 + 1 = 0 => Nat.succ_ne_zero 0 h)
    · rw [quasiIsoAt_iff_exactAt]
      · exact (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2)
          (CochainComplex.prev_nat_succ n) (by simp only [CochainComplex.next]; rfl)).2
            (RestrictScalarsSheaf.map_exact (algebraMap K L)
              (ShortComplex.mk _ _ (J.cocomplex.d_comp_d n (n + 1) (n + 2))) (J.exact_succ n))
      · apply CochainComplex.exactAt_succ_single_obj⟩

section Compact

variable [CompactSpace X] [T2Space X]

instance res_isFlasque (n : ℕ) : ((res X K L).obj (J.cocomplex.X n)).IsFlasque := by
  have : (J.cocomplex.X n).IsFlasque :=
    Langlands.Cohomology.CompactSoft.isFlasque_of_injective _
  exact RestrictScalarsSheaf.isFlasque (algebraMap K L) _

theorem isZero_resComplex (i n : ℕ) :
    IsZero (((Γ X K).rightDerived (n + 1)).obj ((resComplex (K := K) J).X i)) := by
  have : ((resComplex (K := K) J).X i).IsFlasque := res_isFlasque J i
  exact isZero_ordinaryCohomology_of_isFlasque _ n

theorem isIso_resolutionComparison_res (n : ℕ) :
    IsIso (AcyclicResolution.resolutionComparison (Γ X K) (resι (K := K) J) n) :=
  (acyclicResolutionComparisonStatement _ _ (Γ X K) _ _ (resι (K := K) J) inferInstance
    (isZero_resComplex J) (injectiveResolution _)
    (AcyclicResolution.lift (resι (K := K) J) (𝟙 _) (injectiveResolution _).ι)
    (AcyclicResolution.comp_lift_id _ _)).2 n

end Compact

section RestrictScalarsHomology

variable (K L) in
theorem restrictScalars_map_exact (S : ShortComplex (ModuleCat.{u} L)) (hS : S.Exact) :
    (S.map (ModuleCat.restrictScalars.{u} (algebraMap K L))).Exact := by
  rw [ShortComplex.moduleCat_exact_iff] at hS ⊢
  exact hS

instance restrictScalars_preservesHomology :
    (ModuleCat.restrictScalars.{u} (algebraMap K L)).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (restrictScalars_map_exact K L)

end RestrictScalarsHomology

section Smul

/-- Multiplication by a scalar as an endomorphism of a sheaf of `L`-modules. -/
def smulEnd (G : TopCat.Sheaf (ModuleCat.{u} L) X) (z : L) : G ⟶ G :=
  ObjectProperty.homMk
    { app U := ModuleCat.ofHom (z • LinearMap.id)
      naturality U V i := by
        ext x
        exact (map_smul (G.obj.map i).hom z x).symm }

theorem smulEnd_naturality {G G' : TopCat.Sheaf (ModuleCat.{u} L) X} (φ : G ⟶ G') (z : L) :
    φ ≫ smulEnd G' z = smulEnd G z ≫ φ := by
  apply ObjectProperty.hom_ext
  ext U x
  exact (map_smul (φ.hom.app U).hom z x).symm

/-- Multiplication by a scalar on an injective resolution. -/
def smulChain (z : L) : J.cocomplex ⟶ J.cocomplex where
  f n := smulEnd (J.cocomplex.X n) z
  comm' i j _ := (smulEnd_naturality (J.cocomplex.d i j) z).symm

theorem resι_smulChain (z : L) :
    resι (K := K) J ≫ ((res X K L).mapHomologicalComplex _).map (smulChain J z) =
      (CochainComplex.single₀ _).map ((res X K L).map (smulEnd F z)) ≫ resι (K := K) J := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
    resι_f_zero]
  change (res X K L).map (augZero J) ≫ (res X K L).map (smulEnd (J.cocomplex.X 0) z) =
    (res X K L).map (smulEnd F z) ≫ (res X K L).map (augZero J)
  rw [← Functor.map_comp, ← Functor.map_comp, smulEnd_naturality]

end Smul

section Rho

variable [CompactSpace X] [T2Space X] (n : ℕ)

/-- Global sections of the `L`-resolution. -/
abbrev Lcomplex : CochainComplex (ModuleCat.{u} L) ℕ :=
  ((Γ X L).mapHomologicalComplex _).obj J.cocomplex

/-- The cohomology over `K` of the restriction of scalars of `F`, compared with the cohomology
of the global sections of an `L`-injective resolution of `F`. -/
def rho : ((Γ X K).rightDerived n).obj ((res X K L).obj F) ⟶
    (ModuleCat.restrictScalars.{u} (algebraMap K L)).obj ((Lcomplex J).homology n) :=
  haveI := isIso_resolutionComparison_res (K := K) J n
  inv (AcyclicResolution.resolutionComparison (Γ X K) (resι (K := K) J) n) ≫
    (((Lcomplex J).sc n).mapHomologyIso (ModuleCat.restrictScalars.{u} (algebraMap K L))).hom

instance isIso_rho : IsIso (rho (K := K) J n) := by
  have := isIso_resolutionComparison_res (K := K) J n
  exact IsIso.comp_isIso' inferInstance (Iso.isIso_hom _)

/-- `rho` as a function to the `L`-module. -/
def rhoFun (x : ((Γ X K).rightDerived n).obj ((res X K L).obj F)) : (Lcomplex J).homology n :=
  (rho (K := K) J n).hom x

omit [CompactSpace X] [T2Space X] in
theorem lcomplex_smulChain (z : L) :
    ((Γ X L).mapHomologicalComplex _).map (smulChain J z) = z • 𝟙 (Lcomplex J) := by
  ext i x
  rfl

theorem rho_smul (z : L) (x : ((Γ X K).rightDerived n).obj ((res X K L).obj F)) :
    rhoFun J n ((((Γ X K).rightDerived n).map ((res X K L).map (smulEnd F z))).hom x) =
      z • rhoFun J n x := by
  have := isIso_resolutionComparison_res (K := K) J n
  let rc := AcyclicResolution.resolutionComparison (Γ X K) (resι (K := K) J) n
  let Hg := ((Γ X K).mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n).map
    (((res X K L).mapHomologicalComplex _).map (smulChain J z))
  have h1 : Hg ≫ rc = rc ≫ ((Γ X K).rightDerived n).map ((res X K L).map (smulEnd F z)) :=
    AcyclicResolution.resolutionComparison_naturality (Γ X K) (resι (K := K) J)
      (resι (K := K) J) ((res X K L).map (smulEnd F z))
      (((res X K L).mapHomologicalComplex _).map (smulChain J z)) (resι_smulChain J z) n
  have h1' : ((Γ X K).rightDerived n).map ((res X K L).map (smulEnd F z)) ≫ inv rc =
      inv rc ≫ Hg := by
    rw [IsIso.comp_inv_eq, Category.assoc, h1, IsIso.inv_hom_id_assoc]
  let S := (Lcomplex J).sc n
  let φS : S ⟶ S := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} L)
    (ComplexShape.up ℕ) n).map (((Γ X L).mapHomologicalComplex _).map (smulChain J z))
  have hφS : φS = z • 𝟙 S := by
    ext <;> rfl
  have h3 : ShortComplex.homologyMap φS = z • 𝟙 _ := by
    rw [hφS, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
  have h2 := ShortComplex.mapHomologyIso_hom_naturality φS
    (ModuleCat.restrictScalars.{u} (algebraMap K L))
  have e₁ := congrArg (fun ψ => ψ.hom x) h1'
  have e₂ := congrArg (fun ψ => ψ.hom ((inv rc).hom x)) h2
  change (S.mapHomologyIso (ModuleCat.restrictScalars.{u} (algebraMap K L))).hom.hom
      ((inv rc).hom ((((Γ X K).rightDerived n).map ((res X K L).map (smulEnd F z))).hom x)) =
    z • (S.mapHomologyIso (ModuleCat.restrictScalars.{u} (algebraMap K L))).hom.hom
      ((inv rc).hom x)
  rw [show (inv rc).hom ((((Γ X K).rightDerived n).map ((res X K L).map (smulEnd F z))).hom x) =
    Hg.hom ((inv rc).hom x) from e₁]
  refine e₂.trans ?_
  change ((ModuleCat.restrictScalars.{u} (algebraMap K L)).map
    (ShortComplex.homologyMap φS)).hom _ = _
  rw [h3]
  rfl

end Rho

section BaseChange

variable [CompactSpace X] [T2Space X]

open LocallyFiniteSum in
/-- **Extension of scalars on a compact Hausdorff space.** Let `φ : F_K ⟶ F_L` be a map from a
sheaf of `K`-modules to a sheaf of `L`-modules (seen over `K`) and `b` a basis of `L` over `K`
such that the sheaf of locally finite `B`-families of sections of `F_K` is identified with
`F_L` by sending the family supported at `i` with value `w` to `b i • φ w`. Then ordinary
cohomology commutes with extension of scalars: `L ⊗[K] Hⁿ(X, F_K) ≅ Hⁿ(X, F_L)` over `L`. -/
theorem nonempty_baseChange_linearEquiv (FK : TopCat.Sheaf (ModuleCat.{u} K) X)
    (FL : TopCat.Sheaf (ModuleCat.{u} L) X) (φ : FK ⟶ (res X K L).obj FL) {B : Type u}
    (b : Module.Basis B K L) (e : sheaf B FK ≅ (res X K L).obj FL)
    (he : ∀ i : B, (singleNat i).app FK ≫ e.hom = φ ≫ (res X K L).map (smulEnd FL (b i)))
    (n : ℕ) :
    Nonempty (L ⊗[K] ((ordinaryCohomology X K n).obj FK) ≃ₗ[L]
      ((ordinaryCohomology X L n).obj FL)) := by
  classical
  let J := injectiveResolution FL
  let HK := ((Γ X K).rightDerived n).obj FK
  let HL := (Lcomplex J).homology n
  let : Module K HL := Module.compHom HL (algebraMap K L)
  have : IsScalarTower K L HL :=
    ⟨fun k l x => by
      change (k • l) • x = (algebraMap K L k) • (l • x)
      rw [Algebra.smul_def, mul_smul]⟩
  let Hφ := ((Γ X K).rightDerived n).map φ
  let θ : HK →ₗ[K] HL :=
    { toFun := fun x => rhoFun J n (Hφ.hom x)
      map_add' := fun x y => by
        change (rho J n).hom (Hφ.hom (x + y)) = (rho J n).hom (Hφ.hom x) + (rho J n).hom (Hφ.hom y)
        rw [map_add, map_add]
      map_smul' := fun k x => by
        change (rho J n).hom (Hφ.hom (k • x)) = k • (rho J n).hom (Hφ.hom x)
        rw [map_smul, map_smul] }
  let Φ := θ.liftBaseChange L
  let β : (B →₀ HK) ≃ₗ[K] L ⊗[K] HK :=
    (TensorProduct.finsuppScalarLeft K HK B).symm ≪≫ₗ b.repr.symm.rTensor HK
  have hβ (i : B) (c : HK) : β (Finsupp.single i c) = b i ⊗ₜ[K] c := by
    simp [β, TensorProduct.finsuppScalarLeft_symm_apply_single]
  let HKs := ((Γ X K).rightDerived n).obj (sheaf B FK)
  let Ψ : (B →₀ HK) →ₗ[K] HKs := Finsupp.lsum ℕ (fun i : B =>
    (((Γ X K).rightDerived n).map ((singleNat i).app FK)).hom)
  have hΨ : Function.Bijective Ψ := lsum_cohomology_bijective B FK n
  let ρe : HKs →ₗ[K] HL :=
    ((((Γ X K).rightDerived n).map e.hom ≫ rho (K := K) J n).hom : HKs →ₗ[K] HL)
  have hρe : Function.Bijective ρe :=
    ConcreteCategory.bijective_of_isIso (((Γ X K).rightDerived n).map e.hom ≫ rho (K := K) J n)
  have hcomp : (Φ.restrictScalars K) ∘ₗ β.toLinearMap = ρe ∘ₗ Ψ := by
    apply Finsupp.lhom_ext
    intro i c
    change Φ (β (Finsupp.single i c)) = ρe (Ψ (Finsupp.single i c))
    rw [hβ, LinearMap.liftBaseChange_tmul]
    have hΨi : Ψ (Finsupp.single i c) =
        (((Γ X K).rightDerived n).map ((singleNat i).app FK)).hom c :=
      Finsupp.lsum_single _ _ _ _
    rw [hΨi]
    change b i • rhoFun J n (Hφ.hom c) = rhoFun J n ((((Γ X K).rightDerived n).map e.hom).hom
      ((((Γ X K).rightDerived n).map ((singleNat i).app FK)).hom c))
    rw [← rho_smul J n (b i) (Hφ.hom c)]
    congr 1
    have h := congrArg (fun ψ => (((Γ X K).rightDerived n).map ψ).hom c) (he i)
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h.symm.trans (congrArg (fun ψ => ψ.hom c)
      (((Γ X K).rightDerived n).map_comp ((singleNat i).app FK) e.hom))
  have hΦ : Function.Bijective Φ := by
    have h : Function.Bijective ((Φ.restrictScalars K) ∘ₗ β.toLinearMap) := by
      rw [hcomp]
      exact hρe.comp hΨ
    exact (Function.Bijective.of_comp_iff Φ β.bijective).mp h
  exact ⟨LinearEquiv.ofBijective Φ hΦ ≪≫ₗ
    ((J.isoRightDerivedObj (Γ X L) n).symm).toLinearEquiv⟩

end BaseChange

end Langlands.Cohomology.CompactScalarExtension
