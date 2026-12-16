import Langlands.Geometry.Perverse.GeometricDetection
import Langlands.Geometry.Perverse.GeometricEvaluationProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralLisseDerivedAux
import WeilConjectures.AlgebraicGeometry.CondensedConstructibleSerre

/-! # Joint detection by geometric fibres -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}

private theorem isZero_comp_iff (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {Y W : Scheme.{u}} (j : W ⟶ Y) (g : Y ⟶ X)
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (ProEtale.condensedRingObj Λ X)) :
    IsZero ((upperStar Λ (j ≫ g)).obj M) ↔
      IsZero ((upperStar Λ j).obj ((upperStar Λ g).obj M)) :=
  ((upperStarComp Λ j g).app M).isZero_iff

private theorem openRefinement (P : ∀ Y : Scheme.{u}, (Y ⟶ X) → Prop)
    (h : ∀ x : X, ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j), x ∈ Set.range j ∧
      P V j) : ∃ 𝒱 : Scheme.Cover.{u} Scheme.proetalePrecoverage X, ∀ i, P (𝒱.X i) (𝒱.f i) := by
  choose V j hj hy hP using h
  exact ⟨(Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) X V j
    (fun y ↦ ⟨y, hy y⟩) hj).weaken Scheme.zariskiPrecoverage_le_proetalePrecoverage, hP⟩

private theorem isZero_of_zeroNear (M : Modules ℓ X)
    (h : ∀ x : X, ∃ (V : Scheme.{u}) (j : V ⟶ X) (_ : IsOpenImmersion j), x ∈ Set.range j ∧
      IsZero ((upperStar (Profinite.padicAlgClRingObj ℓ) j).obj M)) : IsZero M := by
  obtain ⟨𝒱, h𝒱⟩ := openRefinement (X := X)
    (fun Y j ↦ IsZero ((upperStar (Profinite.padicAlgClRingObj ℓ) j).obj M)) h
  exact isZero_of_forall_isZero_upperStar_cover 𝒱 h𝒱

/-- Rank zero on a presentation chart gives a neighbourhood of each point on which
that pullback vanishes. -/
private theorem zeroNear (M : Modules ℓ X) (hr : ∀ x, fiberRankFun ℓ M x = 0)
    {Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : Mod.IsFinitelyPresented (coeff ℓ Y) ((upperStar (Profinite.padicAlgClRingObj ℓ) g).obj M))
    (y : Y) : ∃ (V : Scheme.{u}) (j : V ⟶ Y) (_ : IsOpenImmersion j), y ∈ Set.range j ∧
      IsZero ((upperStar (Profinite.padicAlgClRingObj ℓ) (j ≫ g)).obj M) := by
  obtain ⟨W, _, i, _, w, rfl, ⟨n, m, φ, ⟨e⟩⟩⟩ := exists_isOpenImmersion_isFinitelyPresented g hg y
  have hd (v : W) : HasFiberRank ℓ (cokernel φ) v 0 := by
    obtain ⟨d, hd⟩ := exists_hasFiberRank_cokernel φ v
    have he : d = 0 := ((hd.of_iso e.symm).eq_fiberRankFun (i ≫ g)).trans (hr _)
    exact he ▸ hd
  obtain ⟨V, j, _, ⟨v, hv⟩, ⟨e'⟩⟩ := exists_isOpenImmersion_cokernel_iso_finiteFree n φ hd w
  refine ⟨V, j ≫ i, inferInstance, ⟨v, by rw [Scheme.Hom.comp_apply, hv]⟩, ?_⟩
  rw [Category.assoc]
  apply (isZero_comp_iff _ j (i ≫ g) M).mpr
  exact (isZero_finiteFree_zero (Profinite.padicAlgClRingObj ℓ)).of_iso
    ((upperStar (Profinite.padicAlgClRingObj ℓ) j).mapIso e ≪≫ e')

/-- Vanishing on a stratum follows by first refining its pro-étale cover by opens. -/
theorem isZero_of_locallyPresented (M : Modules ℓ X)
    (hM : ProEtale.IsLocallyFinitelyPresented (coeff ℓ X) M)
    (hz : ∀ x, x ∈ stalkZeroLocus ℓ M) : IsZero M := by
  obtain ⟨𝒰, h𝒰⟩ := hM
  have hfp := isFinitelyPresented_upperStar_of_isLocallyFinitelyPresented h𝒰
  have hr (x : X) : fiberRankFun ℓ M x = 0 :=
    (mem_stalkZeroLocus_iff_fiberRankFun_eq_zero 𝒰 hfp x).mp (hz x)
  refine isZero_of_forall_isZero_upperStar_cover 𝒰 fun i ↦ ?_
  refine isZero_of_zeroNear ℓ _ fun y ↦ ?_
  obtain ⟨V, j, hj, hy, hzero⟩ := zeroNear ℓ M hr (𝒰.f i) (hfp i) y
  exact ⟨V, j, hj, hy, (isZero_comp_iff _ j (𝒰.f i) M).mp hzero⟩

variable [TopologicalSpace.NoetherianSpace X]

/-- A constructible module vanishes if and only if all its geometric fibres vanish. -/
theorem isZero_iff_fibers (M : Modules ℓ X)
    (hM : ProEtale.IsConstructibleModuleObject (coeff ℓ X) M) :
    IsZero M ↔ ∀ x, IsZero ((fiber ℓ X x).obj M) := by
  refine ⟨fun h x ↦ (fiber ℓ X x).map_isZero h, fun h ↦ ?_⟩
  have hz (x : X) := (isZero_fiber_iff ℓ X x M hM).mp (h x)
  obtain ⟨S, hS⟩ := hM
  have hq (a : Fin S.n) : QuasiCompact (S.immersion a) := by
    have := (S.immersion a).isEmbedding.isInducing.noetherianSpace
    exact quasiCompact_of_compactSpace _
  refine isZero_of_isZero_X (Profinite.padicAlgClRingObj ℓ) ((IsZero.iff_id_eq_zero _).mpr ?_)
  apply ProEtale.eq_zero_of_forall_upperStar_map_eq_zero_addCommGrp S.immersion
  · intro x
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (S.iUnion_stratum_eq_univ ▸ Set.mem_univ x)
    exact ⟨a, by rw [S.range_immersion]; exact ha⟩
  · intro a
    have hZ := isZero_of_locallyPresented ℓ _
      ((isLocallyFinitelyPresented_mapMod_iff _ (S.immersion a) M).mp (hS a))
      (fun t ↦ (mem_stalkZeroLocus_iff_of_isImmersion M (S.immersion a) t).mp (hz _))
    have hX := ((Mod.forget _).map_isZero hZ).of_iso (upperStarObjXIso _ _ M).symm
    exact hX.eq_of_src _ _

/-- Evaluation is exact and the kernel and cokernel of `f` are constructible. -/
theorem isIso_iff_fibers (M N : Modules ℓ X) (f : M ⟶ N)
    (hM : ProEtale.IsConstructibleModuleObject (coeff ℓ X) M)
    (hN : ProEtale.IsConstructibleModuleObject (coeff ℓ X) N) :
    IsIso f ↔ ∀ x, IsIso ((fiber ℓ X x).map f) := by
  refine ⟨fun _ x ↦ inferInstance, fun h ↦ ?_⟩
  obtain ⟨hk, hc⟩ := (ProEtale.isConstructibleModuleObject_serre_padicAlgCl X ℓ).1 M N f hM hN
  have hmono : Mono f := Preadditive.mono_of_isZero_kernel f <|
    (isZero_iff_fibers ℓ _ hk).mpr fun x ↦
      (isZero_kernel_of_mono ((fiber ℓ X x).map f)).of_iso (PreservesKernel.iso (fiber ℓ X x) f)
  have hepi : Epi f := Preadditive.epi_of_isZero_cokernel f <|
    (isZero_iff_fibers ℓ _ hc).mpr fun x ↦
      (isZero_cokernel_of_epi ((fiber ℓ X x).map f)).of_iso (PreservesCokernel.iso (fiber ℓ X x) f)
  exact isIso_of_mono_of_epi f

omit [TopologicalSpace.NoetherianSpace X] in
/-- The ordinary cohomology of a bounded constructible complex is constructible. -/
theorem ordinary_constructible (K : Db ℓ X) (i : ℤ) :
    ProEtale.IsConstructibleModuleObject (coeff ℓ X) ((ordinary ℓ X i).obj K) :=
  K.property.2 i

instance ordinaryAdditive (i : ℤ) : (ordinary ℓ X i).Additive := by
  unfold ordinary
  infer_instance

instance stalkAdditive (x : X) (i : ℤ) : (stalk ℓ X x i).Additive := by
  unfold stalk
  infer_instance

/-- Detection of vanishing for complexes, using every ordinary cohomology degree. -/
theorem isZero_iff_stalks (K : Db ℓ X) :
    IsZero K ↔ ∀ (x : X) (i : ℤ), IsZero ((stalk ℓ X x i).obj K) := by
  refine ⟨fun h x i ↦ (stalk ℓ X x i).map_isZero h, fun h ↦ ?_⟩
  have hz : IsZero K.obj := isZero_of_forall_isZero_homology (Profinite.padicAlgClRingObj ℓ) fun i ↦
    (isZero_iff_fibers ℓ _ (ordinary_constructible ℓ K i)).mpr fun x ↦ h x i
  rw [IsZero.iff_id_eq_zero]
  apply (ProEtale.boundedConstructible (coeff ℓ X)).ι.map_injective
  exact hz.eq_of_src _ _

/-- A map of complexes is an isomorphism precisely when it induces isomorphisms
on the fibres of every ordinary cohomology module. -/
theorem isIso_iff_stalks (K L : Db ℓ X) (f : K ⟶ L) :
    IsIso f ↔ ∀ (x : X) (i : ℤ), IsIso ((stalk ℓ X x i).map f) := by
  refine ⟨fun _ x i ↦ inferInstance, fun h ↦ ?_⟩
  let F := (ProEtale.boundedConstructible (coeff ℓ X)).ι
  have : IsIso (F.map f) := (DerivedCategory.isIso_iff (Modules ℓ X) (F.map f)).mpr fun i ↦
    (isIso_iff_fibers ℓ _ _ ((ordinary ℓ X i).map f)
      (ordinary_constructible ℓ K i) (ordinary_constructible ℓ L i)).mpr fun x ↦ h x i
  exact isIso_of_reflects_iso f F

theorem geometricDetection : GeometricDetectionStatement.{u} := by
  intro ℓ _ X _
  exact ⟨isZero_iff_fibers ℓ, isIso_iff_fibers ℓ, isZero_iff_stalks ℓ, isIso_iff_stalks ℓ⟩

end Langlands.Geometry.Perverse
