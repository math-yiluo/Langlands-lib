import Langlands.AlgebraicGeometry.NormalizationKernel
import Langlands.AlgebraicGeometry.CurveNormalizationProof
import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization.Reduced
import Langlands.AlgebraicGeometry.NormalizationQuotient.Neighborhood
import Langlands.AlgebraicGeometry.NormalizationQuotient.Sections
import Langlands.AlgebraicGeometry.Modules.ProperCoherentCohomologyFiniteProof
import StacksFrontier.AlgebraicGeometry.CoherentFinite.Basic

/-! # An affine chart for the additive defect of a normalization -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.AlgebraicGeometry.NormalizationKernel

open Modules.DerivedSections Modules.QuasicoherentLocal

variable {k : Type u} [Field k] {Y Z : Scheme.{u}} (y : Y ⟶ Spec (.of k)) (ξ : Z ⟶ Y)

/-- Properness gives finiteness for the actual module of sections used in `serreDelta`. -/
theorem finite_defect [IsProper y] [IsFinite ξ] :
    Module.Finite k (NormalizationDefectSections y ξ) := by
  let M := normalizationQuotient ξ
  have hf := Modules.properCoherentCohomologyFinite k Y y inferInstance M inferInstance
    (fun U => Stacks.AlgebraicGeometry.CoherentFinite.finite_sections M U.2)
  have := hf.1 0
  change Module.Finite k ((relativeGlobalSections y).obj M)
  exact Module.Finite.equiv ((relativeCohomologyZeroIso y).app M).toLinearEquiv

/-- Projectivity gives an affine neighborhood of the whole exceptional set, including
when the curve is empty. -/
theorem exists_chart (hy : StacksIsProjective y) (hd : SchemeFiberGeometry.HasPureDimension Y 1)
    (hξ : IsCurveNormalization ξ) :
    ∃ U V : Y.Opens, Dense (U : Set Y) ∧ IsIso (ξ ∣_ U) ∧ IsAffineOpen V ∧ (U : Set Y)ᶜ ⊆ V := by
  have := hy.isProper
  have : AlgebraicGeometry.IsNoetherian Y := isNoetherian_of_locallyOfFiniteType y
  obtain ⟨_, _, U, hU, _, hi⟩ := hξ
  have hf : (U : Set Y)ᶜ.Finite := by
    cases isEmpty_or_nonempty Y with
    | inl h => exact Set.toFinite _
    | inr h => exact SimultaneousNormalization.finite_compl (by simpa using hd.dim_eq) U hU
  let S := Spec (.of k)
  let W := y ⁻¹ᵁ (⊤ : S.Opens)
  obtain ⟨n, j, hj, -⟩ :=
    Stacks.LocallyProjectiveHProjective.isProjectiveMorphism_morphismRestrict_of_isProjective
      hy (isAffineOpen_top S)
  have : IsAffine (⊤ : S.Opens).toScheme := isAffineOpen_top S
  let g : W.toScheme ⟶ ProjectiveSpace (ULift.{u} ℤ) n :=
    j ≫ pullback.snd (terminal.from (⊤ : S.Opens).toScheme)
      (terminal.from (projectiveSpaceAtUniverse n))
  have : IsAffineHom g := by dsimp only [g]; infer_instance
  obtain ⟨L, _, hL⟩ := projectiveSpaceTwistOneAmple (ULift.{u} ℤ) n
  obtain ⟨A, hA, hFA, -⟩ := Picard.exists_isAffineOpen_of_finite_of_ample _ L hL
    (g '' (W.ι ⁻¹' (U : Set Y)ᶜ)) ⊤ ((hf.preimage W.ι.isOpenEmbedding.injective.injOn).image g)
    (Set.subset_univ _)
  refine ⟨U, W.ι ''ᵁ (g ⁻¹ᵁ A), hU, hi, (hA.preimage g).image_of_isOpenImmersion W.ι, ?_⟩
  intro z hz
  exact ⟨⟨z, trivial⟩, hFA ⟨⟨z, trivial⟩, hz, rfl⟩, rfl⟩

/-- The base change is cartesian over the curve. -/
theorem change_square {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) :
    IsPullback (pullback.fst (ξ ≫ y) t) (normalizationBaseChange y ξ t) ξ (pullback.fst y t) := by
  apply IsPullback.of_bot _ (fst_comp_eq_normalizationBaseChange_comp_fst y ξ t)
    (IsPullback.of_hasPullback y t)
  rw [show normalizationBaseChange y ξ t ≫ pullback.snd y t = pullback.snd (ξ ≫ y) t by
    simp [normalizationBaseChange]]
  exact .of_hasPullback _ _

/-- The original isomorphism locus remains an isomorphism locus on every test. -/
theorem iso_over_change {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) (U : Y.Opens) [IsIso (ξ ∣_ U)] :
    IsIso (normalizationBaseChange y ξ t ∣_ pullback.fst y t ⁻¹ᵁ U) := by
  have h := (isPullback_morphismRestrict (normalizationBaseChange y ξ t)
    (pullback.fst y t ⁻¹ᵁ U)).paste_vert (change_square y ξ t).flip
  rw [← morphismRestrict_ι] at h
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms _)
    (h.of_bot' (isPullback_morphismRestrict ξ U)).flip (show IsIso (ξ ∣_ U) from inferInstance)

/-- Schematic dominance persists since change of parameters over a field is flat. -/
theorem app_injective [IsReduced Y] (hy : StacksIsProjective y) (hξ : IsCurveNormalization ξ)
    {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) (V : (pullback y t).Opens) :
    Function.Injective ((normalizationBaseChange y ξ t).app V) := by
  have := hy.isProper
  have : AlgebraicGeometry.IsNoetherian Y := isNoetherian_of_locallyOfFiniteType y
  have := hξ.1
  have := hξ.isBirational.isDominant
  have : IsSchemeTheoreticallyDominant ξ := .of_isDominant _
  have : IsFinite (normalizationBaseChange y ξ t) :=
    MorphismProperty.of_isPullback (change_square y ξ t) hξ.1
  have := IsSchemeTheoreticallyDominant.of_isPullback (change_square y ξ t)
  exact Scheme.Hom.app_injective _ _

/-- Restriction to an open containing the support of the quotient is invertible. -/
theorem restriction_iso [IsFinite ξ] {U V : Y.Opens} [IsIso (ξ ∣_ U)] (h : (U : Set Y)ᶜ ⊆ V) :
    IsIso ((normalizationQuotient ξ).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) := by
  let i := (NormalizationQuotient.supportIdeal ξ).subschemeι
  have he : i ⁻¹ᵁ V = i ⁻¹ᵁ ⊤ := by
    refine le_antisymm (i.preimage_mono le_top) (fun x _ => h ?_)
    exact fun hx => NormalizationQuotient.outside_support ξ U (i x) hx ⟨x, rfl⟩
  obtain ⟨N, _, _, ⟨e⟩⟩ := Scheme.Modules.exists_module_on_schemeTheoreticSupport
    (normalizationQuotient ξ)
  have ht : IsIso (((Scheme.Modules.pushforward i).obj N).presheaf.map
      (homOfLE (le_top : V ≤ ⊤)).op) := by
    rw [Scheme.Modules.pushforward_obj_presheaf_map]
    have : IsIso ((Opens.map i.base).map (homOfLE (le_top : V ≤ ⊤))) :=
      ⟨homOfLE he.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    infer_instance
  change IsIso (((Scheme.Modules.toPresheaf Y).obj ((Scheme.Modules.pushforward i).obj N)).map
    (homOfLE (le_top : V ≤ ⊤)).op) at ht
  have hn := ((Scheme.Modules.toPresheaf Y).mapIso e).hom.naturality (homOfLE (le_top : V ≤ ⊤)).op
  exact IsIso.of_isIso_fac_left hn.symm

/-- Scalar action on the sections of an arbitrary open in a scheme over `k`. -/
abbrev chartAlgebra (V : Y.Opens) : Algebra k Γ(Y, V) :=
  ((y.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra

/-- Pullback of functions on the chart, as a `k`-algebra map. -/
def chartMap (V : Y.Opens) :
    letI := chartAlgebra y V
    letI := chartAlgebra (ξ ≫ y) (ξ ⁻¹ᵁ V)
    Γ(Y, V) →ₐ[k] Γ(Z, ξ ⁻¹ᵁ V) :=
  letI := chartAlgebra y V
  letI := chartAlgebra (ξ ≫ y) (ξ ⁻¹ᵁ V)
  { toRingHom := (ξ.app V).hom
    commutes' := by
      intro r
      change ((ξ.app V).hom.comp (algebraMap k Γ(Y, V))) r = _
      simp only [RingHom.algebraMap_toAlgebra, ← RingHom.comp_assoc,
        ← CommRingCat.hom_comp, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE] }

/-- The additive defect on the chosen chart agrees with the global defect. -/
theorem exists_projection [IsFinite ξ] {U V : Y.Opens} [IsIso (ξ ∣_ U)]
    (hv : IsAffineOpen V) (h : (U : Set Y)ᶜ ⊆ V) :
    letI := chartAlgebra y V
    letI := chartAlgebra (ξ ≫ y) (ξ ⁻¹ᵁ V)
    ∃ g : Γ(Z, ξ ⁻¹ᵁ V) →ₗ[k] NormalizationDefectSections y ξ,
      Function.Exact (chartMap y ξ V).toLinearMap g ∧ Function.Surjective g := by
  let := chartAlgebra y V
  let := chartAlgebra (ξ ≫ y) (ξ ⁻¹ᵁ V)
  let := (ξ.app V).hom.toAlgebra
  have : IsScalarTower k Γ(Y, V) Γ(Z, ξ ⁻¹ᵁ V) :=
    IsScalarTower.of_algebraMap_eq (fun r => ((chartMap y ξ V).commutes r).symm)
  let M := normalizationQuotient ξ
  let := Module.compHom Γ(M, V) (algebraMap k Γ(Y, V))
  have : IsScalarTower k Γ(Y, V) Γ(M, V) := IsScalarTower.of_compHom _ _ _
  let l : NormalizationDefectSections y ξ →ₗ[k] Γ(M, V) :=
    { toFun := M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
      map_add' := map_add _
      map_smul' := fun r x => Scheme.Modules.map_smul M (homOfLE le_top)
        (Langlands.AlgebraicGeometry.structureRingHom y r) x }
  let e := LinearEquiv.ofBijective l
    ((ConcreteCategory.isIso_iff_bijective _).mp (restriction_iso ξ h))
  have := isQuasicoherent_pushforward ξ (SheafOfModules.unit Z.ringCatSheaf)
  let p : Γ(Z, ξ ⁻¹ᵁ V) →ₗ[Γ(Y, V)] Γ(M, V) :=
    ((normalizationQuotientπ ξ).val.app (.op V)).hom
  have hex : Function.Exact (chartMap y ξ V).toLinearMap p :=
    Stacks.Algebraization.affine_sections_cokernel_exact (structureToPushforward ξ) ⟨V, hv⟩
  have hp : Function.Surjective p := by
    have : Epi (normalizationQuotientπ ξ) := by unfold normalizationQuotientπ; infer_instance
    exact surjective_app_of_epi (normalizationQuotientπ ξ) V hv
  refine ⟨e.symm.toLinearMap.comp (p.restrictScalars k), ?_, e.symm.surjective.comp hp⟩
  intro a
  change e.symm (p a) = 0 ↔ _
  rw [map_eq_zero_iff _ e.symm.injective]
  exact hex a

end Langlands.AlgebraicGeometry.NormalizationKernel
