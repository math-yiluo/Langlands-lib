import Langlands.Global.AdelicSpectralDecompositionProof
import Langlands.Global.AdelicStandardFamilyPresentation
import Langlands.Global.AdelicTopEisensteinContinuation
import Langlands.Global.AdelicEisensteinFamilyStandardSource
import Langlands.Global.GeneralLinearStandardFamilyCompact

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions

private theorem orthogonal_eq_of_dense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {B D : Submodule ℂ E} (hb : IsClosed (B : Set E)) (h : B ⟂ D)
    (hd : (B ⊔ D).topologicalClosure = ⊤) : Dᗮ = B := by
  have : CompleteSpace B := hb.completeSpace_coe
  have he : Bᗮ ⊓ Dᗮ = ⊥ := by
    rw [Submodule.topologicalClosure_eq_top_iff] at hd
    refine le_bot_iff.mp (le_trans ?_ hd.le)
    intro x hx
    rw [Submodule.mem_orthogonal]
    intro y hy
    obtain ⟨b, hb', d, hd', rfl⟩ := Submodule.mem_sup.mp hy
    rw [inner_add_left, hx.1 b hb', hx.2 d hd', add_zero]
  rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (show B ≤ Dᗮ from h), he, sup_bot_eq]

section Family
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "B" => fam.bot
local notation "T" => fam.top

omit [NumberField F] in
private theorem bot_minimal : IsMinimalParabolicSubgroup (fam.p B) := by
  have h := (fam.isCompatible B).minimal
  have heq := (fam.isCompatible B).parabolic_eq.trans (standardParabolic_empty_eq_dynamic_of_generic
    fam.i fam.ν fam.connectedReductive fam.maximalSplit fam.generic)
  have h : IsMinimalParabolicFunctor (SubgroupFunctor.range (fam.p B)) := by rw [heq]; exact h
  obtain ⟨P, p, hp, he⟩ := isMinimalParabolicFunctor_iff_exists.mp h
  refine ⟨(fam.isCompatible B).parabolic, ?_⟩
  intro Q q hq hle
  rw [← he] at hle ⊢
  exact hp.2 Q q hq hle

omit [NumberField F] in
private theorem range_standard {P M : GroupScheme (Spec (CommRingCat.of F))}
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M}
    (r : ParabolicRootPresentation p l a) (hle : SubgroupFunctor.range (fam.p B) ≤ SubgroupFunctor.range p) :
    ∃ J : Idx, SubgroupFunctor.range p = SubgroupFunctor.range (fam.p J) := by
  obtain ⟨ζ, -, hζ, -⟩ := r.isCompatible.realization
  rw [(fam.isCompatible B).parabolic_eq, hζ] at hle
  have hd := standardParabolic_empty_eq_dynamic_of_generic fam.i fam.ν fam.connectedReductive
    fam.maximalSplit fam.generic
  obtain ⟨J, hJ, he⟩ := (standardParabolicClassification F G fam.connectedReductive fam.T fam.i
    fam.maximalSplit fam.ν fam.generic).1 _ (hd.ge.trans hle)
  exact ⟨⟨J, hJ⟩, hζ.trans (he.trans (fam.isCompatible ⟨J, hJ⟩).parabolic_eq.symm)⟩

omit [NumberField F] in
private theorem no_weyl_top (hne : B ≠ T) :
    ¬ ∃ (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : fam.M T ⟶ fam.M B),
      IsWeylConjugation (fam.p B) (fam.l B) (fam.p T) (fam.l T) w c := by
  rintro ⟨w, c, hw⟩
  have := fam.isIso_topLevi
  let e := asIso (fam.l T ≫ fam.p T) ≪≫ (G.innerIso w).symm
  have he : c ≫ fam.l B ≫ fam.p B = e.hom := by
    rw [hw.comp_eq]
    simp [e]
  apply hne
  refine le_antisymm (fam.le_top _) ((fam.le_iff_range_le T B).mpr ?_)
  apply SubgroupFunctor.range_le_of_factor (fam.p T ≫ e.inv ≫ c ≫ fam.l B)
  rw [Category.assoc, Category.assoc, Category.assoc, he, Iso.inv_hom_id, Category.comp_id]

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
private local instance (J : Idx) : Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left :=
  (fam.standardPresentation J).mono_groupHom_f

variable [Fintype (relativeWeylGroup fam.i)]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ J, IsIwasawaCompact (fam.p J) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)

/-- The closed span of relative wave packets attached to a member of a standard family. -/
def standardPacketSpace (J : Idx) : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)) :=
  parabolicSpectrum (hK J) rho hs hc (fam.iU J) (fam.l J) (fam.standardPresentation J)
    (fam.isSplitTorus_splitComponent J) fam.isSplitTorus_torus

local notation "V" => standardPacketSpace fam hK rho hs hc

/-- If the minimal and full members are the only two standard parabolics,
the minimal wave packets span the entire continuous spectrum. -/
theorem discrete_orthogonal_of_two_parabolics (hk : IsMaximalCompactSubgroup F G K)
    (hr : IsClosedSubgroup rho) (hne : B ≠ T) (htwo : ∀ J : Idx, J = B ∨ J = T) :
    (discreteSpectrum F G fam.connectedReductive)ᗮ = V B := by
  have h := spectralDecomposition F G fam.connectedReductive K rho hs hc hk hr
    (fam.P B) (fam.p B) (bot_minimal fam) (hK B)
  have hle (J : Idx) : SubgroupFunctor.range (fam.p B) ≤ SubgroupFunctor.range (fam.p J) :=
    (fam.le_iff_range_le B J).mp (Set.empty_subset _)
  have hfull : V T = discreteSpectrum F G fam.connectedReductive :=
    (h.2 _ _ _ _ (fam.p T) (fam.iU T) (fam.l T) (fam.a T) (fam.standardPresentation T)
      (fam.isSplitTorus_splitComponent T) fam.isSplitTorus_torus (hle T) (fam.isUnipotentRadical T)
      (hK T)).1 fam.isIso_topParabolic
  rw [← hfull]
  refine orthogonal_eq_of_dense (Submodule.isClosed_topologicalClosure _) ?_ ?_
  · exact ((h.2 _ _ _ _ (fam.p B) (fam.iU B) (fam.l B) (fam.a B) (fam.standardPresentation B)
      (fam.isSplitTorus_splitComponent B) fam.isSplitTorus_torus (hle B) (fam.isUnipotentRadical B)
      (hK B)).2 _ _ _ _ (fam.p T) (fam.iU T) (fam.l T) (fam.a T) (fam.standardPresentation T)
      (fam.isSplitTorus_splitComponent T) fam.isSplitTorus_torus (hle T) (fam.isUnipotentRadical T)
      (hK T)).2 (no_weyl_top fam hne)
  refine top_unique (h.1.2.ge.trans (Submodule.topologicalClosure_mono (sSup_le ?_)))
  rintro _ ⟨P, M, U, A, _, _, _, _, p, _, iU, l, a, r, _, _, _, hA, hT, h0, hU, hK', rfl⟩
  obtain ⟨J, he⟩ := range_standard fam r h0
  have hw := exists_isWeylConjugation_of_range_eq fam.connectedReductive r (fam.standardPresentation J) he
  have heq := ((h.2 P M U A p iU l a r hA hT h0 hU hK').2 _ _ _ _ (fam.p J) (fam.iU J) (fam.l J)
    (fam.a J) (fam.standardPresentation J) (fam.isSplitTorus_splitComponent J) fam.isSplitTorus_torus
    (hle J) (fam.isUnipotentRadical J) (hK J)).1 hw
  exact heq.le.trans (show V J ≤ V B ⊔ V T by rcases htwo J with rfl | rfl; exact le_sup_left; exact le_sup_right)

end Family

section GLTwo
open Langlands.Global.GeneralLinearStandardFamily Langlands.Global.AdelicBlockEisensteinGeometry

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

variable (F : Type) [Field F] [NumberField F]
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "𝓕" => family F 2
local notation "std" => MatrixRepresentation.standard (Fin 2) (CommRingCat.of F)

omit [NumberField F] in
private theorem unique_simple_root :
    ∃ α, simpleRelativeRoots (𝓕).i (𝓕).ν = {α} := by
  refine ⟨GroupScheme.GeneralLinear.simpleRootCharacter F (N := 2) 0, (simpleRelativeRoots_eq F 2).trans ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    rw [show i = 0 by omega]
    exact Set.mem_singleton _
  · rintro rfl
    exact ⟨0, rfl⟩

/-- The continuous spectrum of the canonical quotient of GL₂ equals the closed span
of the upper triangular relative wave packets. -/
theorem discrete_orthogonal_eq_borel [Fintype (relativeWeylGroup (𝓕).i)]
    {d : ℕ} (hs : SmoothOfRelativeDimension d (GLG).X.hom)
    (hc : AdelicDifferentialCommutator F GLG hs) :
    (discreteSpectrum F GLG (isConnectedReductive_generalLinear F (Fin 2)))ᗮ =
      standardPacketSpace (𝓕) (isIwasawaCompact_p F 2) std hs hc (𝓕).bot := by
  have hr : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (GLG).X.left)
    infer_instance
  obtain ⟨α, ha⟩ := unique_simple_root F
  refine discrete_orthogonal_of_two_parabolics (𝓕) (isIwasawaCompact_p F 2) std hs hc
    (standardCompactPoints_isMaximalCompact F 2) hr ?_ ?_
  · intro he
    have he' : ∅ = simpleRelativeRoots (𝓕).i (𝓕).ν := congrArg Subtype.val he
    rw [ha] at he'
    exact Set.singleton_ne_empty α he'.symm
  · intro J
    rcases J.val.eq_empty_or_nonempty with h | ⟨β, hβ⟩
    · exact Or.inl (Subtype.ext h)
    right
    refine le_antisymm ((𝓕).le_top J) ?_
    change simpleRelativeRoots (𝓕).i (𝓕).ν ⊆ J.val
    have hβ' := J.property hβ
    rw [ha] at hβ'
    exact ha.le.trans (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp hβ') ▸ hβ))

end GLTwo
end Langlands.KazhdanPatterson.RankTwoMoments
