import Langlands.Global.AdelicIntertwiningRepresentativeProof
import Langlands.Global.AdelicRelativeSpectralCorootChart
import Langlands.Global.AdelicSelfWeylParameters
import Langlands.Global.AdelicStandardWeylSteps
import Langlands.Global.AdelicTemperedVanishingReduction
import Langlands.Global.GeneralLinearStandardFamilyCompact
import Langlands.GroupScheme.Rational.MinimalStandardDynamicComparison

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions

section Minimal
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "B" => fam.bot
local notation "Δ" => fam.relativeSimpleRoots B

omit [NumberField F] in
/-- The rational point realizing the simple reflection in the minimal Levi normalizer. -/
def minimalReflection (α : Δ) : normalizerPoints fam.i :=
  fam.coroots.representative ⟨α.val, fam.mem_relativeRoots_of_mem_relativeSimpleRoots B α⟩

omit [NumberField F] in
private theorem not_central (α : Δ) : (minimalReflection fam α).val ∉ centralizerPoints fam.i := by
  let β : relativeRoots fam.i := ⟨α.val, fam.mem_relativeRoots_of_mem_relativeSimpleRoots B α⟩
  intro h
  have hw := weylAction_eq_one_of_mem_centralizerPoints fam.i (n := fam.coroots.representative β) h
  have he := fam.coroots.action β β.val
  rw [hw, fam.coroots.pair_self] at he
  change β.val = β.val - (2 : ℤ) • β.val at he
  have hz := congrArg (fun x => latticePairing fam.T x (fam.coroots.coroot β)) he
  simp only [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
    fam.coroots.pair_self] at hz
  norm_num at hz

/-- The reflection gives a nonidentity parameter map for every Levi retraction. -/
theorem minimalReflection_parameter (α : Δ) {π : fam.P B ⟶ fam.M B}
    (hπ : fam.l B ≫ π = 𝟙 (fam.M B)) :
    ∃ c : fam.M B ⟶ fam.M B,
      IsWeylConjugation (fam.p B) (fam.l B) (fam.p B) (fam.l B) (minimalReflection fam α).val c ∧
      weylParameter (fam.l B) c π ≠ weylParameter (fam.l B) (𝟙 (fam.M B)) π := by
  let n := minimalReflection fam α
  obtain ⟨c, hc⟩ := fam.exists_isWeylConjugation_of_image (K := B) (K' := B) n (Set.image_empty _)
  refine ⟨c, hc, fun he => not_central fam α ?_⟩
  obtain ⟨y, hy⟩ := IsWeylConjugation.exists_levi_of_weylParameter_eq fam.connectedReductive
    (fam.isCompatible B).parabolic (fam.isCompatible B).levi hπ isWeylConjugation_one hc he.symm
  rw [one_mul] at hy
  have hm : n.val ∈ (SubgroupFunctor.range (fam.l B ≫ fam.p B)).carrier (Over.mk (𝟙 _)) := by
    rw [SubgroupFunctor.mem_range]
    exact ⟨y, hy.symm⟩
  rw [(fam.isCompatible B).levi_eq] at hm
  change n.val ∈ (standardLevi fam.i fam.ν ∅).carrier (Over.mk (𝟙 _)) at hm
  rw [standardLevi_empty_eq_torusCentralizer_of_generic fam.i fam.ν
    fam.connectedReductive fam.maximalSplit fam.generic, torusCentralizer_carrier_base] at hm
  exact hm

/-- Coroot coordinates when the minimal parabolic has a single simple root. -/
theorem minimal_lineChart (α : Δ) (hα : ∀ β : Δ, β = α) :
    ∃ e : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (fam.p B), ∀ x,
      realParameterPairing F (fam.P B) (e x).val (fam.relativeCoroot B α) = x 0 := by
  obtain ⟨E, hE⟩ := fam.relativeSpectralCorootChart B
  let e : (Fin 1 → ℝ) ≃ₗ[ℝ] (Δ → ℝ) :=
    { toFun := fun x _ => x 0
      invFun := fun c _ => c α
      left_inv := fun x => funext fun i => congrArg x (Subsingleton.elim 0 i)
      right_inv := fun c => funext fun β => congrArg c (hα β).symm
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨e.trans E, fun x => hE (e x) α⟩

omit [NumberField F] in
private theorem minimalRoots (x : characterLattice fam.T) :
    x ∈ fam.relativeSimpleRoots B ↔ x ∈ simpleRelativeRoots fam.i fam.ν := by
  have : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
  rw [StandardParabolicFamily.relativeSimpleRoots, Finset.mem_filter, ArthurTruncation.mem_simpleFinset]
  exact and_iff_left (Set.notMem_empty _)


end Minimal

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
local notation "𝓕" => family F 2
local notation "Q" => StandardParabolicFamily.bot (family F 2)
local notation "Ω" => StandardParabolicFamily.relativeSimpleRoots (family F 2) Q

omit [NumberField F] in
/-- The only simple root of the upper triangular minimal parabolic of GL₂. -/
def borelRoot : Ω := by
  refine ⟨GroupScheme.GeneralLinear.simpleRootCharacter F (N := 2) 0, ?_⟩
  exact (minimalRoots (𝓕) _).mpr ((Set.ext_iff.mp (simpleRelativeRoots_eq F 2) _).mpr ⟨0, rfl⟩)

omit [NumberField F] in
theorem borelRoot_unique (β : Ω) : β = borelRoot F := by
  have hb := (minimalRoots (𝓕) _).mp β.property
  obtain ⟨i, hi⟩ := (Set.ext_iff.mp (simpleRelativeRoots_eq F 2) _).mp hb
  rw [show i = 0 by omega] at hi
  exact Subtype.ext hi.symm

theorem borel_lineChart :
    ∃ e : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) ((𝓕).p Q), ∀ x,
      realParameterPairing F ((𝓕).P Q) (e x).val ((𝓕).relativeCoroot Q (borelRoot F)) = x 0 :=
  minimal_lineChart (𝓕) (borelRoot F) (borelRoot_unique F)

end GLTwo
end Langlands.KazhdanPatterson.RankTwoMoments
