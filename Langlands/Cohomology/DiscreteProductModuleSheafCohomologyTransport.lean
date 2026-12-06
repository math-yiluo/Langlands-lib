import Langlands.Cohomology.DiscreteProductModuleSheafTransport
import Langlands.Cohomology.TopologicalCohomologyClosedEmbedding
import Langlands.Cohomology.RightDerivedAdditive

/-! # Cohomology transport on replicated module sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

namespace Langlands.Cohomology.DiscreteProductModuleSheaf

open TopologicalDerivedSections DisjointOpenSections

variable {X Y X' Y' : TopCat.{u}} {I : Type u}
  [TopologicalSpace I] [DiscreteTopology I] [Finite I]
  (e : X ≃ₜ I × Y) (R : Type u) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "dir(" f ")" => TopCat.Sheaf.pushforward Mod f
set_option hygiene false in
local notation "H(" Z "," n ")" => ordinaryCohomology Z R n

private abbrev copies (F : Y.Sheaf Mod) : Discrete I ⥤ X.Sheaf Mod :=
  Discrete.functor fun j => (dir(copyInclusion e j)).obj F

omit [Finite I] in
private theorem copyInclusion_range (j : I) : Set.range (copyInclusion e j) = copyOpen e j := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (copyHomeomorph e j y).property
  · intro hx
    refine ⟨(copyHomeomorph e j).symm ⟨x, hx⟩, ?_⟩
    exact congrArg Subtype.val ((copyHomeomorph e j).apply_symm_apply ⟨x, hx⟩)

omit [Finite I] in
private theorem isIso_copyCohomologyMap (F : Y.Sheaf Mod) (n : ℕ) (j : I) :
    IsIso (cohomologyPushforwardMap R (copyInclusion e j) n
      (𝟙 ((dir(copyInclusion e j)).obj F))) := by
  apply isIso_cohomologyPushforwardMap_closedImage
  · exact (IsEmbedding.subtypeVal.comp (copyHomeomorph e j).isEmbedding).isInducing
  · rw [copyInclusion_range]
    change IsClosed ((fun x => (e x).1) ⁻¹' ({j} : Set I))
    exact (isClosed_discrete {j}).preimage (continuous_fst.comp e.continuous)

set_option hygiene false in
local notation "productH(" F "," n ")" =>
  Discrete.functor (fun _ : I => (H(Y,n)).obj F)

private def copyCohomologyDiagramIso (F : Y.Sheaf Mod) (n : ℕ) :
    copies e R F ⋙ H(X,n) ≅ productH(F,n) :=
  Discrete.natIso fun j => by
    change (H(X,n)).obj ((dir(copyInclusion e j.as)).obj F) ≅ (H(Y,n)).obj F
    have := isIso_copyCohomologyMap e R F n j.as
    exact asIso (cohomologyPushforwardMap R (copyInclusion e j.as) n
      (𝟙 ((dir(copyInclusion e j.as)).obj F)))

private instance ordinaryCohomologyAdditive (Z : TopCat.{u}) (n : ℕ) : (H(Z,n)).Additive := by
  unfold ordinaryCohomology
  infer_instance

/-- Ordinary cohomology of a replicated sheaf is the product of the cohomology
of its copies, with the canonical pullback maps as projections. -/
def replicatedCohomologyProjectionIso (F : Y.Sheaf Mod) (n : ℕ) :
    (H(X,n)).obj (replicatedSheaf e R F) ≅ ModuleCat.of R (I → (H(Y,n)).obj F) :=
  preservesLimitIso (H(X,n)) (copies e R F) ≪≫
    lim.mapIso (copyCohomologyDiagramIso e R F n) ≪≫ discreteModuleLimitIso R (productH(F,n))

private theorem cohomologyPushforwardMap_precomp {Z T : TopCat.{u}} (g : Z ⟶ T) (n : ℕ)
    {A : T.Sheaf Mod} {B : Z.Sheaf Mod} (r : A ⟶ (dir(g)).obj B) :
    (H(T,n)).map r ≫ cohomologyPushforwardMap R g n (𝟙 ((dir(g)).obj B)) =
      cohomologyPushforwardMap R g n r := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction Mod g
  let b := (adj.homEquiv _ _).symm (𝟙 ((dir(g)).obj B))
  have hr : (adj.homEquiv _ _).symm r = (TopCat.Sheaf.pullback Mod g).map r ≫ b := by
    simpa only [Category.comp_id] using adj.homEquiv_naturality_left_symm r (𝟙 ((dir(g)).obj B))
  change (H(T,n)).map r ≫ cohomologyPullbackMap R g n b =
    cohomologyPullbackMap R g n ((adj.homEquiv _ _).symm r)
  rw [hr]
  simp only [cohomologyPullbackMap, Functor.map_comp]
  exact (cohomologyPullback R g n).naturality_assoc r _

/-- The product isomorphism evaluated at a label is pullback with the
projection of the sheaf as coefficient morphism. -/
theorem replicatedCohomologyProjectionIso_apply (F : Y.Sheaf Mod) (n : ℕ)
    (x : (H(X,n)).obj (replicatedSheaf e R F)) (j : I) :
    (replicatedCohomologyProjectionIso e R F n).hom x j =
      cohomologyPushforwardMap R (copyInclusion e j) n (replicatedSheafProjection e R F j) x := by
  let C := copies e R F
  let θ := (copyCohomologyDiagramIso e R F n).hom
  let η := (preservesLimitIso (H(X,n)) C).hom
  have hπ : η ≫ lim.map θ ≫ limit.π (productH(F,n)) ⟨j⟩ =
      (H(X,n)).map (replicatedSheafProjection e R F j) ≫
        cohomologyPushforwardMap R (copyInclusion e j) n (𝟙 ((dir(copyInclusion e j)).obj F)) := by
    rw [lim_map, limMap_π, ← Category.assoc]
    erw [preservesLimitIso_hom_π]
    rfl
  change (discreteModuleLimitIso R (productH(F,n))).hom ((lim.map θ) (η x)) j = _
  rw [discreteModuleLimitIso_hom_apply]
  exact ConcreteCategory.congr_hom (hπ.trans (cohomologyPushforwardMap_precomp R
    (copyInclusion e j) n (replicatedSheafProjection e R F j))) x

variable (e' : X' ≃ₜ I × Y') {f : X ⟶ X'} {g : Y ⟶ Y'}
  (h : ∀ j, g ≫ copyInclusion e' j = copyInclusion e j ≫ f)
  {F : Y.Sheaf Mod} {F' : Y'.Sheaf Mod} (a : F' ⟶ (dir(g)).obj F)

/-- The canonical cohomology isomorphism to a product of the factor cohomology
modules intertwines replicated transport with pointwise transport. -/
theorem replicatedCohomologyProjectionIso_pushforward (n : ℕ)
    (x : (H(X',n)).obj (replicatedSheaf e' R F')) (j : I) :
    (replicatedCohomologyProjectionIso e R F n).hom
      (cohomologyPushforwardMap R f n (replicatedSheafPushforwardMap e e' R h a) x) j =
      cohomologyPushforwardMap R g n a ((replicatedCohomologyProjectionIso e' R F' n).hom x j) := by
  rw [replicatedCohomologyProjectionIso_apply, replicatedCohomologyProjectionIso_apply]
  exact ConcreteCategory.congr_hom (cohomologyReplicatedSheafPushforwardMap_projection e e' R h a n j) x

end Langlands.Cohomology.DiscreteProductModuleSheaf
