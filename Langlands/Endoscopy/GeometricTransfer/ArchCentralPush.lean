import Langlands.Endoscopy.GeometricTransfer.ArchCentralSupport
import Langlands.Endoscopy.GeometricTransfer.ArchCentralQuotients

/-! # Central translations on distributions over prescribed semisimple sets -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.Central
open Langlands.Analysis Langlands.GroupScheme
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
open CentralTranslation (regular move move_inv)

universe u
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  (D : SourceData α) (M : Neutral D) (S : StableData E)
  (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  (d : SourceConverges D V) (k : StableConverges S W)
  {z : centralPoints G} {w : centralPoints J}
  (hz : Aligned D.toMeasures z) (hs : S.Coherent) (hw : Aligned S.toMeasures w)
  (T : ∀ δ : Regular φ, StableRepresentatives φ δ)

omit [IsAffineHom G.X.hom] in
theorem Aligned.inv {B : Measures α} (ha : Aligned B z) : Aligned B z⁻¹ := by
  intro p
  have he : regular α z (regular α z⁻¹ p) = p := Subtype.ext (mul_inv_cancel_left z.val p.val)
  have h := ha (regular α z⁻¹ p)
  rw [he] at h
  obtain ⟨e, hval, hm⟩ := h
  refine ⟨e.symm, ?_, MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv hm⟩
  intro y
  simpa only [e.apply_symm_apply, inv_one, one_mul, mul_one] using (hval (e.symm y)).symm

/-- Continuous raw pullback and its descent on the invariant quotient. -/
def invariantPullback : (invariant D M V d).TestPullback (fun x : rationalPoints G => z.val * x)
    (invariantMap D M V d hz) where
  continuous := (continuous_const (y := z.val)).mul
    (continuous_id : Continuous (id : rationalPoints G → rationalPoints G))
  raw := ⟨pull V z, continuous_pull V z⟩
  value _ := rfl
  descends := invariantMap_proj D M V d hz

/-- Continuous raw pullback and its descent on the stable quotient. -/
def stablePullback : (stableSpace S W k T).TestPullback (fun x : rationalPoints J => w.val * x)
    (stableMap S W k hs hw T) where
  continuous := (continuous_const (y := w.val)).mul
    (continuous_id : Continuous (id : rationalPoints J → rationalPoints J))
  raw := ⟨pullAux S W w, continuous_pullAux S W w⟩
  value _ := rfl
  descends := stableMap_proj S W k hs hw T

/-- Translate a geometric distribution by the source central element. -/
def sourcePush (O : Set (rationalPoints G)) :
    sourceOver D M V d O →ₗ[ℂ] sourceOver D M V d (move z.val O) where
  toFun e := ⟨e.val.comp (invariantPullback D M V d hz).map,
    source_mem V z D M d _ e.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Translate a stable distribution, with support moved by the projection. -/
def stablePush (U : Set (rationalPoints H)) :
    stableOver S W k T U →ₗ[ℂ] stableOver S W k T (move (E.project w.val) U) where
  toFun e := ⟨e.val.comp (stablePullback S W k hs hw T).map,
    stable_mem S W w k T _ e.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem forget_push {U : Set (rationalPoints H)} (R : OrbitRepresentatives θ U)
    (R' : OrbitRepresentatives θ (move (E.project w.val) U)) (e : stableOver S W k T U) :
    forgetStable S W k T R' (stablePush S W k hs hw T U e) =
      auxiliaryPush S W k hw U (forgetStable S W k T R e) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg e.val (stabilize_pull S W k hs hw T (U := individualMap S W k hw)
    (fun _ => rfl) x).symm

theorem stablePush_surjective (U : Set (rationalPoints H)) :
    Function.Surjective (stablePush S W k hs hw T U) := by
  intro e
  have h := stable_mem S W w⁻¹ k T (stablePullback S W k hs hw.inv T) e.property
  have hU : move (E.project (w⁻¹).val) (move (E.project w.val) U) = U := by
    rw [Subgroup.coe_inv, map_inv, move_inv]
  rw [hU] at h
  refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change e.val (stableMap S W k hs hw.inv T (stableMap S W k hs hw T x)) = e.val x
  apply congrArg e.val
  obtain ⟨f, rfl⟩ := (stableSpace S W k T).proj_surjective x
  change (aux S W).tests at f
  rw [stableMap_proj, stableMap_proj]
  apply congrArg (stableSpace S W k T).proj
  apply Subtype.ext
  funext y
  exact congrArg f.val (mul_inv_cancel_left w.val y)

end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.Central
