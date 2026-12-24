import Langlands.Endoscopy.GeometricTransfer.ArchCentralTranslation
import Langlands.Endoscopy.GeometricTransfer.ArchSupport
import Langlands.Endoscopy.GeometricTransfer.ArchRightTranslation
import Langlands.Endoscopy.GeometricTransfer.CentralSupport

/-! # Central pushforward of archimedean distributions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.Central
open Langlands.Analysis Langlands.GroupScheme
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
open CentralTranslation (move)
open private projectedAdjoint from Langlands.Endoscopy.SimultaneousTransfer.StableSeparation
open private move_over conj_mul from Langlands.Endoscopy.GeometricTransfer.CentralSupport

universe u
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
  [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]

section Source
variable (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  (z : centralPoints G)

theorem continuous_pull :
    let A := ArchTest.source 𝓘(ℝ, V) (rationalPoints G)
    Continuous[A.topology, A.topology] (pull V z) := by
  apply (ArchTest.source 𝓘(ℝ, V) (rationalPoints G)).continuous_mulRight (pull V z)
    z.val (Homeomorph.mulRight z.val)
  · intro f x
    exact congrArg f.val (SimultaneousTransfer.commute_of_mem_center z.property x).eq
  · exact fun _ => rfl

variable [IsAffineHom G.X.hom] (D : SourceData α) (M : Neutral D) (h : SourceConverges D V)

theorem source_mem {U : Module.End ℂ (I D M V h)}
    (P : (invariant D M V h).TestPullback (fun x : rationalPoints G => z.val * x) U)
    {O : Set (rationalPoints G)} {d : I D M V h →L[ℂ] ℂ} (hd : d ∈ sourceOver D M V h O) :
    d.comp P.map ∈ sourceOver D M V h (move z.val O) := by
  refine ⟨P.geometric (fun x => z.val * x) ?_ hd.1, P.supported ?_ hd.2⟩
  · rintro i x ⟨g, hg, he⟩
    exact ⟨g, hg, by rw [rationalTwist_conj_mul α z.property, he]⟩
  · intro x hx
    exact move_over (SimultaneousTransfer.commute_of_mem_center z.property)
      (adjointAt_mul_of_mem_center α z.property) O ⟨x, hx, rfl⟩

end Source

section Target
variable (S : StableData E) (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  (w : centralPoints J)

theorem continuous_pullAux :
    Continuous[(aux S W).topology, (aux S W).topology] (pullAux S W w) := by
  apply (aux S W).continuous_mulRight (pullAux S W w) w.val (Homeomorph.mulRight (E.project w.val))
  · intro f x
    exact congrArg f.val (SimultaneousTransfer.commute_of_mem_center w.property x).eq
  · exact fun x => map_mul E.project x w.val

omit [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom] in
theorem project_commute (E : Auxiliary θ φ) (g : rationalPoints H) :
    Commute (E.project w.val) g := by
  obtain ⟨x, rfl⟩ := E.project_surjective g
  exact (SimultaneousTransfer.commute_of_mem_center w.property x).map E.project

omit [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom] in
theorem project_move_over (E : Auxiliary θ φ) (N : Set (rationalPoints H)) :
    MapsTo (fun x => w.val * x) (E.project ⁻¹' overSemisimple θ N)
      (E.project ⁻¹' overSemisimple θ (move (E.project w.val) N)) := by
  have he (s : rationalPoints H) : adjointAt θ (E.project w.val * s) = adjointAt θ s := by
    obtain ⟨x, rfl⟩ := E.project_surjective s
    rw [← map_mul]
    exact projectedAdjoint E (adjointAt_mul_of_mem_center φ w.property x)
  intro x hx
  exact move_over (project_commute w E) he N ⟨_, hx, (map_mul E.project _ _).symm⟩

variable [IsAffineHom H.X.hom] (k : StableConverges S W)
  (T : ∀ p : Regular φ, StableRepresentatives φ p)

theorem auxiliary_mem {U : Module.End ℂ (upstairs S W k).Q}
    (P : (upstairs S W k).TestPullback (fun x : rationalPoints J => w.val * x) U)
    {N : Set (rationalPoints H)} {d : (upstairs S W k).Q →L[ℂ] ℂ}
    (hd : d ∈ auxiliaryOver S W k N) :
    d.comp P.map ∈ auxiliaryOver S W k (move (E.project w.val) N) := by
  refine ⟨P.geometric (fun x => E.project w.val * x) ?_ hd.1,
    P.supported (project_move_over w E N) hd.2⟩
  rintro i x ⟨g, hg, he⟩
  refine ⟨g, hg, ?_⟩
  rw [conj_mul (project_commute w E), he]
  exact (map_mul E.project w.val x).symm

theorem stable_mem {U : Module.End ℂ (SI S W k T)}
    (P : (stableSpace S W k T).TestPullback (fun x : rationalPoints J => w.val * x) U)
    {N : Set (rationalPoints H)} {d : SI S W k T →L[ℂ] ℂ} (hd : d ∈ stableOver S W k T N) :
    d.comp P.map ∈ stableOver S W k T (move (E.project w.val) N) :=
  P.supported (project_move_over w E N) hd

variable {w} (hw : Aligned S.toMeasures w)

/-- Right pullback before summation over a stable class. -/
def individualMap (hw : Aligned S.toMeasures w) :
    Module.End ℂ (upstairs S W k).Q :=
  (upstairs S W k).tests.kernel.liftQ
    ((upstairs S W k).tests.classOf.comp (pullAux S W w)) (by
      intro f hf
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      apply (Submodule.mem_iInf _).mpr
      intro p
      change Regular φ at p
      change (aux S W).tests at f
      change individual S W k p (pullAux S W w f) = 0
      rw [← individual_pull S W k hw]
      exact (Submodule.mem_iInf _).mp hf (CentralTranslation.regular φ w p))

def individualPullback : (upstairs S W k).TestPullback (fun x : rationalPoints J => w.val * x)
    (individualMap S W k hw) where
  continuous := (continuous_const (y := w.val)).mul
    (continuous_id : Continuous (id : rationalPoints J → rationalPoints J))
  raw := ⟨pullAux S W w, continuous_pullAux S W w⟩
  value _ := rfl
  descends _ := rfl

/-- Push distributions on the auxiliary quotient, translating their
semisimple support downstairs. -/
def auxiliaryPush (hw : Aligned S.toMeasures w) (N : Set (rationalPoints H)) :
    auxiliaryOver S W k N →ₗ[ℂ] auxiliaryOver S W k (move (E.project w.val) N) where
  toFun d := ⟨d.val.comp (individualPullback S W k hw).map,
    auxiliary_mem S W w k _ d.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Target
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.Central
