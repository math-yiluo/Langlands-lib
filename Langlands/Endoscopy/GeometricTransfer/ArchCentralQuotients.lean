import Langlands.Endoscopy.GeometricTransfer.ArchCentralMatching

/-! # Central pullbacks on the archimedean invariant and stable quotients -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.Central
open Langlands.Analysis Langlands.GroupScheme
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
open CentralTranslation (regular)
open private descendMap from Langlands.Endoscopy.GeometricTransfer.CentralTranslation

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

/-- Pullback on invariant classes by a central point. -/
def invariantMap : Module.End ℂ (I D M V d) :=
  descendMap (invariant D M V d).tests (pull V z) (regular α z) (source_pull D M V d hz)

/-- Pullback on stable classes by an upstairs central point. -/
def stableMap : Module.End ℂ (SI S W k T) :=
  descendMap (stableSpace S W k T).tests (pullAux S W w) (regular φ w) (stable_pull S W k hs hw T T)

theorem invariantMap_proj (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) :
    invariantMap D M V d hz ((invariant D M V d).proj f) =
      (invariant D M V d).proj (pull V z f) := rfl

theorem stableMap_proj (g : (aux S W).tests) :
    stableMap S W k hs hw T ((stableSpace S W k T).proj g) =
      (stableSpace S W k T).proj (pullAux S W w g) := rfl

theorem stabilize_proj (g : (aux S W).tests) :
    stabilize S W k T ((upstairs S W k).proj g) = (stableSpace S W k T).proj g := rfl

theorem stabilize_pull {U : Module.End ℂ (upstairs S W k).Q}
    (hu : ∀ g : (aux S W).tests, U ((upstairs S W k).proj g) =
      (upstairs S W k).proj (pullAux S W w g)) (x : (upstairs S W k).Q) :
    stabilize S W k T (U x) = stableMap S W k hs hw T (stabilize S W k T x) := by
  obtain ⟨g, rfl⟩ := (upstairs S W k).proj_surjective x
  change (aux S W).tests at g
  rw [hu g, stabilize_proj, stabilize_proj, stableMap_proj]

theorem invariant_eval (p : Regular α) (x : I D M V d) :
    (invariant D M V d).tests.eval p (invariantMap D M V d hz x) =
      (invariant D M V d).tests.eval (regular α z p) x := by
  obtain ⟨f, rfl⟩ := (invariant D M V d).proj_surjective x
  exact (source_pull D M V d hz p f).symm

theorem stable_eval (δ : Regular φ) (x : SI S W k T) :
    (stableSpace S W k T).tests.eval δ (stableMap S W k hs hw T x) =
      (stableSpace S W k T).tests.eval (regular φ w δ) x := by
  obtain ⟨g, rfl⟩ := (stableSpace S W k T).proj_surjective x
  exact (stable_pull S W k hs hw T T δ g).symm

/-- Translation acts injectively even without a separate measure comparison for the inverse. -/
theorem stableMap_injective : Function.Injective (stableMap S W k hs hw T) := by
  intro x y h
  apply (orbitalQuotient (stableSpace S W k T).tests).2
  intro δ
  change Regular φ at δ
  have he : regular φ w (regular φ w⁻¹ δ) = δ := by
    apply Subtype.ext
    exact mul_inv_cancel_left w.val δ.val
  have hh := congrArg ((stableSpace S W k T).tests.eval (regular φ w⁻¹ δ)) h
  rwa [stable_eval, stable_eval, he] at hh

namespace Compatible
variable {N : NormData α θ} {b : N.Pairs E → ℂˣ} {a : ℂˣ} (h : Compatible N b z w a)
  (R : ∀ δ : N.rows E, N.Representatives E δ.val)
  (hb : FactorLaw N D S b) (hd : CompatibleMeasures N D S)
  (L : I D M V d →ₗ[ℂ] SI S W k T) (hl : (matching N D M S V W d k R T b).IsTransfer L)

include h hb hl in
/-- Translation of a transfer identity on each strong row. -/
theorem transfer_eval (δ : N.rows E) (x : I D M V d) :
    (stableSpace S W k T).tests.eval δ.val (stableMap S W k hd.target hw T (L x)) =
      (a : ℂ) * (stableSpace S W k T).tests.eval δ.val (L (invariantMap D M V d hz x)) := by
  obtain ⟨f, rfl⟩ := (invariant D M V d).proj_surjective x
  rw [stable_eval]
  change ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G) at f
  exact (hl f (h.row δ)).trans ((h.row_pull D V M S W d k R T hz hb hd δ f).trans
    (congrArg ((a : ℂ) * ·) (hl (pull V z f) δ).symm))

variable (hr : (matching N D M S V W d k R T b).Determines)

include h hb hl hr in
/-- Intertwining up to the central multiplier on the actual orbital quotients. -/
theorem transfer (x : I D M V d) :
    stableMap S W k hd.target hw T (L x) = (a : ℂ) • L (invariantMap D M V d hz x) := by
  apply hr.eq_of_eval_eq
  intro δ
  rw [map_smul]
  exact h.transfer_eval D M S V W d k hz hw T R hb hd L hl δ x

include h hb hl hr hz hw hd in
/-- Exact criterion for the translated pair to match without changing either normalization. -/
theorem translate_iff (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)) (g : (aux S W).tests)
    (hg : L ((invariant D M V d).proj f) = (stableSpace S W k T).proj g) :
    L ((invariant D M V d).proj (pull V z f)) = (stableSpace S W k T).proj (pullAux S W w g) ↔
      a = 1 ∨ (stableSpace S W k T).proj g = 0 := by
  have he := h.transfer D M S V W d k hz hw T R hb hd L hl hr ((invariant D M V d).proj f)
  rw [hg, invariantMap_proj] at he
  rw [← stableMap_proj S W k hd.target hw T]
  constructor
  · intro ht
    by_cases ha : a = 1
    · exact Or.inl ha
    right
    apply stableMap_injective S W k hd.target hw T
    rw [map_zero]
    rw [ht] at he
    exact (smul_eq_zero.mp (show ((a : ℂ) - 1) •
        stableMap S W k hd.target hw T ((stableSpace S W k T).proj g) = 0 by
      rw [sub_smul, one_smul, ← he, sub_self])).resolve_left
        (sub_ne_zero.mpr (fun e => ha (Units.ext e)))
  · rintro (rfl | hg0)
    · simpa using he.symm
    · rw [hg0, map_zero] at he ⊢
      exact (smul_eq_zero.mp he.symm).resolve_left a.ne_zero

end Compatible
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.Central
