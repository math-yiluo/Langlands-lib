import Langlands.Endoscopy.TransferFactor.ArchCentralCancellation
import Langlands.Endoscopy.Transfer.ArchimedeanCentralTranslationProof

/-! # Fixed archimedean transfer witnesses under simultaneous central translation -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral
open Langlands.Analysis GroupScheme SimultaneousTransfer Transfer.Archimedean
open GeometricTransfer GeometricTransfer.ArchIntegrals Stabilization.TwistedElliptic
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u v w

/-- A fixed pair of archimedean tests with all data in their matching equality. -/
structure Chart (K : Type v) [RCLike K] where
  G : GroupScheme (Spec (CommRingCat.of K))
  H : GroupScheme (Spec (CommRingCat.of K))
  J : GroupScheme (Spec (CommRingCat.of K))
  [ga : IsAffineHom G.X.hom]
  [ha : IsAffineHom H.X.hom]
  [ja : IsAffineHom J.X.hom]
  [gx : IsAffine G.X.left]
  [hx : IsAffine H.X.left]
  [jx : IsAffine J.X.left]
  [gt : LocallyOfFiniteType G.X.hom]
  [ht : LocallyOfFiniteType H.X.hom]
  [jt : LocallyOfFiniteType J.X.hom]
  V : Type v
  W : Type v
  [vg : NormedAddCommGroup V]
  [vs : NormedSpace ℝ V]
  [wg : NormedAddCommGroup W]
  [ws : NormedSpace ℝ W]
  [gc : ChartedSpace V (rationalPoints G)]
  [gl : LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
  [jc : ChartedSpace W (rationalPoints J)]
  [jl : LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  α : G ≅ G
  β : H ≅ H
  φ : J ≅ J
  N : NormData α β
  D : SourceData α
  E : Auxiliary β φ
  S : StableData E
  b : N.Pairs E → ℂˣ
  f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)
  g : auxiliaryTests S W
  matchesAtOne : Matches N D S b f g

attribute [local instance] Chart.ga Chart.ha Chart.ja Chart.gx Chart.hx Chart.jx
  Chart.gt Chart.ht Chart.jt Chart.vg Chart.vs Chart.wg Chart.ws Chart.gc Chart.gl Chart.jc Chart.jl

/-- Corresponding central shifts parametrized by a common group.
The multiplier records the change of the factor on all matching pairs. -/
structure Local (Z : Type u) [Group Z] (K : Type v) [RCLike K] where
  C : Chart K
  z : Z →* centralPoints C.G
  w : Z →* centralPoints C.J
  a : Z →* ℂˣ
  sourceAligned : ∀ x, Central.Aligned C.D.toMeasures (z x)
  targetAligned : ∀ x, Central.Aligned C.S.toMeasures (w x)
  compatible : ∀ x, Central.Compatible C.N C.b (z x) (w x) (a x)

namespace Local

variable {Z : Type u} [Group Z] {K : Type v} [RCLike K] (L : Local Z K)

/-- The strong row includes both choices of representatives. -/
structure Row where
  δ : L.C.N.rows L.C.E
  R : L.C.N.Representatives L.C.E δ.val
  T : StableRepresentatives L.C.φ δ.val

/-- Transfer sum of a translate of the original source test. -/
def source (r : L.Row) (x : Z) : ℂ :=
  transferSum L.C.N L.C.D L.C.b r.δ.val r.R (Central.pull L.C.V (L.z x) L.C.f)

/-- Stable orbital integral of a translate of the original auxiliary test. -/
def target (r : L.Row) (x : Z) : ℂ :=
  stableOrbitalIntegral L.C.S r.δ.val r.T (translatedAux L.C.S L.C.W (L.w x) L.C.g)

theorem target_eq (r : L.Row) (x : Z) : L.target r x = (L.a x : ℂ) * L.source r x :=
  ((centralTranslation.{v,u} L.C.G L.C.H L.C.J L.C.V L.C.W L.C.α L.C.β L.C.φ L.C.N L.C.D L.C.E L.C.S L.C.b L.C.f).1
    L.C.g L.C.matchesAtOne _ _ _ (L.sourceAligned x) (L.targetAligned x) (L.compatible x)).1
      r.δ r.R r.T

/-- Move the row together with its representatives. -/
def move (x : Z) (r : L.Row) : L.Row where
  δ := (L.compatible x).row r.δ
  R := (L.compatible x).translateReps r.δ r.R
  T := Central.translateReps (L.w x) r.T

theorem source_move (r : L.Row) (x y : Z) :
    L.source (L.move x r) y = (L.a x : ℂ) * L.source r (y * x) := by
  have h : Central.pull L.C.V (L.z x) (Central.pull L.C.V (L.z y) L.C.f) =
      Central.pull L.C.V (L.z (y * x)) L.C.f := by
    apply Subtype.ext
    funext t
    change L.C.f.val ((L.z y).val * ((L.z x).val * t)) = L.C.f.val ((L.z (y * x)).val * t)
    rw [map_mul, Subgroup.coe_mul, mul_assoc]
  unfold source move
  rw [(L.compatible x).transferSum_pull L.C.D L.C.V (L.sourceAligned x) r.δ r.R, h]

end Local

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {I : Type w} [Fintype I] {K : I → Type v} [∀ i, RCLike (K i)]
  (P : ∀ i, Local (positiveTwistedCentre θ) (K i))

/-- The unweighted comparison of the same family on all central translates. -/
def MatchesProducts {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {I : Type w} [Fintype I]
    {K : I → Type v} [∀ i, RCLike (K i)] (P : ∀ i, Local (positiveTwistedCentre θ) (K i)) : Prop :=
  ∀ (r : ∀ i, (P i).Row) (x : positiveTwistedCentre θ),
    ∏ i, (P i).target (r i) x = ∏ i, (P i).source (r i) x

theorem translated_product (r : ∀ i, (P i).Row) (x : positiveTwistedCentre θ) :
    ∏ i, (P i).target (r i) x =
      (multiplier (fun i => (P i).a) x : ℂ) * ∏ i, (P i).source (r i) x := by
  simp only [Local.target_eq, Finset.prod_mul_distrib, multiplier_val]

theorem source_product_move (r : ∀ i, (P i).Row) (x y : positiveTwistedCentre θ) :
    ∏ i, (P i).source ((P i).move x (r i)) y =
      (multiplier (fun i => (P i).a) x : ℂ) * ∏ i, (P i).source (r i) (y * x) := by
  simp only [Local.source_move, Finset.prod_mul_distrib, multiplier_val]

/-- A single nonzero product at the identity detects the entire obstruction. -/
theorem matchesProducts_iff : MatchesProducts P ↔
    multiplier (fun i => (P i).a) = 1 ∨ ∀ r : ∀ i, (P i).Row, ∏ i, (P i).source (r i) 1 = 0 := by
  constructor
  · intro h
    by_cases he : ∀ r : ∀ i, (P i).Row, ∏ i, (P i).source (r i) 1 = 0
    · exact Or.inr he
    push Not at he
    obtain ⟨r, hr⟩ := he
    left
    apply MonoidHom.ext
    intro x
    apply Units.ext
    have hn : ∏ i, (P i).source ((P i).move x⁻¹ (r i)) x ≠ 0 := by
      rw [source_product_move, mul_inv_cancel]
      exact mul_ne_zero (Units.ne_zero _) hr
    have e := h (fun i => (P i).move x⁻¹ (r i)) x
    rw [translated_product] at e
    exact mul_right_cancel₀ hn (e.trans (one_mul _).symm)
  · intro h r x
    rw [translated_product]
    rcases h with h|h
    · rw [h, MonoidHom.one_apply, Units.val_one, one_mul]
    · have e := h (fun i => (P i).move x (r i))
      rw [source_product_move, one_mul] at e
      rw [(mul_eq_zero.mp e).resolve_left (Units.ne_zero _), mul_zero]

theorem matchesProducts_of_exponent (hG : IsConnectedReductive G) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x, (∏ i, (P i).a x) ^ n = 1) : MatchesProducts P :=
  (matchesProducts_iff P).mpr (.inl (cancel_of_bounded_exponent hG _ hn h))

/-- With one nonvanishing product the local derivatives on any spanning set
give a necessary and sufficient test for simultaneous unweighted matching. -/
theorem matchesProducts_iff_deriv (hG : IsConnectedReductive G)
    (r : ∀ i, (P i).Row) (hr : ∏ i, (P i).source (r i) 1 ≠ 0)
    {S : Set (fixedSpace θ)} (hS : Submodule.span ℝ S = ⊤) (d : fixedSpace θ → I → ℂ)
    (hd : ∀ X ∈ S, ∀ i, HasDerivAt (fun t => ((P i).a (flow hG X t) : ℂ)) (d X i) 0) :
    MatchesProducts P ↔ ∀ X ∈ S, ∑ i, d X i = 0 := by
  rw [matchesProducts_iff, or_iff_left (fun h => hr (h r)), cancel_iff hG _ hS d hd]

end Langlands.Endoscopy.TransferFactor.ArchCentral
