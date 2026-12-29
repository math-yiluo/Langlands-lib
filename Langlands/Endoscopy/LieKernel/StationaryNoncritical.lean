import Langlands.Endoscopy.LieKernel.StationaryCritical
import Langlands.Endoscopy.LieKernel.StationarySum

/-! # Noncritical cancellation and the stationary sum on an orbit -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.Stationary

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter _root_.Topology Set Metric
open GroupScheme.Lie CharZeroLocalField Norms ActionOrbital StationaryAlgebra
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances ENNReal

universe u

set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {N : P.Normalization} {x y : Space G}

private theorem noncritical (hP : P.IsKernel) (hx : Regular G x) {hy : Regular G y} (A : Chart P N hy) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ C : ℝ, 0 < C ∧
      ∀ (a : F), a ≠ 0 → ∀ (p : OrbitSpace x),
      C * ‖point x p‖ < ‖a‖ * ‖deriv y (point x p)‖ ^ 2 →
      ∀ f : Space G → ℂ, (∀ u v, ‖u‖ = ‖v‖ → f u = f v) →
      (∫ q in point x ⁻¹' closedBall (point x p) (d * ‖deriv y (point x p)‖),
        f (point x q) * phaseValue P y a (point x q) ∂(P.measures x hx).ν) = 0 := by
  let T := fun t => (rightTranslate (torus G x) (A.e t)).toMeasurableEquiv
  have hT : ∀ t, (P.measures x hx).ν.map (T t) = (P.measures x hx).ν :=
    fun t => ((P.measures x hx).compat.right_invariant (A.e t)).map_eq
  have hψ : ∃ c, ψ.complex c ≠ 1 := by
    by_contra! h
    exact ψ.complex_ne_one (AddChar.ext _ _ h)
  let L := phaseLinear P.pairing y
  let B : Space G ≃L[F] (Space G →L[F] F) :=
    ((P.pairing.form.toDual P.pairing.nonsingular).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  let M := max (max ‖deriv y‖ (‖B.toContinuousLinearMap‖ * ‖deriv y‖)) (max 1 (‖L‖ * A.D))
  have h₁ : ‖deriv y‖ ≤ M := le_max_of_le_left (le_max_left _ _)
  have h₂ : ‖B.toContinuousLinearMap‖ * ‖deriv y‖ ≤ M := le_max_of_le_left (le_max_right _ _)
  have h₃ : ‖L‖ * A.D ≤ M := le_max_of_le_right (le_max_right _ _)
  have hM : 0 < M := lt_max_of_lt_right (lt_max_of_lt_left zero_lt_one)
  refine cancel_ball (ν := (P.measures x hx).ν) (point_continuous x).measurable ψ.complex hψ
    (trivial_near ψ) P.pairing.form P.pairing.symmetric P.pairing.nonsingular
    (deriv y) L T hT M hM (fun v => ((deriv y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) ?_ ?_
  · intro t u v
    rw [← map_sub, ← map_sub]
    calc
      _ ≤ ‖B.toContinuousLinearMap‖ * ‖t‖ * ‖deriv y (u - v)‖ := B.toContinuousLinearMap.le_opNorm₂ _ _
      _ ≤ ‖B.toContinuousLinearMap‖ * ‖t‖ * (‖deriv y‖ * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left ((deriv y).le_opNorm _) (by positivity)
      _ = ‖B.toContinuousLinearMap‖ * ‖deriv y‖ * ‖t‖ * ‖u - v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)) (norm_nonneg _)
  · filter_upwards [A.estimates] with t ht p
    have ht' : point x (T t p) = (A.e t)⁻¹ • point x p := point_translate _ _ _
    rw [ht']
    refine ⟨(ht (point x p)).1, ?_⟩
    have he : L ⁅point x p, t⁆ = P.pairing.form t (deriv y (point x p)) := by
      change P.pairing.form ⁅point x p, t⁆ y = P.pairing.form t ⁅y, point x p⁆
      rw [form_skew hP.reductive P.pairing hy, ← lie_skew (point x p) y, map_neg, neg_neg]
    have hb := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ht (point x p)).2.1 (norm_nonneg L))
    rw [map_sub, map_sub, he] at hb
    refine hb.trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)) (norm_nonneg _)

/-- Uniform evaluation with any integrable radial cutoff which is one on a fixed ball. -/
theorem orbital_sum (hP : P.IsKernel) (N : P.Normalization) (hx : Regular G x) (hy : Regular G y)
    {S : Finset (Space G)} {q : Space G → LinearMap.BilinForm F (Space G ⧸ Cartan G y)}
    (hS : ∀ z, z ∈ S ↔ z ∈ Cartan G y ∧ ∃ g : rationalPoints G, g • x = z)
    (hq : ∀ z ∈ S, (q z).IsSymm ∧ (q z).Nondegenerate ∧ ∀ h k,
      q z ((Cartan G y).mkQ h) ((Cartan G y).mkQ k) = P.pairing.form ⁅h, z⁆ ⁅y, k⁆) :
    ∃ K : ℝ, 0 < K ∧ ∃ R : ℝ, 0 < R ∧ ∀ a : F, R < ‖a‖ →
      ∀ f : Space G → ℂ, (∀ u v, ‖u‖ = ‖v‖ → f u = f v) → (∀ v, ‖v‖ ≤ K → f v = 1) →
      Integrable (fun t => f (point x t) * phaseValue P y a (point x t)) (P.measures x hx).ν →
      (∫ t, f (point x t) * phaseValue P y a (point x t) ∂(P.measures x hx).ν) =
        ∑ z ∈ S, contribution P N y z (q z) a := by
  classical
  have : SecondCountableTopology (rationalPoints G) := rationalPoint_secondCountableTopology F G
  have : SecondCountableTopology (OrbitSpace x) := (leftQuotient_isOpenQuotientMap _).secondCountableTopology
  obtain ⟨A⟩ := exists_chart_data P N hy
  have hp : ∀ i : S, ∃ p : OrbitSpace x, point x p = i.val := by
    intro i
    obtain ⟨g, hg⟩ := ((hS i.val).mp i.property).2
    refine ⟨leftQuotientMap (torus G x) g⁻¹, ?_⟩
    change (g⁻¹)⁻¹ • x = _
    rwa [inv_inv]
  choose p hp using hp
  have hi : Function.Injective (point x ∘ p) := by
    intro i j h
    exact Subtype.ext ((hp i).symm.trans (h.trans (hp j)))
  have h := sum_patches (point_continuous x) (deriv y) p hi (phaseValue P y)
    (fun i : S => contribution P N y i.val (q i.val))
    (orbit_separation hP.reductive hx hy hS p hp) (noncritical hP hx A) (by
      intro i
      obtain ⟨hz, hg⟩ := (hS i.val).mp i.property
      obtain ⟨hs, hn, hq'⟩ := hq i.val i.property
      exact critical hP hx A hz hg (q i.val) hs hn hq' (p i) (hp i))
  obtain ⟨K, hK, R, hR, he⟩ := h
  refine ⟨K, hK, R, hR, fun a ha f hf hk hint => ?_⟩
  exact (he a ha f hf hk hint).trans (Finset.sum_attach S fun z => contribution P N y z (q z) a)

end Langlands.Endoscopy.LieKernel.Stationary
