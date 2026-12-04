import Langlands.Geometry.Building.Admissible.DescentGaloisConjugate
import Langlands.Geometry.Metric.KPBoundedActionFixedPointProof
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A coefficient-fixed admissible map over the maximal unramified extension

Central translates `x ↦ θ(x) + κ` of admissible maps of enlarged buildings are admissible
(`isAdmissibleEnlargedMap_centralShift`). For coefficient conjugation data on two building data
over `K`, `exists_admissible_conj_fixed` produces an admissible map fixed by every coefficient
conjugation. It applies the bounded-action fixed point theorem (KP Corollary 1.1.19) to the
admissible maps with central coordinate `0` at a fixed source point, with the evaluation metric
(KP Proposition 14.7.1).
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

open IntegerValuationBuildingData

/-! ### Central translates of admissible maps -/

section CentralShift

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {B : IntegerValuationBuildingData v G} {B' : IntegerValuationBuildingData v H}

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
theorem IntegerValuationBuildingData.EnlargedCentral.smul_add (h : rationalPoints H)
    (c κ : EnlargedCentral v H) : h • (c + κ) = h • c + κ := by
  change (c + κ) - _ = (c - _) + κ
  abel

/-- The translate `x ↦ θ(x) + κ` of a map of enlarged buildings by a central vector `κ`. -/
def centralShift (κ : EnlargedCentral v H) (θ : B.EnlargedBuilding → B'.EnlargedBuilding) :
    B.EnlargedBuilding → B'.EnlargedBuilding :=
  fun x => ((θ x).1, (θ x).2 + κ)

/-- Central translates of admissible maps are admissible. -/
theorem isAdmissibleEnlargedMap_centralShift {f : G ⟶ H}
    {θ : B.EnlargedBuilding → B'.EnlargedBuilding} (hθ : IsAdmissibleEnlargedMap B B' f θ)
    (κ : EnlargedCentral v H) :
    IsAdmissibleEnlargedMap B B' f (centralShift κ θ) where
  map_smul g x := by
    unfold centralShift
    rw [hθ.map_smul]
    exact Prod.ext rfl (EnlargedCentral.smul_add _ _ _).symm
  apartment g := by
    obtain ⟨h, φ, hsq, a, ha, hav⟩ := hθ.apartment g
    refine ⟨h, φ, hsq, fun x => ((a x).1, (a x).2 + κ), ?_, ?_⟩
    · intro x
      unfold centralShift
      rw [ha x]
      exact Prod.ext rfl (EnlargedCentral.smul_add _ _ _).symm
    · intro w x
      beta_reduce
      rw [hav w x]
      exact Prod.ext rfl (add_assoc _ _ _)

end CentralShift

/-! ### The fixed point -/

section FixedPoint

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {v : Valuation K (WithZero (Multiplicative ℤ))}
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom (baseChanged k K G).X.hom] [IsAffineHom (baseChanged k K H).X.hom]
  {B : IntegerValuationBuildingData v (baseChanged k K G)}
  {B' : IntegerValuationBuildingData v (baseChanged k K H)}
  (Γ : CoefficientConjugation B) (Γ' : CoefficientConjugation B')

/-- **A coefficient-fixed admissible map** (the fixed point step of KP Corollary 14.7.3).
Suppose the coefficient conjugates of `f_K`-admissible maps are admissible, the metric of
`B̃'` is the Euclidean product of a function `d` on the reduced building and of a Euclidean
coordinate system on the central factor, the reduced coefficient action preserves `d` and
has a fixed point, the source coefficient action has a fixed point `x₀`, the admissible
maps carry a complete nonpositively curved metric given by evaluation at each source point,
and some map `θ₀` is admissible. Then some admissible map is fixed by every coefficient
conjugation.

The fixed point is found on the closed subspace of admissible maps `θ` with central
coordinate `0` at `x₀`, which contains the central translate of `θ₀` by `-(θ₀ x₀).2`. There
the metric is `|d|` of the reduced coordinates at `x₀`, so coefficient conjugation acts
isometrically with bounded orbits, and the subspace is complete and nonpositively curved;
KP Corollary 1.1.19 applies to it. -/
theorem exists_admissible_conj_fixed
    (fK : baseChanged k K G ⟶ baseChanged k K H)
    (hconj : ∀ θ : B.EnlargedBuilding → B'.EnlargedBuilding, IsAdmissibleEnlargedMap B B' fK θ →
      ∀ σ : K ≃ₐ[k] K, IsAdmissibleEnlargedMap B B' fK (CoefficientConjugation.conj Γ Γ' σ θ))
    [MetricSpace B'.EnlargedBuilding]
    (d : B'.ReducedBuilding → B'.ReducedBuilding → ℝ) {n : ℕ}
    (coord : EnlargedCentral v (baseChanged k K H) → EuclideanSpace ℝ (Fin n))
    (hcoord : Function.Injective coord)
    (hdist : ∀ x y : B'.EnlargedBuilding,
      dist x y = Real.sqrt (d x.1 y.1 ^ 2 + dist (coord x.2) (coord y.2) ^ 2))
    (hd : ∀ (σ : K ≃ₐ[k] K) (y z : B'.ReducedBuilding),
      d (Γ'.reduced σ y) (Γ'.reduced σ z) = d y z)
    (y₀ : B'.ReducedBuilding) (hy₀ : ∀ σ : K ≃ₐ[k] K, Γ'.reduced σ y₀ = y₀)
    (x₀ : B.EnlargedBuilding) (hx₀ : ∀ σ : K ≃ₐ[k] K, Γ.enlarged σ x₀ = x₀)
    {E : Type*} [mE : MetricSpace E] [hE : CompleteSpace E]
    (e : E ≃ {θ : B.EnlargedBuilding → B'.EnlargedBuilding // IsAdmissibleEnlargedMap B B' fK θ})
    (hnpc : Metric.KP.IsNonpositivelyCurved E)
    (heval : ∀ (θ ψ : E) (x : B.EnlargedBuilding), dist θ ψ = dist ((e θ).val x) ((e ψ).val x))
    {θ₀ : B.EnlargedBuilding → B'.EnlargedBuilding} (hθ₀ : IsAdmissibleEnlargedMap B B' fK θ₀) :
    ∃ θ : B.EnlargedBuilding → B'.EnlargedBuilding, IsAdmissibleEnlargedMap B B' fK θ ∧
      ∀ σ : K ≃ₐ[k] K, CoefficientConjugation.conj Γ Γ' σ θ = θ := by
  classical
  -- distances between points with the same central coordinate
  have habs : ∀ (y z : B'.ReducedBuilding) (c : EnlargedCentral v (baseChanged k K H)),
      dist ((y, c) : B'.EnlargedBuilding) (z, c) = |d y z| := by
    intro y z c
    rw [hdist, dist_self (coord c)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq_eq_abs _
  -- the coefficient action is isometric on points with central coordinate `0`
  have hiso : ∀ (σ : K ≃ₐ[k] K) (y z : B'.ReducedBuilding),
      dist (Γ'.enlarged σ (y, 0)) (Γ'.enlarged σ (z, 0)) =
        dist ((y, 0) : B'.EnlargedBuilding) (z, 0) := by
    intro σ y z
    rw [Γ'.enlarged_mk_zero, Γ'.enlarged_mk_zero, habs, habs, hd]
  -- the subspace of maps with central coordinate `0` at `x₀`
  let ev : E → EuclideanSpace ℝ (Fin n) := fun θ => coord ((e θ).val x₀).2
  have hcont : Continuous ev := by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun θ ψ => ?_)
    rw [NNReal.coe_one, one_mul, heval θ ψ x₀, hdist]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (d ((e θ).val x₀).1 ((e ψ).val x₀).1)]
  let S : Set E := ev ⁻¹' {coord 0}
  have hS : IsClosed S := isClosed_singleton.preimage hcont
  have hSmem : ∀ θ : E, θ ∈ S ↔ ((e θ).val x₀).2 = 0 := fun θ =>
    ⟨fun h => hcoord h, fun h => by
      change coord ((e θ).val x₀).2 = coord 0
      rw [h]⟩
  have hcS : CompleteSpace S := hS.completeSpace_coe
  have hmem : ∀ θ : S, (e θ.1).val x₀ = (((e θ.1).val x₀).1, 0) :=
    fun θ => Prod.ext rfl ((hSmem θ.1).1 θ.2)
  -- the action of coefficient conjugation on `S`
  have hconjx : ∀ (σ : K ≃ₐ[k] K) (θ : B.EnlargedBuilding → B'.EnlargedBuilding),
      CoefficientConjugation.conj Γ Γ' σ θ x₀ = Γ'.enlarged σ (θ x₀) := by
    intro σ θ
    change Γ'.enlarged σ (θ (Γ.enlarged σ⁻¹ x₀)) = _
    rw [hx₀]
  let act : (K ≃ₐ[k] K) → S → S := fun σ θ =>
    ⟨e.symm ⟨CoefficientConjugation.conj Γ Γ' σ (e θ.1).val, hconj _ (e θ.1).2 σ⟩, by
      rw [hSmem, Equiv.apply_symm_apply]
      change (CoefficientConjugation.conj Γ Γ' σ (e θ.1).val x₀).2 = 0
      rw [hconjx, Γ'.enlarged_snd, (hSmem θ.1).1 θ.2, centralGaloisMap_zero]⟩
  have hact : ∀ (σ : K ≃ₐ[k] K) (θ : S),
      (e (act σ θ).1).val = CoefficientConjugation.conj Γ Γ' σ (e θ.1).val := by
    intro σ θ
    change (e (e.symm _)).val = _
    rw [Equiv.apply_symm_apply]
  have hextS : ∀ θ ψ : S, (e θ.1).val = (e ψ.1).val → θ = ψ :=
    fun θ ψ h => Subtype.ext (e.injective (Subtype.ext h))
  let _ : MulAction (K ≃ₐ[k] K) S :=
    { smul := act
      one_smul := fun θ => hextS _ _ (by
        change (e (act 1 θ).1).val = _
        rw [hact]
        exact CoefficientConjugation.conj_one Γ Γ' _)
      mul_smul := fun σ τ θ => hextS _ _ (by
        change (e (act (σ * τ) θ).1).val = (e (act σ (act τ θ)).1).val
        rw [hact, hact, hact]
        exact CoefficientConjugation.conj_mul Γ Γ' σ τ _) }
  have hsmul : ∀ (σ : K ≃ₐ[k] K) (θ : S), (e (σ • θ).1).val x₀ = Γ'.enlarged σ ((e θ.1).val x₀) :=
    fun σ θ => by
      rw [show σ • θ = act σ θ from rfl, hact, hconjx]
  have hdistS : ∀ θ ψ : S, dist θ ψ = dist ((e θ.1).val x₀) ((e ψ.1).val x₀) := by
    intro θ ψ
    rw [Subtype.dist_eq, heval _ _ x₀]
  have : IsIsometricSMul (K ≃ₐ[k] K) S := by
    refine ⟨fun σ => Isometry.of_dist_eq fun θ ψ => ?_⟩
    rw [hdistS, hdistS, hsmul, hsmul, hmem θ, hmem ψ, hiso]
  -- nonemptiness
  let θ₁ : S := ⟨e.symm ⟨centralShift (-(θ₀ x₀).2) θ₀, isAdmissibleEnlargedMap_centralShift hθ₀ _⟩,
    by
      rw [hSmem, Equiv.apply_symm_apply]
      change (θ₀ x₀).2 + -(θ₀ x₀).2 = 0
      exact add_neg_cancel _⟩
  have : Nonempty S := ⟨θ₁⟩
  -- nonpositive curvature: midpoints of points of `S` lie in `S`
  have hnpcS : Metric.KP.IsNonpositivelyCurved S := by
    intro θ ψ
    obtain ⟨μ, hμ⟩ := hnpc θ.1 ψ.1
    have hl := hμ.dist_left
    have hr := hμ.dist_right
    rw [heval _ _ x₀, heval _ _ x₀] at hl
    rw [heval _ _ x₀, heval _ _ x₀] at hr
    set P := (e θ.1).val x₀ with hP
    set Q := (e ψ.1).val x₀ with hQ
    set M := (e μ).val x₀ with hM
    have hP2 : P.2 = 0 := (hSmem θ.1).1 θ.2
    have hQ2 : Q.2 = 0 := (hSmem ψ.1).1 ψ.2
    have hPQ : dist P Q = |d P.1 Q.1| := by
      rw [show P = (P.1, 0) from Prod.ext rfl hP2, show Q = (Q.1, 0) from Prod.ext rfl hQ2, habs]
    have htri : |d P.1 Q.1| ≤ |d P.1 M.1| + |d Q.1 M.1| := by
      rw [← habs P.1 Q.1 0, ← habs P.1 M.1 0, ← habs Q.1 M.1 0, dist_comm ((Q.1, 0) :
        B'.EnlargedBuilding)]
      exact dist_triangle _ _ _
    set t := dist (coord 0) (coord M.2) with ht
    have hPM : dist P M ^ 2 = |d P.1 M.1| ^ 2 + t ^ 2 := by
      rw [hdist, hP2, Real.sq_sqrt (by positivity), sq_abs]
    have hQM : dist Q M ^ 2 = |d Q.1 M.1| ^ 2 + t ^ 2 := by
      rw [hdist, hQ2, Real.sq_sqrt (by positivity), sq_abs]
    rw [hl, hPQ] at hPM
    rw [hr, hPQ] at hQM
    have ha := abs_nonneg (d P.1 M.1)
    have hb := abs_nonneg (d Q.1 M.1)
    have hD := abs_nonneg (d P.1 Q.1)
    have ht0 : t ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (|d P.1 M.1| - |d Q.1 M.1|), mul_le_mul htri htri hD (by positivity)]
    have ht' : t = 0 := by nlinarith [dist_nonneg (x := coord 0) (y := coord M.2)]
    have hM2 : M.2 = 0 := (hcoord (dist_eq_zero.1 ht')).symm
    refine ⟨⟨μ, (hSmem μ).2 hM2⟩, fun z => ?_⟩
    have hz := hμ z.1
    simpa only [Subtype.dist_eq] using hz
  -- bounded orbits
  have hbounded : Metric.KP.HasBoundedAction S (Set.univ : Set (K ≃ₐ[k] K)) := by
    refine ⟨θ₁, (Metric.isBounded_closedBall (x := θ₁)
      (r := 2 * dist ((e θ₁.1).val x₀) ((y₀, 0) : B'.EnlargedBuilding))).subset ?_⟩
    rintro _ ⟨σ, -, rfl⟩
    rw [Metric.mem_closedBall, hdistS, hsmul, hmem θ₁]
    have hy : Γ'.enlarged σ (y₀, 0) = (y₀, 0) := by rw [Γ'.enlarged_mk_zero, hy₀]
    calc dist (Γ'.enlarged σ (((e θ₁.1).val x₀).1, 0)) (((e θ₁.1).val x₀).1, 0)
        ≤ dist (Γ'.enlarged σ (((e θ₁.1).val x₀).1, 0)) (Γ'.enlarged σ (y₀, 0)) +
          dist (Γ'.enlarged σ (y₀, 0)) (((e θ₁.1).val x₀).1, 0) := dist_triangle _ _ _
      _ = 2 * dist (((e θ₁.1).val x₀).1, (0 : EnlargedCentral v (baseChanged k K H)))
            ((y₀, 0) : B'.EnlargedBuilding) := by
          rw [hiso, hy, dist_comm ((y₀, 0) : B'.EnlargedBuilding)]
          ring
  obtain ⟨θ, hθ⟩ := Metric.KP.boundedActionFixedPoint S hnpcS (K ≃ₐ[k] K) hbounded
  refine ⟨(e θ.1).val, (e θ.1).2, fun σ => ?_⟩
  rw [← hact]
  exact congrArg (fun z : S => (e z.1).val) (hθ σ)

end FixedPoint

end Langlands.Geometry.Building
