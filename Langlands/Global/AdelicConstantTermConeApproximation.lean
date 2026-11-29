import Langlands.Global.AdelicEisensteinConstantTermWeakApproximationReduction

/-! # Finite approximations of constant terms on Siegel cones -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  AdelicSiegelFactors PositiveRealTorus

variable {F : Type} [Field F] [NumberField F]
  {G Q : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {pQ : Q ⟶ G}
  {K : Subgroup (AdelicGroupPoints F G)} (hKQ : IsIwasawaCompact pQ K)
  {T T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} (j : T₀ ⟶ T)
  {N n : ℕ} (rho : MatrixRepresentation G (Fin N)) (C : Set (Fin n → ℝ))
  (J : Set (characterLattice T)) (δ : ℝ) (t : ℝ≥0ˣ) (Ω : Set (AdelicGroupPoints F G))

local notation "Coord" => (Fin n → ℝ)
local notation "Points" => AdelicGroupPoints F G
local notation "aG" => positiveMap F G T i T₀ j
local notation "chamber" => weakSimpleRootChamber F T₀ T j G i ν
local notation "δhalf" => fun a => Real.sqrt (siegelModulus F G T i ν T₀ j a)
local notation "height" => adelicLogHeight F G rho
local notation "Δ" => simpleRelativeRoots i ν

/-- The finite approximation in the cone estimate, for a specified family of
functions, target Iwasawa height and Siegel data. -/
def HasConstantTermConeApproximation (f : Coord → Points → ℂ) : Prop :=
  ∃ (ε : ℝ) (m : ℕ) (B : ℝ) (k : ℕ) (c : Fin k → Coord → ℂ)
    (V : Fin k → Submodule ℝ Coord) (L : ∀ q, V q →ₗ[ℝ] RealCharacterParameter F Q)
    (Φ : Fin k → Coord → Points → ℂ),
    0 < ε ∧
    (∀ q, ContDiff ℝ (⊤ : ℕ∞) (c q)) ∧
    (∀ q, Function.Surjective (L q)) ∧
    (∀ q (v : V q) x g, Φ q (x + v.val) g =
      hKQ.heightPower (imaginaryParameter F Q (L q v)) g * Φ q x g) ∧
    (∀ q g, Continuous fun x => Φ q x g) ∧
    (∀ q, ∀ x ∈ C, ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
      ∀ a ∈ chamber t, ∀ w ∈ Ω,
        ‖Φ q x (z * aG a * w)‖ ≤ B * δhalf a * height (z * aG a * w) ^ m) ∧
    (∀ x ∈ C, ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
      ∀ a ∈ chamber t, ∀ w ∈ Ω, ∀ R : ℝ,
        (∀ β ∈ Δ, |logNormHom F T₀ a.val (j ≫ β)| ≤ R) →
        (∀ α ∈ Δ, α ∉ J → δ * R ≤ logNormHom F T₀ a.val (j ≫ α)) →
        ‖f x (z * aG a * w) - ∑ q, c q x * Φ q x (z * aG a * w)‖ ≤
          B * δhalf a * Real.exp (-(ε * R)))

set_option maxHeartbeats 1100000 in
/-- A continued family with the shift equations and polynomial estimate for
its remainder satisfies the cone approximation. -/
theorem HasConstantTermConeApproximation.of_coneShift
    (hG : IsConnectedReductive G) (hsetup : IsSiegelAlgebraicSetup F G T i ν T₀ j)
    (hJ : J ⊆ Δ) (hproper : ∃ α ∈ Δ, α ∉ J) (hδ : 0 < δ) (hΩ : IsCompact Ω)
    {t' : ℝ≥0ˣ} (ht't : t' ≤ t) (ht'1 : t' ≤ 1)
    {f : Coord → Points → ℂ} {ε B : ℝ} {m k : ℕ} (c : Fin k → Coord → ℂ)
    (V : Fin k → Submodule ℝ Coord) (L : ∀ q, V q →ₗ[ℝ] RealCharacterParameter F Q)
    (Φ : Fin k → Coord → Points → ℂ)
    (hε : 0 < ε) (hc : ∀ q, ContDiff ℝ (⊤ : ℕ∞) (c q))
    (hL : ∀ q, Function.Surjective (L q))
    (hshift : ∀ q (v : V q) x g, Φ q (x + v.val) g =
      hKQ.heightPower (imaginaryParameter F Q (L q v)) g * Φ q x g)
    (hcont : ∀ q g, Continuous fun x => Φ q x g)
    (hΦ : ∀ q, ∀ x ∈ C, ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
      ∀ a ∈ chamber t', ∀ w ∈ Ω,
        ‖Φ q x (z * aG a * w)‖ ≤ B * δhalf a * height (z * aG a * w) ^ m)
    (hrem : let rem := fun x g => f x g - ∑ q, c q x * Φ q x g
      (∀ x ∈ C, ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G, ∀ g,
        ‖rem x (z * g)‖ = ‖rem x g‖) ∧
      (∀ x ∈ C, ∀ a ∈ chamber t', ∀ w ∈ Ω,
        ‖rem x (aG a * w)‖ ≤ B * δhalf a * height (aG a * w) ^ m) ∧
      (∀ x ∈ C, HasConeShiftEquations F G T i ν T₀ j J δ ε m (rem x))) :
    HasConstantTermConeApproximation (i := i) (ν := ν) hKQ j rho C J δ t Ω f := by
  obtain ⟨α, hα, hαJ⟩ := hproper
  obtain ⟨hcent, hpoly, hcone⟩ := hrem
  obtain ⟨B', hB'⟩ :=
    ConeShiftDecay.exists_coneBound hG hsetup rho hJ hα hαJ hδ hε m B ht't ht'1 hΩ
  refine ⟨ε * δ / 4, m, max B B', k, c, V, L, Φ, by positivity, hc, hL, hshift, hcont, ?_, ?_⟩
  · intro q x hx z hz a ha w hw
    have ha' : a ∈ chamber t' := fun β hβ => ht't.trans (ha β hβ)
    exact (hΦ q x hx z hz a ha' w hw).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
        (pow_nonneg (zero_le_one.trans (one_le_adelicLogHeight rho _)) _))
  · intro x hx z hz a ha w hw R hR hcone'
    exact (hB' _ (hcent x hx) (hpoly x hx) (hcone x hx) z hz a ha w hw R hR hcone').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
        (Real.exp_nonneg _))

set_option maxHeartbeats 1400000 in
/-- Finite sums with smooth scalar weights of norm at most one keep the cone
approximation and the shift of each constituent basis function. -/
theorem HasConstantTermConeApproximation.sum {X : Type*} [Fintype X]
    (hΔ : Set.Nonempty Δ) (f : X → Coord → Points → ℂ) (weight : X → Coord → ℂ)
    (hw : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (weight l))
    (hwnorm : ∀ l x, x ∈ C → ‖weight l x‖ ≤ 1)
    (h : ∀ l, HasConstantTermConeApproximation (i := i) (ν := ν) hKQ j rho C J δ t Ω (f l)) :
    HasConstantTermConeApproximation (i := i) (ν := ν) hKQ j rho C J δ t Ω
      (fun x g => ∑ l, weight l x * f l x g) := by
  classical
  choose ε m B k c V L Φ hε hc hL hshift hcont hΦ herror using h
  let rate : ℝ := (1 + ∑ l, (ε l)⁻¹)⁻¹
  have hr₀ : 0 < (1 + ∑ l, (ε l)⁻¹ : ℝ) :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun l _ => inv_nonneg.mpr (hε l).le)
  have hr (l : X) : rate ≤ ε l := by
    have hl : (ε l)⁻¹ ≤ ∑ l, (ε l)⁻¹ :=
      Finset.single_le_sum (fun a _ => inv_nonneg.mpr (hε a).le) (Finset.mem_univ l)
    simpa only [rate, inv_inv] using inv_anti₀ (inv_pos.mpr (hε l))
      (hl.trans (le_add_of_nonneg_left zero_le_one))
  let e := (Fintype.equivFin (Σ l, Fin (k l))).symm
  refine ⟨rate, ∑ l, m l, ∑ l, |B l|, _, fun q x => weight (e q).1 x * c (e q).1 (e q).2 x,
    fun q => V (e q).1 (e q).2, fun q => L (e q).1 (e q).2, fun q => Φ (e q).1 (e q).2,
    inv_pos.mpr hr₀, fun q => (hw (e q).1).mul (hc (e q).1 (e q).2),
    fun q => hL (e q).1 (e q).2, fun q => hshift (e q).1 (e q).2, fun q => hcont (e q).1 (e q).2, ?_, ?_⟩
  · intro q x hx z hz a ha w hw'
    let g := z * aG a * w
    have hσ := one_le_adelicLogHeight rho g
    have hM : m (e q).1 ≤ ∑ l, m l :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hB : |B (e q).1| ≤ ∑ l, |B l| :=
      Finset.single_le_sum (fun l _ => abs_nonneg (B l)) (Finset.mem_univ _)
    exact (hΦ (e q).1 (e q).2 x hx z hz a ha w hw').trans
      (mul_le_mul (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hB) (Real.sqrt_nonneg _))
        (pow_le_pow_right₀ hσ hM) (pow_nonneg (zero_le_one.trans hσ) _)
        (mul_nonneg ((abs_nonneg _).trans hB) (Real.sqrt_nonneg _)))
  · intro x hx z hz a ha w hw' R hR hcone
    let g := z * aG a * w
    obtain ⟨β, hβ⟩ := hΔ
    have hrnonneg := (abs_nonneg _).trans (hR β hβ)
    have hsum :
        (∑ q, (weight (e q).1 x * c (e q).1 (e q).2 x) * Φ (e q).1 (e q).2 x g) =
          ∑ l, weight l x * ∑ q, c l q x * Φ l q x g := by
      rw [Fintype.sum_equiv e _ (fun q => (weight q.1 x * c q.1 q.2 x) * Φ q.1 q.2 x g)
        (fun _ => rfl), Fintype.sum_sigma]
      simp only [mul_assoc, Finset.mul_sum]
    change ‖(∑ l, weight l x * f l x g) -
      (∑ q, (weight (e q).1 x * c (e q).1 (e q).2 x) * Φ (e q).1 (e q).2 x g)‖ ≤ _
    rw [hsum, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
    simp only [← mul_sub]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hwnorm l x hx)).trans
      ((herror l x hx z hz a ha w hw' R hR hcone).trans ?_)
    have hExp := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hr l) hrnonneg))
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)) hExp
      (Real.exp_nonneg _) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

end Langlands.Global
