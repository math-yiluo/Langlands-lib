import Langlands.Shimura.Unitary.HarrisBallInducedContinuity
import Langlands.Shimura.Unitary.HarrisBallLeviAction

/-! # The induced action on the weighted polynomial closure -/

noncomputable section

open Matrix MeasureTheory

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ}

local notation "V" => (Fin r → ℂ)
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "J" => signatureMatrix (r + 1) r
local notation "B" => harrisNegativeBallSet r
local notation "D" => HarrisClosedBall r

/-- Variables for the entries of a Levi matrix and its inverse. -/
abbrev BallLeviVariable (r : ℕ) :=
  (Fin (r + 1) × Fin (r + 1)) ⊕ (Fin (r + 1) × Fin (r + 1))

/-- The entries of a Levi matrix and its inverse as polynomial arguments. -/
def ballLeviEntries (a : A) : BallLeviVariable r → ℂ :=
  Sum.elim (fun ij => a ij.1 ij.2) (fun ij => a⁻¹ ij.1 ij.2)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

local notation "L²" => Lp F 2 (ballMeasure r)

/-- A Levi action is regular if it is a finite sum of scalar polynomials
in the entries of the matrix and its inverse, times fixed operators. -/
def BallLeviAction.IsRegular (τ : BallLeviAction r F) : Prop :=
  ∃ (n : ℕ) (p : Fin n → MvPolynomial (BallLeviVariable r) ℂ) (T : Fin n → F →L[ℂ] F),
    ∀ a ∈ ballComplexLeviSet r,
      τ.toFun a = ∑ i, MvPolynomial.eval (ballLeviEntries a) (p i) • T i

private def scalarVector (v : F) (f : C(D, ℂ)) : C(D, F) :=
  (⟨fun c : ℂ => c • v, continuous_id.smul continuous_const⟩ : C(ℂ, F)).comp f

private theorem scalarVector_apply (v : F) (f : C(D, ℂ)) (z : D) :
    scalarVector v f z = f z • v :=
  rfl

private theorem weighted_scalarVector_mem (W : BallSectionWeight r F) (v : F)
    {f : C(D, ℂ)} (hf : f ∈ ballPolynomialAlgebra r) :
    ballWeightedToLp W (scalarVector v f) ∈ ballPolynomialSpace W := by
  have hc : Continuous (scalarVector (r := r) v) :=
    ContinuousMap.continuous_postcomp ⟨fun c : ℂ => c • v, continuous_id.smul continuous_const⟩
  have hclosed : IsClosed (ballPolynomialSpace W : Set L²) :=
    Submodule.isClosed_topologicalClosure _
  apply closure_minimal _ (hclosed.preimage ((ballWeightedToLp W).continuous.comp hc)) hf
  rintro _ ⟨p, rfl⟩
  change ballWeightedToLp W (ballPolynomialVector p v) ∈ ballPolynomialSpace W
  exact Submodule.le_topologicalClosure _ ⟨ballPolynomialVector p v,
    Submodule.subset_span ⟨(p, v), rfl⟩, rfl⟩

private def substitutedLeviEntries {a : A} (ha : star a * J * a = J) :
    BallLeviVariable r → C(D, ℂ) :=
  Sum.elim
    (fun ij => (ballClosedLeviFactorEntry ha ij.1 ij.2).comp (ballClosedCoordinates (inv_preserves ha)))
    (fun ij => ballClosedLeviFactorEntry (inv_preserves ha) ij.1 ij.2)

private theorem substitutedLeviEntries_mem {a : A} (ha : star a * J * a = J)
    (i : BallLeviVariable r) : substitutedLeviEntries ha i ∈ ballPolynomialAlgebra r := by
  cases i with
  | inl ij =>
    exact ballPolynomialAlgebra_comp
      (ballClosedCoordinates_entry_mem (inv_preserves ha)) (ballClosedLeviFactorEntry_mem ha _ _)
  | inr ij => exact ballClosedLeviFactorEntry_mem (inv_preserves ha) _ _

private theorem substitutedLeviEntries_apply {a : A} (ha : star a * J * a = J)
    (z : D) (hz : z.val ∈ B) (i : BallLeviVariable r) :
    substitutedLeviEntries ha i z =
      ballLeviEntries (ballLeviFactor a (harrisBallCoordinates (a⁻¹, z.val))) i := by
  cases i with
  | inl ij => exact ballClosedLeviFactorEntry_apply ha _ _ (ballClosedCoordinates (inv_preserves ha) z)
  | inr ij =>
    let y := ballClosedCoordinates (inv_preserves ha) z
    have haz : harrisBallCoordinates (a, y.val) = z.val := by
      change harrisBallCoordinates (a, harrisBallCoordinates (a⁻¹, z.val)) = z.val
      simpa only [Matrix.nonsing_inv_nonsing_inv a (det_ne_zero_of_preserves ha).isUnit] using
        harrisBallCoordinates_inv_harrisBallCoordinates (inv_preserves ha) hz
    change ballClosedLeviFactorEntry (inv_preserves ha) ij.1 ij.2 z =
      (ballLeviFactor a y.val)⁻¹ ij.1 ij.2
    rw [ballClosedLeviFactorEntry_apply, inv_ballLeviFactor_eq_of_mem_closedBall ha y.2, haz]

variable (τ : BallLeviAction r F) (W : BallSectionWeight r F)

local notation "P" => ballPolynomialSpace W

private theorem ballInducedOperator_weighted_polynomial_mem (hτ : τ.IsRegular)
    (hW : ∀ z : Fin r → ℂ, W.toFun z = τ.toFun (ballLeviTrivialization (r := r) z))
    {a : A} (ha : star a * J * a = J)
    (p : MvPolynomial (Fin r) ℂ) (v : F) :
    ballInducedOperator τ.stabilizerAction ha (ballWeightedToLp W (ballPolynomialVector p v)) ∈ P := by
  obtain ⟨n, q, T, hregular⟩ := hτ
  let g := ballClosedCoordinates (inv_preserves ha)
  let s := substitutedLeviEntries ha
  let p' : C(D, ℂ) := (MvPolynomial.aeval ballCoordinate p).comp g
  let f : C(D, F) := ∑ i, scalarVector (T i v) (p' * MvPolynomial.aeval s (q i))
  have hp' : p' ∈ ballPolynomialAlgebra r :=
    ballPolynomialAlgebra_comp (ballClosedCoordinates_entry_mem (inv_preserves ha))
      (mem_ballPolynomialAlgebra_aeval p)
  have hf : ballWeightedToLp W f ∈ P := by
    dsimp only [f]
    rw [map_sum]
    exact Submodule.sum_mem _ (fun i _ => weighted_scalarVector_mem W (T i v)
      (mul_mem hp' (aeval_mem_ballPolynomialAlgebra s (substitutedLeviEntries_mem ha) (q i))))
  have hformula (z : D) (hz : z.val ∈ B) :
      f z = τ.toFun (ballLeviFactor a (g z).val) (ballPolynomialVector p v (g z)) := by
    have hq (i : Fin n) : MvPolynomial.aeval s (q i) z =
        MvPolynomial.eval (ballLeviEntries (ballLeviFactor a (g z).val)) (q i) := by
      change ContinuousMap.evalAlgHom ℂ ℂ z (MvPolynomial.aeval s (q i)) = _
      rw [MvPolynomial.comp_aeval_apply, ← MvPolynomial.aeval_eq_eval]
      exact congrArg (fun k => MvPolynomial.aeval k (q i))
        (funext (substitutedLeviEntries_apply ha z hz))
    rw [hregular _ (ballLeviFactor_mem_complexLeviSet ha (g z).2)]
    simp only [f, ContinuousMap.sum_apply, scalarVector_apply, ContinuousMap.mul_apply,
      _root_.sum_apply, _root_.smul_apply, hq, ballPolynomialVector, ContinuousMap.coe_mk,
      map_smul, Finset.smul_sum, smul_smul, p', ContinuousMap.comp_apply]
  have heq : ballInducedOperator τ.stabilizerAction ha
      (ballWeightedToLp W (ballPolynomialVector p v)) = ballWeightedToLp W f := by
    let hm := measurePreserving_harrisBallCoordinates (inv_preserves ha)
    apply Lp.ext
    filter_upwards [coeFn_ballInducedOperator τ.stabilizerAction ha
      (ballWeightedToLp W (ballPolynomialVector p v)),
      hm.quasiMeasurePreserving.ae_eq_comp (coeFn_ballWeightedToLp W (ballPolynomialVector p v)),
      coeFn_ballWeightedToLp W f, ae_mem_harrisNegativeBallSet] with z hact hsrc hdst hz
    simp only [Function.comp_apply] at hsrc
    let z' : D := ⟨z, harrisNegativeBallSet_subset_closedBall hz⟩
    have hy : harrisBallCoordinates (a⁻¹, z) ∈ harrisClosedBallSet r := (g z').2
    rw [hact, hsrc, hdst, ballWeightedFunction_apply_of_mem W _ hy,
      ballWeightedFunction_apply_of_mem W _ z'.2, hformula z' hz,
      hW (harrisBallCoordinates (a⁻¹, z)), hW z]
    exact congrArg (fun M : F →L[ℂ] F => M (ballPolynomialVector p v (g z')))
      (τ.trivialization_equivariance ha hz)
  exact heq.symm ▸ hf

/-- The induced action preserves the closed weighted polynomial subspace. -/
theorem ballInducedOperator_mem_ballPolynomialSpace (hτ : τ.IsRegular)
    (hW : ∀ z : Fin r → ℂ, W.toFun z = τ.toFun (ballLeviTrivialization (r := r) z))
    {a : A} (ha : star a * J * a = J)
    {φ : L²} (hφ : φ ∈ P) : ballInducedOperator τ.stabilizerAction ha φ ∈ P := by
  let U := (ballInducedOperator τ.stabilizerAction ha).toContinuousLinearMap
  let L := ballWeightedToLp W
  have hspan : ballPolynomials r F ≤ (P).comap (U.comp L).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨p, v⟩, rfl⟩
    exact ballInducedOperator_weighted_polynomial_mem τ W hτ hW ha p v
  have hmap : (ballPolynomials r F).map L.toLinearMap ≤ (P).comap U.toLinearMap := by
    rintro _ ⟨f, hf, rfl⟩
    exact hspan hf
  have hclosed : IsClosed (P : Set L²) := Submodule.isClosed_topologicalClosure _
  exact Submodule.topologicalClosure_minimal _ hmap (hclosed.preimage U.continuous) hφ

variable {H : Type*} [Group H]

/-- The induced representation restricted to the weighted polynomial closure. -/
def ballPolynomialAction (hτ : τ.IsRegular)
    (hW : ∀ z : Fin r → ℂ, W.toFun z = τ.toFun (ballLeviTrivialization (r := r) z)) (m : H →* A)
    (hm : ∀ g, star (m g) * J * m g = J) : H →* (P →L[ℂ] P) where
  toFun g := (ballInduced m hm τ.stabilizerAction g).restrict
    (fun _ hφ => ballInducedOperator_mem_ballPolynomialSpace τ W hτ hW (hm g) hφ)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro φ
    apply Subtype.ext
    exact DFunLike.congr_fun ((ballInduced m hm τ.stabilizerAction).map_one) (φ : L²)
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro φ
    apply Subtype.ext
    exact DFunLike.congr_fun ((ballInduced m hm τ.stabilizerAction).map_mul g h) (φ : L²)

theorem norm_ballPolynomialAction_apply (hτ : τ.IsRegular)
    (hW : ∀ z : Fin r → ℂ, W.toFun z = τ.toFun (ballLeviTrivialization (r := r) z)) (m : H →* A)
    (hm : ∀ g, star (m g) * J * m g = J) (g : H) (φ : P) :
    ‖ballPolynomialAction τ W hτ hW m hm g φ‖ = ‖φ‖ :=
  norm_ballInduced_apply m hm τ.stabilizerAction g φ.val

variable [TopologicalSpace H] [ContinuousInv H] [FirstCountableTopology H]

theorem continuous_ballPolynomialAction (hτ : τ.IsRegular)
    (hW : ∀ z : Fin r → ℂ, W.toFun z = τ.toFun (ballLeviTrivialization (r := r) z)) (m : H →* A)
    (hm : ∀ g, star (m g) * J * m g = J) (hc : Continuous m) :
    Continuous (fun p : H × P => ballPolynomialAction τ W hτ hW m hm p.1 p.2) := by
  let f : H × P → H × L² := fun p => (p.1, p.2.val)
  have hfst : Continuous (fun p : H × P => p.1) := continuous_fst
  have hsnd : Continuous (fun p : H × P => p.2) := continuous_snd
  have hf : Continuous f := hfst.prodMk (continuous_subtype_val.comp hsnd)
  have hact : Continuous (fun p : H × L² => ballInduced m hm τ.stabilizerAction p.1 p.2) :=
    continuous_ballInduced m hm hc τ.stabilizerAction
  apply continuous_induced_rng.2
  change Continuous (fun p : H × P => ballInduced m hm τ.stabilizerAction p.1 p.2.val)
  exact hact.comp' (f := f) hf

end Langlands.Shimura
