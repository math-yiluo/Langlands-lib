import Langlands.Shimura.Unitary.KottwitzFixedPlaceChart

/-! # Assembling integral charts over the places above a rational prime -/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module Matrix
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global.AdelicFunctoriality

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
  [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}
  (σ : SecondKindInvolution E K A)

local notation "bar" => placeConj (E := E) p
local notation "L" => fun q : FinitePlacesAbove K p => adicCompletion K (Subtype.val q)
local notation "O" => fun q : FinitePlacesAbove K p => adicCompletionIntegers K (Subtype.val q)
local notation "T" => fun q : FinitePlacesAbove K p => L q ⊗[K] A
local notation "M" => fun q : FinitePlacesAbove K p => Matrix (Fin n) (Fin n) (L q)
local notation "S" => fun q : FinitePlacesAbove K p =>
  (Subring.matrix (ValuationSubring.toSubring (O q)) : Subring (M q))

/-- In a two-place orbit, the chart at one place induces a chart at its conjugate by
composing the completed anti-isomorphism with conjugate transpose and index reversal. -/
private def conjugateChart (q : FinitePlacesAbove K p)
    (φ : (adicCompletion K (bar q).1 ⊗[K] A) ≃ₐ[adicCompletion K (bar q).1]
      Matrix (Fin n) (Fin n) (adicCompletion K (bar q).1)) :
    T q ≃ₐ[L q] M q := by
  let c := completedConj (E := E) q
  let τ := tensorConj σ q
  let g : M (bar q) ≃+* M q := c.mapMatrix.trans (reindexRingEquiv (L q) Fin.revPerm)
  let t := transposeAddEquiv (Fin n) (Fin n) (L (bar q))
  refine { τ.symm.trans (φ.toAddEquiv.trans (t.trans g.toAddEquiv)) with
    map_mul' := ?_, commutes' := ?_ }
  · intro x y
    have h : τ.symm (x * y) = τ.symm y * τ.symm x := by
      apply τ.injective
      change τ (τ.symm (x * y)) = tensorConj σ q (τ.symm y * τ.symm x)
      simp only [tensorConj_mul, τ, AddEquiv.apply_symm_apply]
    change g (φ (τ.symm (x * y)))ᵀ = g (φ (τ.symm x))ᵀ * g (φ (τ.symm y))ᵀ
    rw [h, map_mul φ, transpose_mul, map_mul g]
  · intro a
    change g (φ (τ.symm (a ⊗ₜ[K] (1 : A))))ᵀ = algebraMap (L q) (M q) a
    rw [show τ.symm (a ⊗ₜ[K] (1 : A)) = c.symm a ⊗ₜ[K] (1 : A) by
      rw [tensorConj_symm_tmul, σ.involution.apply_one]]
    change g (φ (algebraMap (L (bar q)) (T (bar q)) (c.symm a)))ᵀ = _
    rw [φ.commutes]
    apply Matrix.ext
    intro i j
    change c ((algebraMap (L (bar q)) (M (bar q)) (c.symm a)) j.rev i.rev) =
      (algebraMap (L q) (M q) a) i j
    by_cases h : i = j
    · subst j
      simp [Matrix.algebraMap_eq_diagonal]
    · have hrev : j.rev ≠ i.rev := fun h' => h (Fin.rev_injective h').symm
      simp [Matrix.algebraMap_eq_diagonal, h, hrev]

omit [NumberField E] in
private theorem conjugateChart_apply (q : FinitePlacesAbove K p)
    (φ : (adicCompletion K (bar q).1 ⊗[K] A) ≃ₐ[adicCompletion K (bar q).1]
      Matrix (Fin n) (Fin n) (adicCompletion K (bar q).1))
    (x : T q) (i j : Fin n) :
    conjugateChart σ q φ x i j =
      completedConj (E := E) q (φ ((tensorConj σ q).symm x) j.rev i.rev) :=
  rfl

variable {ι : Type*} [Fintype ι] (b : Basis ι K A)

omit [NumberField E] in
private theorem conjugateChart_integral (q : FinitePlacesAbove K p)
    (φ : (adicCompletion K (bar q).1 ⊗[K] A) ≃ₐ[adicCompletion K (bar q).1]
      Matrix (Fin n) (Fin n) (adicCompletion K (bar q).1))
    (hφ : ∀ x, φ x ∈ S (bar q) ↔ HasIntegralCoordinates b (bar q).1 x)
    (hb : ∀ r : FinitePlacesAbove K p, ∀ i j,
      algebraMap K (L r) (b.repr (σ.involution (b i)) j) ∈ O r) (x : T q) :
    conjugateChart σ q φ x ∈ S q ↔ HasIntegralCoordinates b q.1 x := by
  let y := (tensorConj σ q).symm x
  have h : conjugateChart σ q φ x ∈ S q ↔ φ y ∈ S (bar q) := by
    constructor
    · intro hx i j
      have hentry := hx j.rev i.rev
      rw [conjugateChart_apply, Fin.rev_rev, Fin.rev_rev] at hentry
      exact (completedConj_integral (E := E) q _).mp hentry
    · intro hy i j
      rw [conjugateChart_apply]
      exact (completedConj_integral (E := E) q _).mpr (hy j.rev i.rev)
  rw [h, hφ, ← tensorConj_integral_iff σ b q (hb q) (hb (bar q)) y]
  rw [AddEquiv.apply_symm_apply]

variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]

set_option maxHeartbeats 600000 in
/-- Given integral split charts at every place above an unramified rational place,
choose compatible charts for the involution, with the same integral lattices. -/
theorem exists_integralUnramifiedChart (hn : 0 < n) (hunram : IsUnramifiedAt p K)
    (htwo : ∀ q : FinitePlacesAbove K p, algebraMap K (L q) ((2 : K)⁻¹) ∈ O q)
    (hb : ∀ q : FinitePlacesAbove K p, ∀ i j,
      algebraMap K (L q) (b.repr (σ.involution (b i)) j) ∈ O q)
    (hsplit : ∀ q : FinitePlacesAbove K p, ∃ φ : T q ≃ₐ[L q] M q,
      ∀ x, φ x ∈ S q ↔ HasIntegralCoordinates b q.1 x) :
    ∃ c : UnramifiedChart σ p n,
      ∀ (q : FinitePlacesAbove K p) (x : T q), c.charts q x ∈ S q ↔
        HasIntegralCoordinates b q.1 x := by
  classical
  let split (q : FinitePlacesAbove K p) := (hsplit q).choose
  let fixed (q : FinitePlacesAbove K p) (e : bar q = q) :=
    exists_fixedPlace_integralChart q e σ (split q) b hn
      (ramificationIdx_under_eq_one q (hunram q)) (htwo q) (hb q) (hsplit q).choose_spec
  let order := Fintype.equivFin (FinitePlacesAbove K p)
  let charts : PlaceCharts K A p n := fun q =>
    if e : bar q = q then (fixed q e).choose
    else if order q < order (bar q) then split q
    else conjugateChart σ q (split (bar q))
  have hintegral (q : FinitePlacesAbove K p) (x : T q) :
      charts q x ∈ S q ↔ HasIntegralCoordinates b q.1 x := by
    by_cases h : bar q = q
    · rw [show charts q = (fixed q h).choose by simp only [charts, dite_eq_left h]]
      exact (fixed q h).choose_spec.1 x
    · by_cases hlt : order q < order (bar q)
      · simpa only [charts, dite_eq_right h, ite_eq_left hlt] using (hsplit q).choose_spec x
      · simpa only [charts, dite_eq_right h, ite_eq_right hlt] using
          conjugateChart_integral σ b q (split (bar q)) (hsplit (bar q)).choose_spec hb x
  have hpaired (q : FinitePlacesAbove K p) (h : bar q ≠ q) (hgt : order (bar q) < order q)
      (x : ∀ s : FinitePlacesAbove K p, T s) (i j : Fin n) :
      charts q (tensorConj σ q (x (bar q))) i j =
        completedConj (E := E) q (charts (bar q) (x (bar q)) j.rev i.rev) := by
    have hbar : bar (bar q) ≠ bar q := by simpa only [placeConj_placeConj] using Ne.symm h
    have hlt : order (bar q) < order (bar (bar q)) := by rwa [placeConj_placeConj]
    simp only [charts, dite_eq_right h, ite_eq_right (not_lt_of_gt hgt), dite_eq_right hbar, ite_eq_left hlt,
      conjugateChart_apply, AddEquiv.symm_apply_apply]
  have hconj (x : ∀ s : FinitePlacesAbove K p, T s) (q : FinitePlacesAbove K p) (i j : Fin n) :
      charts q (tensorConj σ q (x (bar q))) i j =
        completedConj (E := E) q (charts (bar q) (x (bar q)) j.rev i.rev) := by
    by_cases e : bar q = q
    · rw [← tensorConjTo_apply_family σ q q e x,
        ← completedConjTo_apply_family q q e (fun s => charts s (x s) j.rev i.rev)]
      simpa only [charts, dite_eq_left e] using (fixed q e).choose_spec.2 (x q) i j
    · by_cases hlt : order q < order (bar q)
      · let y (s : FinitePlacesAbove K p) := tensorConj σ s (x (bar s))
        have hbar : bar (bar q) ≠ bar q := by simpa only [placeConj_placeConj] using Ne.symm e
        have hgt : order (bar (bar q)) < order (bar q) := by rwa [placeConj_placeConj]
        have h := hpaired (bar q) hbar hgt y j.rev i.rev
        rw [show tensorConj σ (bar q) (y (bar (bar q))) = x (bar q) from
          tensorConj_cycle σ x (bar q), Fin.rev_rev, Fin.rev_rev] at h
        change charts q (y q) i j =
          completedConj (E := E) q (charts (bar q) (x (bar q)) j.rev i.rev)
        rw [h]
        exact (completedConj_cycle (E := E) (fun s => charts s (y s) i j) q).symm
      · exact hpaired q e (lt_of_le_of_ne (le_of_not_gt hlt)
          (fun h => e (order.injective h))) x i j
  refine ⟨{
    charts := charts
    conj := fun q => (completedConj (E := E) q).toRingHom
    conj_integer := fun q x => (completedConj_integral (E := E) q x).mpr
    involution_eq := ?_ }, hintegral⟩
  intro X q i j
  obtain ⟨x, rfl⟩ := (chartEquiv charts).surjective X
  rw [transportedInvolution, RingEquiv.symm_apply_apply]
  change charts q (PlaceTensor.placeTensorEquiv p A (σ.rationalInvolution.baseChange _ x) q) i j =
    completedConj (E := E) q (charts (bar q) (PlaceTensor.placeTensorEquiv p A x (bar q)) j.rev i.rev)
  rw [placeTensorEquiv_involution]
  exact hconj (PlaceTensor.placeTensorEquiv p A x) q i j

end Langlands.Shimura.KottwitzUnramified
