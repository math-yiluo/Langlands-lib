import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentUnitaryHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.ExponentContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.ShiftInvariance
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryIsometry
import Langlands.Representation.NormalizedIntertwining.Archimedean.VerticalBound

/-!
# Holomorphy of adjacent normalized operators at unitary points

For unitarizable blocks, the normalized operator `N(τ, π, ·)` of an adjacent transposition
`τ = (i i+1)` is holomorphic at every `s` with `Re(s_i - s_{i+1}) = 0`, given the adjoint and
cocycle relations, normalized presentations, entire `ε`-factors and normalizing numerators
that do not vanish identically (`adjacentUnitaryHolomorphy_of`). The proof follows Arthur:
unitarity at imaginary parameters bounds the chart numerators by the denominator along a
vertical line, so the denominator can be divided by its zeros there. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate TensorProduct
open MeasureTheory Filter Topology

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}
  {N : ℕ} {B : BlockShape N}

/-- A normalized presentation can be given any entire denominator `den` for which the
coefficients of `den / P.den` times the chart numerator of `P` continue holomorphically. -/
theorem exists_normalizedPresentation_of_entire {a : Fˣ}
    (hε : ∀ xs ys, Differentiable ℂ fun z => (S.pairEpsilon xs ys a z : ℂ))
    {σ : Equiv.Perm (Fin B.length)} {π : Blocks F B}
    (hadm : ∀ i, IsAdmissibleGKModule (permutedBlocks σ π i).gkRep)
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation S a σ π P) {den : (Fin B.length → ℂ) → ℂ}
    (hden : Differentiable ℂ den) (hne : ∃ t, P.den t ≠ 0 ∧ den t ≠ 0)
    (hG : ∀ (f : inducedKFinite π 0) (k : unitaryCompact F N)
      (m : (permutedShape B σ).Levi F), ∃ G : (Fin B.length → ℂ) → ℂ, Differentiable ℂ G ∧
        ∀ t, P.den t ≠ 0 → den t ≠ 0 →
          P.den t * G t = den t * P.chartNumerator t (compactRestriction f) k m) :
    ∃ P' : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation S a σ π P' ∧ P'.den = den ∧
        ∀ t, P.den t ≠ 0 → den t ≠ 0 → P'.value t = P.value t := by
  set C : Set (Fin B.length → ℂ) := {t | P.den t ≠ 0 ∧ den t ≠ 0} with hCdef
  have hC : IsOpen C :=
    (isOpen_ne_fun P.den_differentiable.continuous continuous_const).inter
      (isOpen_ne_fun hden.continuous continuous_const)
  have hCne : C.Nonempty := hne
  have hchart : ∀ t (f : inducedKFinite π 0), compactRestriction
      ((P.value t).1 (changeExponents B π 0 (id t) f)) =
        (P.den t)⁻¹ • P.chartNumerator t (compactRestriction f) := by
    intro t f
    simp only [MeromorphicFamily.value, Submodule.coe_smul, LinearMap.smul_apply, map_smul]
    congr 1
    rw [P.chart]
    exact congrArg _ (compactRestriction_changeExponents (π := π) (s := 0) (t := t) (f := f))
  obtain ⟨P', hP'den, hP'val⟩ := MeromorphicFamily.exists_of_continuation
    (θ := id) (θ' := permutedParameter σ)
    (fun l => differentiable_apply l)
    (fun l => by simpa [permutedParameter] using differentiable_apply (σ⁻¹ l))
    hC hCne (fun t => P.value t) hden (fun t ht => ht.2)
    (fun f => by
      obtain ⟨L, hLfin, hL⟩ := MeromorphicFamily.exists_finiteDimensional_chartNumerator_range
        (P := P) (hadm := hadm) (s := 0) (f := f)
      exact ⟨L, hLfin, fun t _ => by rw [hchart]; exact L.smul_mem _ (hL t)⟩)
    (fun f k m => by
      obtain ⟨G, hGd, hG'⟩ := hG f k m
      refine ⟨G, hGd, fun t ht => ?_⟩
      rw [hchart]
      simp only [Pi.smul_apply, smul_eq_mul]
      have h1 := hG' t ht.1 ht.2
      field_simp [ht.1]
      linear_combination h1)
  obtain ⟨ds, P₀, hds, hP₀, hrel⟩ := hP
  refine ⟨P', ⟨ds, P₀, hds, hP₀, ?_⟩, hP'den, fun t h1 h2 => hP'val t ⟨h1, h2⟩⟩
  refine P'.weighted_num_eq_of_nonempty_open P₀
    ((normalizingNumerator_differentiable _ ds).mul P₀.den_differentiable)
    (P'.den_differentiable.mul (normalizingDenominator_differentiable _ ds a hε)) hC hCne ?_
  intro t ht
  have hnum : P'.num t = (den t / P.den t) • P.num t := by
    have hv := hP'val t ht
    simp only [MeromorphicFamily.value] at hv
    have := congrArg (fun A => den t • A) hv
    simp only [hP'den, smul_inv_smul₀ ht.2] at this
    rw [this, smul_smul, div_eq_mul_inv]
  rw [hnum, smul_smul, mul_comm _ (den t / P.den t), ← smul_smul, hrel t, smul_smul, hP'den]
  congr 1
  field_simp [ht.1]

omit [MeasurableSpace F] in
theorem chartNumerator_eq_compactRestriction {σ : Equiv.Perm (Fin B.length)} {π : Blocks F B}
    (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (t : Fin B.length → ℂ) (f : inducedKFinite π 0) :
    P.chartNumerator t (compactRestriction f) =
      compactRestriction ((P.num t).1 (changeExponents B π 0 t f)) := by
  rw [P.chart]
  exact congrArg _ (compactRestriction_changeExponents (π := π) (s := 0) (t := t) (f := f)).symm

/-- Two entire functions that do not vanish identically have a common nonzero. -/
theorem exists_ne_zero_and_ne_zero {f g : (Fin B.length → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf0 : ∃ t, f t ≠ 0) (hg0 : ∃ t, g t ≠ 0) :
    ∃ t, f t ≠ 0 ∧ g t ≠ 0 :=
  ((dense_ne_zero_of_differentiable hf hf0).inter_of_isOpen_left
    (dense_ne_zero_of_differentiable hg hg0)
    (isOpen_ne_fun hf.continuous continuous_const)).nonempty

/-- Translating a normalized presentation of an adjacent operator by `u` with `u_i = u_j`:
another normalized presentation with denominator `t ↦ P.den (t - u)`. -/
theorem exists_normalizedPresentation_translate {a : Fˣ}
    (hε : ∀ xs ys, Differentiable ℂ fun z => (S.pairEpsilon xs ys a z : ℂ))
    {i j : Fin B.length} (hij : j.val = i.val + 1) {π : Blocks F B}
    (hadm : ∀ l, IsAdmissibleGKModule (permutedBlocks (Equiv.swap i j) π l).gkRep)
    (hN : ∀ ds : Fin B.length → List S.Param,
      ∃ t, normalizingNumerator S (Equiv.swap i j) ds t ≠ 0)
    {P : MeromorphicFamily π (permutedBlocks (Equiv.swap i j) π) id
      (permutedParameter (Equiv.swap i j))}
    (hP : IsNormalizedPresentation S a (Equiv.swap i j) π P) {u : Fin B.length → ℂ}
    (hu : u i = u j) :
    ∃ P' : MeromorphicFamily π (permutedBlocks (Equiv.swap i j) π) id
        (permutedParameter (Equiv.swap i j)),
      IsNormalizedPresentation S a (Equiv.swap i j) π P' ∧ ∀ t, P'.den t = P.den (t - u) := by
  have hdu : Differentiable ℂ fun t => P.den (t - u) :=
    P.den_differentiable.comp (differentiable_id.sub_const u)
  have hne : ∃ t, P.den t ≠ 0 ∧ P.den (t - u) ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := P.den_ne_zero
    exact exists_ne_zero_and_ne_zero P.den_differentiable hdu ⟨t₀, ht₀⟩
      ⟨t₀ + u, by simpa using ht₀⟩
  obtain ⟨P', hP', hden, -⟩ := exists_normalizedPresentation_of_entire hε hadm hP hdu hne
    (fun f k m => ⟨fun t => P.chartNumerator (t - u) (compactRestriction f) k m,
      (P.chartNumerator_differentiable _ k m).comp (differentiable_id.sub_const u),
      fun t _ _ => by
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + u := ⟨t - u, by simp⟩
        simp only [add_sub_cancel_right]
        have h := normalized_shift_cleared hij hP hN hu t' f
        rw [← chartNumerator_eq_compactRestriction, ← chartNumerator_eq_compactRestriction] at h
        have hkm := congrFun (congrFun h k) m
        simp only [Pi.smul_apply, smul_eq_mul] at hkm
        linear_combination -hkm⟩)
  exact ⟨P', hP', fun t => by rw [hden]⟩

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The unitarity bound: at parameters with all exponents imaginary where both `P` (for
`N(σ, π, ·)`) and `Q` (for `N(σ⁻¹, σπ, ·)`) are regular, each coefficient of the chart
numerator of `P` is bounded by a fixed multiple of `|P.den|`. -/
theorem exists_chartNumerator_bound (hadj : AdjointFor F S) (hcoc : NormalizedCocycleFor F S)
    (a : Fˣ) {π : Blocks F B} (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (h : ∀ i, InvariantPositiveForm (π i).gkRep)
    (hskew : ∀ i (X : Matrix (Fin (B.size i)) (Fin (B.size i)) F) (v w : (π i).KFinite),
      (h i).inner ((π i).gkLie (1 ⊗ₜ X) v) w + (h i).inner v ((π i).gkLie (1 ⊗ₜ X) w) = 0)
    (σ : Equiv.Perm (Fin B.length))
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation S a σ π P)
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ⁻¹)}
    (hQ : IsNormalizedPresentation S a (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π) Q)
    (f₀ : inducedKFinite π 0) (k₀ : unitaryCompact F N) (m₀ : (permutedShape B σ).Levi F) :
    ∃ K : ℝ, ∀ t : Fin B.length → ℂ, (∀ l, (t l).re = 0) → P.den t ≠ 0 →
      Q.den (permutedParameter σ t) ≠ 0 →
        ‖P.chartNumerator t (compactRestriction f₀) k₀ m₀‖ ≤ K * ‖P.den t‖ := by
  let _ : MeasurableSpace (unitaryCompact F N) := borel _
  have _ : BorelSpace (unitaryCompact F N) := ⟨rfl⟩
  let μ : Measure (unitaryCompact F N) := Measure.haar
  obtain ⟨H₀, hH₀, -, -, -⟩ := exists_leviForm π h
  obtain ⟨H, hH, hherm, hnonneg, hdef⟩ :=
    exists_leviForm (permutedBlocks σ π) fun i => h (σ⁻¹ i)
  have hadm : ∀ i, IsAdmissibleGKModule (permutedBlocks σ π i).gkRep := fun i => (hπ (σ⁻¹ i)).2
  obtain ⟨L, hLfin, hL⟩ := MeromorphicFamily.exists_finiteDimensional_chartNumerator_range
    (P := P) (hadm := hadm) (s := 0) (f := f₀)
  let V : Submodule ℂ (inducedKFinite (permutedBlocks σ π) 0) :=
    L.comap (compactRestriction (π := permutedBlocks σ π) (s := 0))
  have hVfin : FiniteDimensional ℂ V := by
    have hmap : V.map (compactRestriction (π := permutedBlocks σ π) (s := 0)) ≤ L :=
      Submodule.map_comap_le _ _
    have : FiniteDimensional ℂ (V.map (compactRestriction (π := permutedBlocks σ π) (s := 0))) :=
      Submodule.finiteDimensional_of_le hmap
    exact LinearEquiv.finiteDimensional
      (Submodule.equivMapOfInjective _ (compactRestriction_injective _) V).symm
  obtain ⟨C, hC⟩ := exists_sq_le_pairing H hherm hnonneg hdef μ V k₀ m₀
  set M₀ : ℂ := ∫ k, H₀ (slice B 0 (f₀ : Langlands.GeneralLinear N F → ℂ) k)
    (slice B 0 (f₀ : Langlands.GeneralLinear N F → ℂ) k) ∂μ with hM₀
  refine ⟨Real.sqrt (C * M₀.re), fun t ht hPt hQt => ?_⟩
  set y := (P.value t).1 (changeExponents B π 0 t f₀) with hy
  set x := changeExponents (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ t) 0 y
    with hx
  have hcx : compactRestriction x = (P.den t)⁻¹ • P.chartNumerator t (compactRestriction f₀) := by
    rw [hx, compactRestriction_changeExponents, hy]
    simp only [MeromorphicFamily.value, Submodule.coe_smul, LinearMap.smul_apply, map_smul]
    rw [chartNumerator_eq_compactRestriction]
  have hxV : x ∈ V := by
    change compactRestriction x ∈ L
    rw [hcx]
    exact L.smul_mem _ (hL t)
  have hslice : ∀ k : unitaryCompact F N,
      slice (permutedShape B σ) 0 (x : Langlands.GeneralLinear N F → ℂ) k =
        slice (permutedShape B σ) (permutedParameter σ t) (y : Langlands.GeneralLinear N F → ℂ)
          k := fun k =>
    congrFun (compactRestriction_changeExponents (π := permutedBlocks σ π)
      (s := permutedParameter σ t) (t := 0) (f := y)) k
  have hslice₀ : ∀ k : unitaryCompact F N,
      slice B t ((changeExponents B π 0 t f₀ : inducedKFinite π t) :
        Langlands.GeneralLinear N F → ℂ) k = slice B 0 (f₀ : Langlands.GeneralLinear N F → ℂ) k :=
    fun k => congrFun (compactRestriction_changeExponents (π := π) (s := 0) (t := t) (f := f₀)) k
  have hiso := pairing_value_eq hadj hcoc a hπ h hskew σ H₀ H hH₀ hH μ ht hP hQ hPt hQt
    (changeExponents B π 0 t f₀)
  have hint : ∫ k, H (slice (permutedShape B σ) 0 (x : Langlands.GeneralLinear N F → ℂ) k)
      (slice (permutedShape B σ) 0 (x : Langlands.GeneralLinear N F → ℂ) k) ∂μ = M₀ := by
    simp only [hslice, hM₀]
    rw [← hy] at hiso
    rw [hiso]
    simp only [hslice₀]
  have hb := hC x hxV
  rw [hint] at hb
  have hval : slice (permutedShape B σ) 0 (x : Langlands.GeneralLinear N F → ℂ) k₀ m₀ =
      (P.den t)⁻¹ * P.chartNumerator t (compactRestriction f₀) k₀ m₀ := by
    have := congrFun (congrFun hcx k₀) m₀
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact this
  rw [hval, norm_mul, norm_inv, mul_pow] at hb
  have hden : 0 < ‖P.den t‖ := norm_pos_iff.mpr hPt
  have h2 : ‖P.chartNumerator t (compactRestriction f₀) k₀ m₀‖ ^ 2 ≤
      (C * M₀.re) * ‖P.den t‖ ^ 2 := by
    have h3 : ‖P.chartNumerator t (compactRestriction f₀) k₀ m₀‖ ^ 2 =
        ‖P.den t‖ ^ 2 *
          (‖P.den t‖⁻¹ ^ 2 * ‖P.chartNumerator t (compactRestriction f₀) k₀ m₀‖ ^ 2) := by
      field_simp
    rw [h3, mul_comm (C * M₀.re)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  calc ‖P.chartNumerator t (compactRestriction f₀) k₀ m₀‖
      = Real.sqrt (‖P.chartNumerator t (compactRestriction f₀) k₀ m₀‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((C * M₀.re) * ‖P.den t‖ ^ 2) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt (C * M₀.re) * ‖P.den t‖ := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem exists_normalizedPresentation_translate' {a : Fˣ}
    (hε : ∀ xs ys, Differentiable ℂ fun z => (S.pairEpsilon xs ys a z : ℂ))
    {i j : Fin B.length} (hij : j.val = i.val + 1) {σ : Equiv.Perm (Fin B.length)}
    (hσ : σ = Equiv.swap i j) {π : Blocks F B}
    (hadm : ∀ l, IsAdmissibleGKModule (permutedBlocks σ π l).gkRep)
    (hN : ∀ ds : Fin B.length → List S.Param, ∃ t, normalizingNumerator S σ ds t ≠ 0)
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation S a σ π P) {u : Fin B.length → ℂ} (hu : u i = u j) :
    ∃ P' : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation S a σ π P' ∧ ∀ t, P'.den t = P.den (t - u) := by
  subst hσ
  exact exists_normalizedPresentation_translate hε hij hadm hN hP hu

/-- The rank-one step: for unitarizable blocks, the normalized operator of an adjacent
transposition `(i i+1)` is holomorphic at every `s` with `Re(s_i - s_{i+1}) = 0`, given the
adjoint identity, the cocycle relation, normalized presentations, entire `ε`-factors,
normalizing numerators that do not vanish identically, and invariant skew forms on
unitarizable blocks. -/
theorem adjacentUnitaryHolomorphy_of (hadj : AdjointFor F S) (hcoc : NormalizedCocycleFor F S)
    (hex : ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
      (∀ i, (π i).IsIrreducibleAdmissible) → ∀ σ : Equiv.Perm (Fin B.length),
        ∃ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
          IsNormalizedPresentation S a σ π P)
    (hε : ∀ (a : Fˣ) xs ys, Differentiable ℂ fun z => (S.pairEpsilon xs ys a z : ℂ))
    (hN : ∀ (m : ℕ) (σ : Equiv.Perm (Fin m)) (ds : Fin m → List S.Param),
      ∃ t, normalizingNumerator S σ ds t ≠ 0)
    (hunit : ∀ {n : ℕ} (b : Block F n), S.IsUnitarizable b →
      ∃ h : InvariantPositiveForm b.gkRep, ∀ (X : Matrix (Fin n) (Fin n) F) (v w : b.KFinite),
        h.inner (b.gkLie (1 ⊗ₜ X) v) w + h.inner v (b.gkLie (1 ⊗ₜ X) w) = 0) :
    AdjacentUnitaryHolomorphyFor F S := by
  intro a N B π hπu i j hij s hs
  have hπ : ∀ l, (π l).IsIrreducibleAdmissible := fun l => (hπu l).1
  choose h hskew using fun l => hunit (π l) (hπu l).2
  have hji : j ≠ i := fun e => by
    rw [e] at hij
    omega
  obtain ⟨P, hP⟩ := hex a N B π hπ (Equiv.swap i j)
  obtain ⟨Q, hQ⟩ := hex a N (permutedShape B (Equiv.swap i j))
    (permutedBlocks (Equiv.swap i j) π) (fun l => hπ _) (Equiv.swap i j)⁻¹
  have hadmP : ∀ l, IsAdmissibleGKModule (permutedBlocks (Equiv.swap i j) π l).gkRep :=
    fun l => (hπ _).2
  have hadmQ : ∀ l, IsAdmissibleGKModule (permutedBlocks (B := permutedShape B (Equiv.swap i j))
      (Equiv.swap i j)⁻¹ (permutedBlocks (Equiv.swap i j) π) l).gkRep := fun l => (hπ _).2
  -- Translate `P` so that the line below meets imaginary parameters.
  obtain ⟨s₀, hs₀⟩ := P.den_ne_zero
  let u : Fin B.length → ℂ := fun l => if l = i then -((s₀ j).re : ℂ) else -((s₀ l).re : ℂ)
  have hu : u i = u j := by simp [u]
  obtain ⟨P', hP', hP'den⟩ :=
    exists_normalizedPresentation_translate (hε a) hij hadmP (hN _ _) hP hu
  have hP's : P'.den (s₀ + u) ≠ 0 := by
    rw [hP'den, add_sub_cancel_right]
    exact hs₀
  -- The line `λ(z)` with `λ(z)_i - λ(z)_j = z`.
  let s'' : Fin B.length → ℂ := s₀ + u
  let lam : ℂ → Fin B.length → ℂ := fun z => s'' + (z - (s'' i - s'' j)) • Pi.single i (1 : ℂ)
  have hlam_i : ∀ z, lam z i = z + s'' j := by
    intro z
    simp only [lam, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    ring
  have hlam_ne : ∀ z l, l ≠ i → lam z l = s'' l := by
    intro z l hl
    simp [lam, Pi.single_eq_of_ne hl]
  have hlam_ℓ : ∀ z, lam z i - lam z j = z := by
    intro z
    rw [hlam_i, hlam_ne z j hji]
    ring
  have hlam_s : lam (s'' i - s'' j) = s'' := by
    simp [lam]
  have hlam_d : Differentiable ℂ lam :=
    (differentiable_const s'').add ((differentiable_id.sub_const _).smul_const _)
  have hlam_im : ∀ z : ℂ, z.re = 0 → ∀ l, (lam z l).re = 0 := by
    intro z hz l
    by_cases hl : l = i
    · rw [hl, hlam_i]
      simp [s'', u, hji, hz]
    · rw [hlam_ne z l hl]
      simp [s'', u, hl]
  set D : ℂ → ℂ := fun z => P'.den (lam z) with hDdef
  have hD : Differentiable ℂ D := P'.den_differentiable.comp hlam_d
  have hD0 : D (s'' i - s'' j) ≠ 0 := by
    simp only [hDdef, hlam_s]
    exact hP's
  -- Translate `Q` so that its denominator does not vanish identically along `τλ`.
  obtain ⟨r₀, hr₀⟩ := Q.den_ne_zero
  let z₁ : ℂ := r₀ j - r₀ i
  let v : Fin (permutedShape B (Equiv.swap i j)).length → ℂ :=
    permutedParameter (Equiv.swap i j) (lam z₁) - r₀
  have hv : v i = v j := by
    simp only [v, Pi.sub_apply, permutedParameter, swap_inv_eq, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    rw [hlam_i, hlam_ne z₁ j hji]
    simp only [z₁]
    ring
  obtain ⟨Q', hQ', hQ'den⟩ := exists_normalizedPresentation_translate'
    (B := permutedShape B (Equiv.swap i j)) (hε a) hij (Equiv.swap_inv i j) hadmQ (hN _ _) hQ hv
  set DQ : ℂ → ℂ := fun z => Q'.den (permutedParameter (Equiv.swap i j) (lam z)) with hDQdef
  have hDQ : Differentiable ℂ DQ := by
    refine Q'.den_differentiable.comp ?_
    rw [differentiable_pi]
    intro l
    exact (differentiable_pi.mp hlam_d) _
  have hDQ0 : DQ z₁ ≠ 0 := by
    simp only [hDQdef, hQ'den, v, sub_sub_cancel]
    exact hr₀
  -- Orders at `z₀ = s_i - s_j`.
  set z₀ : ℂ := s i - s j with hz₀
  obtain ⟨m, g, hg, hg0, hfac⟩ := exists_order_factor hD ⟨_, hD0⟩ z₀
  obtain ⟨D₁, hD₁, hD₁z₀, hD₁fac⟩ := exists_entire_quotient hD hg hfac
  have hℓ : Differentiable ℂ fun t : Fin B.length → ℂ => t i - t j :=
    (differentiable_apply i).sub (differentiable_apply j)
  obtain ⟨P'', hP'', hP''den, -⟩ := exists_normalizedPresentation_of_entire (hε a) hadmP hP'
    (den := fun t => D₁ (t i - t j)) (hD₁.comp hℓ)
    ⟨s'', hP's, by
      intro h0
      apply hD0
      rw [hD₁fac, h0, mul_zero]⟩
    (fun f k m' => by
      obtain ⟨K, hK⟩ := exists_chartNumerator_bound hadj hcoc a hπ h hskew (Equiv.swap i j) hP'
        hQ' f k m'
      have hn : Differentiable ℂ fun z => P'.chartNumerator (lam z) (compactRestriction f) k m' :=
        (P'.chartNumerator_differentiable _ k m').comp hlam_d
      have hbound : ∀ᶠ y : ℝ in 𝓝[≠] (0 : ℝ),
          ‖P'.chartNumerator (lam (z₀ + (y : ℂ) * Complex.I)) (compactRestriction f) k m'‖ ≤
            K * ‖D (z₀ + (y : ℂ) * Complex.I)‖ := by
        filter_upwards [eventually_vertical_ne_zero hD ⟨_, hD0⟩ z₀,
          eventually_vertical_ne_zero hDQ ⟨z₁, hDQ0⟩ z₀] with y h1 h2
        refine hK _ (hlam_im _ ?_) h1 h2
        simpa [hz₀] using hs
      obtain ⟨n₁, hn₁, hn₁fac⟩ :=
        exists_entire_quotient_of_vertical_bound hn hD₁.continuous hD₁fac hbound
      refine ⟨fun t => n₁ (t i - t j), hn₁.comp hℓ, fun t _ _ => ?_⟩
      have hall : (fun t : Fin B.length → ℂ => P'.den t * n₁ (t i - t j)) =
          fun t => D₁ (t i - t j) * P'.chartNumerator t (compactRestriction f) k m' := by
        refine Langlands.Analysis.eq_of_differentiable_eqOn_open
          (P'.den_differentiable.mul (hn₁.comp hℓ))
          ((hD₁.comp hℓ).mul (P'.chartNumerator_differentiable _ k m'))
          (isOpen_ne_fun hℓ.continuous
            (continuous_const : Continuous fun _ : Fin B.length → ℂ => z₀))
          ⟨fun l => if l = i then z₀ + 1 else 0, by simp [hji]⟩ ?_
        intro t ht
        have ht' : t i - t j - z₀ ≠ 0 := sub_ne_zero.mpr ht
        let w : Fin B.length → ℂ := lam (t i - t j) - t
        have hw : w i = w j := by
          simp only [w, Pi.sub_apply]
          rw [hlam_i, hlam_ne _ j hji]
          ring
        have hSI := normalized_shift_cleared hij hP' (hN _ _) hw t f
        rw [← chartNumerator_eq_compactRestriction, ← chartNumerator_eq_compactRestriction,
          show t + w = lam (t i - t j) by simp [w]] at hSI
        have hkm := congrFun (congrFun hSI k) m'
        simp only [Pi.smul_apply, smul_eq_mul] at hkm
        have e1 := hn₁fac (t i - t j)
        have e2 := hD₁fac (t i - t j)
        simp only [hDdef] at e2
        rw [e1, e2] at hkm
        apply mul_left_cancel₀ (pow_ne_zero m ht')
        linear_combination hkm
      exact congrFun hall t)
  refine ⟨P'', hP'', ?_⟩
  show P''.den s ≠ 0
  rw [hP''den]
  show D₁ z₀ ≠ 0
  rw [hD₁z₀]
  exact hg0
