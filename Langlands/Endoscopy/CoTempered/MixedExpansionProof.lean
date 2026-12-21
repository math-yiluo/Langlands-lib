import Langlands.Endoscopy.CoTempered.MixedExpansion

/-! # The gamma expansions of case (c) from tensor presentations -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Filter JacquetBlocks JacquetGamma
open scoped _root_.Topology
universe u g r i o w

namespace MixedGamma
variable {W : Type w} [DecidableEq W]

/-- The Weil spectrum computation on the line of a `JacquetGamma.Line`. -/
private theorem line_spectral {A : StarFactors.{u}} {φ : Multiset (W × ℕ)}
    {Δ : Multiset (W × ℤ × ℕ)} {H : Family A φ Δ} {b a : W} (L : Line H b a)
    (hw : WeilSpectrumStatement.{u,u}) :
    (∀ z ∈ H.spectrum a, ‖z‖ = 1) ∧ (H.spectrum a).map (·⁻¹) = H.spectrum a ∧
      (H.spectrum a).count 1 = if b = a then 1 else 0 := by
  have h := hw A.F A.E A.lift L.σ (H.ρ a) L.trivial (H.second a) L.temp L.temp'
  have hσ := L.self
  have hρ := L.self'
  unfold Family.spectrum
  rw [L.conjugate]
  cases he : A.lift <;> rw [he] at h hσ hρ <;> obtain ⟨h1,h2,h3⟩ := h hσ hρ <;>
    refine ⟨h1,h2,?_⟩ <;> simpa only [L.label] using h3 L.simple L.simple'

/-- Reversing the order of `l` doubled twists `l-1-2i`. -/
private theorem prod_reflect (f : ℤ → ℂ) (l : ℕ) :
    ((Finset.univ : Finset (Fin l)).val.map fun i : Fin l => f ((l : ℤ) - 1 - 2 * (i : ℕ))).prod =
      ∏ i ∈ Finset.range l, f (2 * (i : ℤ) + 1 - l) := by
  change ∏ i : Fin l, f ((l : ℤ) - 1 - 2 * (i : ℕ)) = _
  rw [Fin.prod_univ_eq_prod_range (fun i => f ((l : ℤ) - 1 - 2 * (i : ℕ))) l,
    ← Finset.prod_range_reflect (fun i : ℕ => f (2 * (i : ℤ) + 1 - l)) l]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  congr 1
  omega

/-- One tempered block written as singles is its initial string. -/
private theorem block_strings (q : ℝ) (X : Multiset ℂ) (n l : ℕ) (s : ℂ) :
    ((Finset.univ : Finset (Fin l)).val.map fun i : Fin l =>
      initialBlock q X n ((l : ℤ) - 1 - 2 * (i : ℕ)) 1 s).prod = initialString q X n l s := by
  rw [prod_reflect (fun c => initialBlock q X n c 1 s) l]
  unfold initialBlock initialString
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_eq_multiset_prod, Multiset.prod_map_prod_map]
  congr 1

omit [DecidableEq W] in
/-- The denominator product over `initialStrings φ` is the numerator product over `φ`. -/
private theorem denominator_strings (q : ℝ) (Z : W → Multiset ℂ) (n : ℕ)
    (φ : Multiset (W × ℕ)) (s : ℂ) :
    initialDenominator q Z n (initialStrings φ) s = initialNumerator q Z n φ s := by
  induction φ using Multiset.induction_on with
  | empty => simp [initialDenominator, initialNumerator, initialStrings]
  | cons a φ ih =>
    simp only [initialDenominator, initialNumerator, initialStrings, Multiset.cons_bind,
      Multiset.map_add, Multiset.prod_add, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    rw [ih, Multiset.map_map]
    congr 1
    exact block_strings q (Z a.1) n a.2 s

omit [DecidableEq W] in
/-- The denominator product over the strings of a mixed block is a product of segments. -/
private theorem denominator_mixed (q : ℝ) (Z : W → Multiset ℂ) (n : ℕ) (a : W) (l : ℕ)
    (s : ℂ) :
    initialDenominator q Z n (mixedStrings a l) s = segments (initialBlock q (Z a) n) 0 l 2 s := by
  unfold initialDenominator mixedStrings segments
  rw [Multiset.map_map]
  refine (prod_reflect (fun c => initialBlock q (Z a) n c 2 s) l).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  ring

omit [DecidableEq W] in
/-- The tensor computation for `X^{GL} ⊗ φ'` with `φ'` presented in the Weil basis of `H`. -/
private theorem monodromy_tensor (ht : InitialTensorStatement.{u,u,w}) {A : StarFactors.{u}}
    {φ : Multiset (W × ℕ)} {Δ : Multiset (W × ℤ × ℕ)} (H : Family A φ Δ) {n' : ℕ}
    {φ' : LRep nonarchimedean (weilSubgroup A.F A.E) n'} {Δ₁ : Multiset (W × ℤ × ℕ)}
    (h1 : InitialFamilyShape A.F A.E φ' H.ρ Δ₁) (s : ℂ) :
    monodromyFactor.{u,u} A.F A.E (tensorL (associatedArtinRep A.conjugateGL) φ') s =
        initialDenominator (residueCardinality A.F A.E) H.spectrum A.b Δ₁ s :=
  (ht A.F A.E (associatedArtinRep A.conjugateGL) φ' H.τ H.ρ A.b H.first H.second H.gl).1 Δ₁ h1 s

/-- Changing `n`, `ψ₀` and `φ_{π₀}` leaves the conjugated GL factor unchanged. -/
private theorem conjugateGL_update (A : StarFactors.{u}) {n' : ℕ}
    (ψ' : ARep nonarchimedean (weilSubgroup A.F A.E) n')
    (φ' : LRep nonarchimedean (weilSubgroup A.F A.E) n') :
    ({ A with n := n', ψ₀ := ψ', φπ₀ := φ' } : StarFactors.{u}).conjugateGL = A.conjugateGL := by
  unfold StarFactors.conjugateGL
  dsimp only
  split <;> rfl

omit [DecidableEq W] in
/-- The tensor computation for factors that differ from presented ones only in `n`, `ψ₀`
and `φ_{π₀}`, with new presentations in the same Weil bases. -/
private theorem monodromy_update (ht : InitialTensorStatement.{u,u,w}) {A D : StarFactors.{u}}
    {φ : Multiset (W × ℕ)} {Δ : Multiset (W × ℤ × ℕ)} (H : Family A φ Δ) {n' : ℕ}
    {ψ' : ARep nonarchimedean (weilSubgroup A.F A.E) n'}
    {φ' : LRep nonarchimedean (weilSubgroup A.F A.E) n'}
    (hD : D = { A with n := n', ψ₀ := ψ', φπ₀ := φ' }) {Δ₁ Δ₂ : Multiset (W × ℤ × ℕ)}
    (h1 : InitialFamilyShape A.F A.E (associatedArtinRep ψ') H.ρ Δ₁)
    (h2 : InitialFamilyShape A.F A.E φ' H.ρ Δ₂) (s : ℂ) :
    monodromyFactor.{u,u} D.F D.E D.numerator s =
        initialDenominator (residueCardinality A.F A.E) H.spectrum A.b Δ₁ s ∧
      monodromyFactor.{u,u} D.F D.E D.denominator s =
        initialDenominator (residueCardinality A.F A.E) H.spectrum A.b Δ₂ s := by
  subst hD
  dsimp only [StarFactors.numerator, StarFactors.denominator]
  rw [conjugateGL_update]
  exact ⟨monodromy_tensor ht H h1 s, monodromy_tensor ht H h2 s⟩

private theorem swapRep_swapRep {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {N : ℕ} (T : ARep nonarchimedean (weilSubgroup F E) N) : swapRep (swapRep T) = T := rfl

private theorem artinLambda_diagonalA {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {N : ℕ} (A : ARep nonarchimedean (weilSubgroup F E) N) :
    artinLambda F E (associatedArtinRep (diagonalA A)) =
      artinLambda F E (associatedArtinRep (swapRep A)) := rfl

private theorem conjRep_gl (A : StarFactors.{u}) : MixedCross.conjRep A.lift A.gl = A.conjugateGL := by
  unfold MixedCross.conjRep StarFactors.conjugateGL
  cases A.lift <;> rfl

private theorem segments_scale (r : ℂ → ℂ) (P : ℤ → ℕ → ℂ → ℂ) (c : ℤ) (k l : ℕ) (s : ℂ) :
    segments (scale r P) c k l s = r s ^ (k * l) * segments P c k l s := by
  unfold segments scale
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm l k]

variable {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p)
    (q : ℝ) (Z : W → Multiset ℂ) (n : ℕ)

private theorem original_prod (s : ℂ) :
    initialNumerator q Z n φ s =
      initialNumerator q Z n (φ - removedA C.ρ C.d C.t C.m) s *
        initialString q (Z C.ρ) n C.d s ^ (C.m-1) * initialString q (Z C.ρ) n C.t s := by
  have hr : removedA C.ρ C.d C.t C.m ≤ φ :=
    removedA_le rfl (C.mem _ C.dt le_rfl C.parity)
  conv_lhs => rw [← tsub_add_cancel_of_le hr]
  simp [initialNumerator, removedA, mul_assoc]

private theorem smaller_prod (s : ℂ) :
    initialDenominator q Z n (initialStrings (base C) + mixedStrings C.ρ (C.d - 1)) s =
      initialNumerator q Z n (φ - removedA C.ρ C.d C.t C.m) s *
        initialString q (Z C.ρ) n (C.d-2) s ^ (C.m-2) *
        segments (initialBlock q (Z C.ρ) n) 0 (C.d - 1) 2 s := by
  rw [initialDenominator, Multiset.map_add, Multiset.prod_add, ← initialDenominator,
    ← initialDenominator, denominator_strings, denominator_mixed]
  simp [initialNumerator, base, Multiset.map_replicate, Multiset.prod_replicate]

private theorem ordinary_prod (Δ : Multiset (W × ℤ × ℕ)) (s : ℂ) :
    initialDenominator q Z n (extendC C Δ) s = initialDenominator q Z n Δ s *
      pair (initialBlock q (Z C.ρ) n) ((C.d : ℤ)-1) 1 s ^ (C.m-2) *
      pair (initialBlock q (Z C.ρ) n) ((C.d : ℤ)-1+((C.t-C.d)/2 : ℕ)) ((C.t-C.d)/2+1) s := by
  simp only [initialDenominator, extendC, twists, Multiset.map_add, Multiset.map_nsmul,
    Multiset.map_singleton, Multiset.prod_add, Multiset.prod_nsmul, Multiset.prod_singleton, pair]

private theorem scale_original (a b c e z : ℂ) (hz : z ≠ 0) {N K d t m : ℕ}
    (h : K + N = d * (m-1) + t) :
    e * z^N * (a * b^(m-1) * c) = e * a / z^K * (z^d * b)^(m-1) * (z^t * c) := by
  have hK : z ^ K ≠ 0 := pow_ne_zero _ hz
  have he : z ^ (d * (m-1)) * z ^ t = z ^ K * z ^ N := by rw [← pow_add, ← pow_add, h]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hK, mul_pow, ← pow_mul]
  linear_combination (-(e * a * b ^ (m - 1) * c)) * he

private theorem scale_smaller (a b c e z : ℂ) (hz : z ≠ 0) {K d l m : ℕ}
    (h : K = d * m + l) :
    e * (a * b^m * c) = e * a / z^K * (z^d * b)^m * (z^l * c) := by
  have hK : z ^ K ≠ 0 := pow_ne_zero _ hz
  have he : z ^ (d * m) * z ^ l = z ^ K := by rw [← pow_add, h]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hK, mul_pow, ← pow_mul]
  linear_combination (-(e * a * b ^ m * c)) * he

private theorem exponent_original {d t m : ℕ} (hd : 2 ≤ d) (hm : 1 < m) (ht : d ≤ t) :
    (d - 2) * m + 2 + (t - d + 2 * m - 2) = d * (m - 1) + t := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, t = d' + 2 + e := ⟨t - (d' + 2), by omega⟩
  have h1 : d' + 2 - 2 = d' := by omega
  have h2 : d' + 2 + e - (d' + 2) = e := by omega
  have h3 : e + 2 * (m' + 2) - 2 = e + 2 * m' + 2 := by omega
  have h4 : m' + 2 - 1 = m' + 1 := by omega
  rw [h1, h2, h3, h4]
  ring

private theorem exponent_smaller {d m : ℕ} (hd : 2 ≤ d) (hm : 1 < m) :
    (d - 2) * m + 2 = (d - 2) * (m - 2) + (d - 1) * 2 := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have h1 : d' + 2 - 2 = d' := by omega
  have h2 : m' + 2 - 2 = m' := by omega
  have h3 : d' + 2 - 1 = d' + 1 := by omega
  rw [h1, h2, h3]
  ring

private theorem scale_ordinary (a b c e z : ℂ) {N m : ℕ} (k : ℕ)
    (h : N = 2 * 1 * m + 2 * (k + 1)) :
    e * z^N * (a * b^m * c) = e * a * (z^(2*1) * b)^m * (z^(2*(k+1)) * c) := by
  rw [mul_pow, ← pow_mul, h, pow_add]
  ring

end MixedGamma

open MixedGamma in
theorem mixedExpansion : MixedExpansionStatement.{u,g,r,i,o,w} := by
  intro ht hw hb hs W _ X C D' hC M
  let q := residueCardinality X.D.factors.F X.D.factors.E
  let Z := M.source.spectrum
  let n := X.D.b
  let k := (C.t - C.d) / 2
  have hm : 1 < C.m := hC.2.2.1
  have hd := C.hd
  have htk : C.t = C.d + 2 * k := by
    have := C.dt
    have := C.parity
    unfold k
    omega
  have hq : 1 < q := (fieldData X.D.factors.F X.D.factors.E).one_lt_residueCardinality_real
  obtain ⟨hu, hi, h1⟩ := line_spectral M.line hw
  have hz : ∀ z ∈ Z C.ρ, z ≠ 0 := by
    intro z h he
    have := hu z h
    simp [he] at this
  have B := hb hs q (Z C.ρ) n hq hz
  obtain ⟨r, hr, he⟩ := exists_scale X.D.factors D'.factors
    (N := C.t - C.d + 2 * C.m - 2) (by omega)
  let P := initialBlock q (Z C.ρ) n
  let U := initialNumerator q Z n (X.φ₀ - removedA C.ρ C.d C.t C.m)
  -- The smaller factors, through the presentations of `ψ₀'` and `φ_{π₀'}`.
  have hnum : ∀ s, num D'.factors s = epsilon D'.factors s *
      initialDenominator q Z n (initialStrings (base C) + mixedStrings C.ρ (C.d - 1)) s := by
    intro s
    rw [num_eq M.infinitesimal,
      (monodromy_update ht M.source M.factors M.arthur M.standard s).1]
  have hden : ∀ s, den D'.factors s = epsilon D'.factors s * initialDenominator q Z n M.Δ s := by
    intro s
    rw [den_eq, (monodromy_update ht M.source M.factors M.arthur M.standard s).2]
  refine ⟨⟨q, hq, Z C.ρ, hu, hi, h1, scale r P,
    fun s => epsilon D'.factors s * U s / r s ^ ((C.d - 2) * C.m + 2),
    fun c l hl => regular_scale hr (B.regular c l hl), ?_, ?_, ?_, ?_, M.k, M.A, ?_⟩,
    rfl, HEq.rfl⟩
  · intro c l hl
    filter_upwards [B.segment c l hl] with s h
    rw [segment_scale hr]
    exact h
  · filter_upwards with s
    rw [M.source.numerator ht, he, original_prod C, string_scale, string_scale]
    dsimp only [P]
    rw [B.center, B.center]
    exact scale_original _ _ _ _ _ (hr s) (exponent_original hd hm C.dt)
  · filter_upwards with s
    rw [hnum, smaller_prod C, string_scale, segments_scale]
    dsimp only [P]
    rw [B.center]
    exact scale_smaller _ _ _ _ _ (hr s) (exponent_smaller hd hm)
  · filter_upwards with s
    rw [M.source.denominator ht, hden, he, ordinary_prod C, pair_scale, pair_scale]
    exact scale_ordinary _ _ _ _ _ k (by omega)
  · filter_upwards with s
    let T := associatedArtinRep X.D.factors.conjugateGL
    have hg : ∀ w, tensorGL (1, 1) * artinLambda X.D.factors.F X.D.factors.E
        (tensorL T (associatedArtinRep (diagonalA M.A))) w =
        artinLambda X.D.factors.F X.D.factors.E
        (tensorL T (associatedArtinRep (swapRep M.A))) w * tensorGL (1, 1) := by
      intro w
      have hu : (1 : ComplexGL _) * artinLambda X.D.factors.F X.D.factors.E T w =
          artinLambda X.D.factors.F X.D.factors.E T w * 1 := by rw [one_mul, mul_one]
      have hv : (1 : ComplexGL _) * artinLambda X.D.factors.F X.D.factors.E
          (associatedArtinRep (diagonalA M.A)) w =
          artinLambda X.D.factors.F X.D.factors.E (associatedArtinRep (swapRep M.A)) w * 1 := by
        rw [one_mul, mul_one, artinLambda_diagonalA]
      exact tensorGL_intertwine hu hv
    unfold MixedCross.ratio MixedCross.gamma
    rw [swapRep_swapRep, conjRep_gl, normalizedGamma_div (hg := hg)]
    have hdiag := (ht X.D.factors.F X.D.factors.E T (associatedArtinRep (diagonalA M.A))
      M.source.τ M.source.ρ X.D.b M.source.first M.source.second M.source.gl).2 _ M.diagonal s
    have hswap := (ht X.D.factors.F X.D.factors.E T (associatedArtinRep (swapRep M.A))
      M.source.τ M.source.ρ X.D.b M.source.first M.source.second M.source.gl).1 _ M.swap s
    rw [hdiag, hswap, denominator_mixed, string_scale, string_scale, segments_scale]
    dsimp only [P]
    rw [B.center, B.center]
    simp only [initialNumerator, Multiset.map_add, Multiset.map_singleton, Multiset.prod_add,
      Multiset.prod_singleton]
    have hp : r s ^ (C.d - 2) * r s ^ C.d = r s ^ ((C.d - 1) * 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [mul_mul_mul_comm, hp, mul_div_mul_left _ _ (pow_ne_zero _ (hr s)), mul_comm
      (initialString _ _ _ (C.d - 2) s)]
    rfl

end Langlands.Endoscopy.CoTempered
