import Langlands.Representation.NormalizedIntertwining.CocyclePrinciple
import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.RankinSelberg.LanglandsLFactor
import Langlands.Group.GL.PermutationInversionComposition
import Langlands.Representation.NormalizedIntertwining.PresentationCalculus

/-!
# The normalizing factor as a quotient of regular functions

The numerator and the denominator of MW's normalizing factor `r(σ, π, s)` are regular
functions of the parameter (Laurent polynomials in the `q^{-s_i}`). The numerator is nonzero
on a dense open set of parameters. For `r = a/b`, the presentation of `N = r⁻¹ M` multiplies
the denominator of the presentation of `M` by `a` and its numerator by `b`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Set Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

section Regular

variable (T : F.TopologicalData) {ι : Type} [Fintype ι]

theorem spectralPoint_eq_spectralParameter_residue (s : ℂ) :
    RankinSelberg.spectralPoint T.residueCardinality s =
      (LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos s :
        ℂ) := by
  simpa only [RankinSelberg.spectralPoint, Complex.ofReal_natCast] using
    (LocalFactor.spectralParameter_eq_cpow (T.residueCardinality : ℝ)
      T.residueCardinality_real_pos s).symm

theorem spectralPoint_add_residue (a b : ℂ) :
    RankinSelberg.spectralPoint T.residueCardinality (a + b) =
      RankinSelberg.spectralPoint T.residueCardinality a *
        RankinSelberg.spectralPoint T.residueCardinality b := by
  simp only [spectralPoint_eq_spectralParameter_residue, LocalFactor.spectralParameter,
    Units.val_mk0]
  rw [← Complex.exp_add]
  congr 1
  ring

variable [DecidableEq ι]

/-- The regular function `χ ↦ χ(x)` where `x` is the product of the single-coordinate
points with `ϖ^k` at `i` and `ϖ^{-k}` at `j`. The points cancel when `i = j`.
Its value at `t` is `q^{-k(t_i - t_j)}`. -/
def pairRegular (i j : ι) (k : ℤ) : RegularFunction T ι :=
  letI := T.topology
  Plancherel.unramifiedEvaluationRegular (parameterNorms T ι)
    (Pi.mulSingle i (T.uniformizerUnit ^ k) * Pi.mulSingle j (T.uniformizerUnit ^ k)⁻¹)

omit [DecidableEq ι] in
/-- The value of an evaluation regular function at `t`. -/
theorem regularEval_unramifiedEvaluationRegular (x : ι → F.Carrierˣ) (t : ι → ℂ) :
    regularEval T (letI := T.topology
      Plancherel.unramifiedEvaluationRegular (parameterNorms T ι) x) t =
      ∏ l, ((T.unramifiedCharacter (LocalFactor.spectralParameter T.residueCardinality
        T.residueCardinality_real_pos (t l)) (x l) : ℂˣ) : ℂ) := by
  let := T.topology
  change (((parameterCharacter T t) x : ℂˣ) : ℂ) = _
  change ((∏ l, T.unramifiedCharacter (LocalFactor.spectralParameter T.residueCardinality
    T.residueCardinality_real_pos (t l)) (x l) : ℂˣ) : ℂ) = _
  rw [Units.coe_prod]

theorem regularEval_pairRegular (i j : ι) (k : ℤ) (t : ι → ℂ) :
    regularEval T (pairRegular T i j k) t =
      RankinSelberg.spectralPoint T.residueCardinality (t i - t j) ^ k := by
  rw [pairRegular, regularEval_unramifiedEvaluationRegular]
  simp only [Pi.mul_apply, map_mul, Units.val_mul, Finset.prod_mul_distrib]
  have h1 : ∀ (l : ι) (a : F.Carrierˣ), ∏ r, ((T.unramifiedCharacter
      (LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos (t r))
        ((Pi.mulSingle l a : ι → F.Carrierˣ) r) : ℂˣ) : ℂ) =
      ((T.unramifiedCharacter (LocalFactor.spectralParameter T.residueCardinality
        T.residueCardinality_real_pos (t l)) a : ℂˣ) : ℂ) := by
    intro l a
    rw [Finset.prod_eq_single l
      (fun r _ hr => by rw [Pi.mulSingle_eq_of_ne hr, map_one, Units.val_one])
      (fun h => absurd (Finset.mem_univ l) h), Pi.mulSingle_eq_same]
  rw [h1, h1, map_inv, map_zpow, map_zpow, T.unramifiedCharacter_uniformizer,
    T.unramifiedCharacter_uniformizer, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, ← inv_zpow, ← mul_zpow,
    spectralPoint_eq_spectralParameter_residue]
  congr 1
  simp only [LocalFactor.spectralParameter, Units.val_mk0]
  rw [← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  ring

/-- The factor `P(q^{-(1 + t_i - t_j)})` of the normalizing numerator, as a regular
function. -/
def numeratorFactorRegular (i j : ι) (P : ℂ[X]) : RegularFunction T ι :=
  aeval (algebraMap ℂ (RegularFunction T ι)
    (RankinSelberg.spectralPoint T.residueCardinality 1) * pairRegular T i j 1) P

theorem regularEval_numeratorFactorRegular (i j : ι) (P : ℂ[X]) (t : ι → ℂ) :
    regularEval T (numeratorFactorRegular T i j P) t =
      P.eval (RankinSelberg.spectralPoint T.residueCardinality (1 + t i - t j)) := by
  rw [numeratorFactorRegular, regularEval_aeval, regularEval_mul, regularEval_algebraMap,
    regularEval_pairRegular, zpow_one, ← spectralPoint_add_residue, add_sub_assoc]

/-- The factor `P(q^{-(t_i - t_j)}) c q^{-n(t_i - t_j)}` of the normalizing denominator, as a
regular function. -/
def denominatorFactorRegular (i j : ι) (P : ℂ[X]) (e : ℂˣ × ℤ) : RegularFunction T ι :=
  aeval (pairRegular T i j 1) P * (algebraMap ℂ (RegularFunction T ι) (e.1 : ℂ) *
    pairRegular T i j e.2)

theorem regularEval_denominatorFactorRegular (i j : ι) (P : ℂ[X])
    (e : ℂˣ × ℤ) (t : ι → ℂ) :
    regularEval T (denominatorFactorRegular T i j P e) t =
      P.eval (RankinSelberg.spectralPoint T.residueCardinality (t i - t j)) *
        RankinSelberg.epsilonMonomial T.residueCardinality e.1 e.2 (t i - t j) := by
  rw [denominatorFactorRegular, regularEval_mul, regularEval_aeval, regularEval_mul,
    regularEval_algebraMap, regularEval_pairRegular, regularEval_pairRegular, zpow_one]
  rfl

end Regular

section Normalizing

variable (T : F.TopologicalData) {m : ℕ}

theorem ne_of_mem_permutationInversions {σ : Equiv.Perm (Fin m)} {ij : Fin m × Fin m}
    (h : ij ∈ permutationInversions m σ) : ij.1 ≠ ij.2 :=
  (Finset.mem_filter.1 h).2.1.ne

/-- The numerator `∏_{(i,j) ∈ inv(σ)} P_{ij}(q^{-(1 + s_i - s_j)})` of `r(σ, π, s)`, as a regular
function. -/
def normalizingNumeratorRegularOfPairFactors (σ : Equiv.Perm (Fin m)) (L : Fin m → Fin m → ℂ[X]) :
    RegularFunction T (Fin m) :=
  ∏ ij ∈ permutationInversions m σ, numeratorFactorRegular T ij.1 ij.2 (L ij.1 ij.2)

/-- The denominator of `r(σ, π, s)`, as a regular function. -/
def normalizingDenominatorRegularOfPairFactors (σ : Equiv.Perm (Fin m)) (L : Fin m → Fin m → ℂ[X])
    (e : Fin m → Fin m → ℂˣ × ℤ) : RegularFunction T (Fin m) :=
  ∏ ij ∈ permutationInversions m σ, denominatorFactorRegular T ij.1 ij.2 (L ij.1 ij.2)
    (e ij.1 ij.2)

theorem regularEval_normalizingNumeratorRegularOfPairFactors (σ : Equiv.Perm (Fin m))
    (L : Fin m → Fin m → ℂ[X]) (s : Fin m → ℂ) :
    regularEval T (normalizingNumeratorRegularOfPairFactors T σ L) s = normalizingNumerator T σ L s := by
  rw [normalizingNumeratorRegularOfPairFactors, regularEval_prod]
  exact Finset.prod_congr rfl fun ij _ => regularEval_numeratorFactorRegular T ij.1 ij.2 _ s

theorem regularEval_normalizingDenominatorRegularOfPairFactors (σ : Equiv.Perm (Fin m))
    (L : Fin m → Fin m → ℂ[X]) (e : Fin m → Fin m → ℂˣ × ℤ) (s : Fin m → ℂ) :
    regularEval T (normalizingDenominatorRegularOfPairFactors T σ L e) s =
      normalizingDenominator T σ L e s := by
  rw [normalizingDenominatorRegularOfPairFactors, regularEval_prod]
  exact Finset.prod_congr rfl fun ij _ => regularEval_denominatorFactorRegular T ij.1 ij.2 _ _ s

theorem isEntire_normalizingNumerator (σ : Equiv.Perm (Fin m)) (L : Fin m → Fin m → ℂ[X]) :
    IsEntire (normalizingNumerator T σ L) := by
  have h := isEntire_regularEval T (normalizingNumeratorRegularOfPairFactors T σ L)
  have he : regularEval T (normalizingNumeratorRegularOfPairFactors T σ L) = normalizingNumerator T σ L :=
    funext (regularEval_normalizingNumeratorRegularOfPairFactors T σ L)
  rw [he] at h
  exact h

/-- A nonzero polynomial does not vanish at some real spectral point `q^{-x}`. -/
theorem exists_eval_spectralPoint_ne_zero {P : ℂ[X]} (hP : P ≠ 0) :
    ∃ x : ℝ, P.eval (RankinSelberg.spectralPoint T.residueCardinality x) ≠ 0 := by
  obtain ⟨y, ⟨x, rfl⟩, hy⟩ := (Set.infinite_range_of_injective
    (RankinSelberg.spectralPoint_ofReal_injective T.residueCardinality_gt_one)).exists_notMem_finset
      P.roots.toFinset
  refine ⟨x, fun h0 => hy ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
  exact h0

/-- If the polynomials `L_{ij}` of the pairs of `inv(σ)` are nonzero, the normalizing numerator
does not vanish on a dense open set of parameters. -/
theorem isOpen_dense_normalizingNumerator (σ : Equiv.Perm (Fin m))
    (L : Fin m → Fin m → ℂ[X]) (hL : ∀ ij ∈ permutationInversions m σ, L ij.1 ij.2 ≠ 0) :
    IsOpen {s | normalizingNumerator T σ L s ≠ 0} ∧
      Dense {s | normalizingNumerator T σ L s ≠ 0} := by
  refine ⟨(isEntire_normalizingNumerator T σ L).isOpen_ne_zero, ?_⟩
  have hd : Dense (⋂ ij ∈ ((permutationInversions m σ : Finset (Fin m × Fin m)) :
      Set (Fin m × Fin m)), {s : Fin m → ℂ |
        regularEval T (numeratorFactorRegular T ij.1 ij.2 (L ij.1 ij.2)) s ≠ 0}) := by
    refine dense_biInter_of_isOpen (fun ij _ => (isEntire_regularEval T _).isOpen_ne_zero)
      (Finset.countable_toSet _) (fun ij hij => (isEntire_regularEval T _).dense_ne_zero ?_)
    have hne := ne_of_mem_permutationInversions hij
    obtain ⟨x, hx⟩ := exists_eval_spectralPoint_ne_zero T (hL ij hij)
    refine ⟨Pi.single ij.1 ((x : ℂ) - 1), ?_⟩
    rw [regularEval_numeratorFactorRegular, Pi.single_eq_same,
      Pi.single_eq_of_ne hne.symm]
    have h1 : (1 : ℂ) + ((x : ℂ) - 1) - 0 = x := by ring
    rw [h1]
    exact hx
  refine hd.mono fun s hs => ?_
  simp only [mem_iInter, Finset.mem_coe] at hs
  change normalizingNumerator T σ L s ≠ 0
  rw [← regularEval_normalizingNumeratorRegularOfPairFactors, normalizingNumeratorRegularOfPairFactors, regularEval_prod]
  exact Finset.prod_ne_zero_iff.2 fun ij hij => hs ij hij

end Normalizing

namespace RationalFamily

variable {T : F.TopologicalData} {ι : Type} [Fintype ι] {N : ℕ} {B B' : BlockShape N}
  {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'} {θ : (ι → ℂ) → Fin B.length → ℂ}
  {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- The family `(b / a) · P`: denominator `a · den`, numerators `b(χ_t) • num t`. -/
def rescale (P : RationalFamily π π' θ θ') (a b : RegularFunction T ι)
    (h : ∃ t, regularEval T (a * P.den) t ≠ 0) : RationalFamily π π' θ θ' where
  den := a * P.den
  den_ne_zero := h
  chartNumerator χ := b.val χ • P.chartNumerator χ
  chartNumerator_polynomial := by
    let := T.topology
    intro v
    obtain ⟨n, c, w, hc⟩ := P.chartNumerator_polynomial v
    refine ⟨n, fun l => b * c l, w, fun χ => ?_⟩
    change b.val χ.val • P.chartNumerator χ.val v = _
    rw [show P.chartNumerator χ.val v = _ from hc χ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul]
    rfl
  num t := regularEval T b t • P.num t
  chart t f := by
    rw [Representation.IntertwiningMap.smul_apply, map_smul, P.chart]
    rfl

theorem rescale_denAt (P : RationalFamily π π' θ θ') (a b : RegularFunction T ι)
    (h : ∃ t, regularEval T (a * P.den) t ≠ 0) (t : ι → ℂ) :
    (P.rescale a b h).denAt t = regularEval T a t * P.denAt t :=
  regularEval_mul (T := T) a P.den t

theorem rescale_num (P : RationalFamily π π' θ θ') (a b : RegularFunction T ι)
    (h : ∃ t, regularEval T (a * P.den) t ≠ 0) (t : ι → ℂ) :
    (P.rescale a b h).num t = regularEval T b t • P.num t :=
  rfl

end RationalFamily

section BlockPair

variable {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

theorem IsBlockPairLPolynomial.ne_zero {n t : ℕ}
    {π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {π' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)} {P : ℂ[X]}
    (h : IsBlockPairLPolynomial.{uF, uV} F ψ ν π π' P) : P ≠ 0 := by
  cases n with
  | zero => exact False.elim h
  | succ n =>
    cases t with
    | zero => exact False.elim h
    | succ t => exact RankinSelberg.IsLanglandsPairLPolynomial.ne_zero h

theorem IsBlockPairLPolynomial.unique {n t : ℕ}
    {π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {π' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)} {P P' : ℂ[X]}
    (h : IsBlockPairLPolynomial.{uF, uV} F ψ ν π π' P)
    (h' : IsBlockPairLPolynomial.{uF, uV} F ψ ν π π' P') : P = P' := by
  cases n with
  | zero => exact False.elim h
  | succ n =>
    cases t with
    | zero => exact False.elim h
    | succ t => exact RankinSelberg.IsLanglandsPairLPolynomial.unique h h'

theorem IsBlockPairEpsilonFactor.unique {n t : ℕ}
    {π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {π' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)} {e e' : ℂˣ × ℤ}
    (h : IsBlockPairEpsilonFactor.{uF, uV} F ψ ν π π' e)
    (h' : IsBlockPairEpsilonFactor.{uF, uV} F ψ ν π π' e') : e = e' := by
  cases n with
  | zero => exact False.elim h
  | succ n =>
    cases t with
    | zero => exact False.elim h
    | succ t => exact RankinSelberg.IsLanglandsPairEpsilonFactor.unique h h'

/-- Pair factors of `inv(σ)` have nonzero L-polynomials. -/
theorem IsInversionPairFactors.ne_zero {N : ℕ} {B : BlockShape N}
    {σ : Equiv.Perm (Fin B.length)} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {L : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    (h : IsInversionPairFactors.{uF, uV} F ψ ν σ π L e) :
    ∀ ij ∈ permutationInversions B.length σ, L ij.1 ij.2 ≠ 0 :=
  fun ij hij => (h ij hij).1.ne_zero

/-- The two regular scalar factors in the normalization multiply separately when lengths add. -/
theorem normalizingFactors_mul_of_length_additive {N : ℕ} {B : BlockShape N}
    {σ τ : Equiv.Perm (Fin B.length)}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {L₁ L₂ L₃ : Fin B.length → Fin B.length → ℂ[X]}
    {e₁ e₂ e₃ : Fin B.length → Fin B.length → ℂˣ × ℤ}
    (h₁ : IsInversionPairFactors.{uF, uV} F ψ ν σ π L₁ e₁)
    (h₂ : IsInversionPairFactors.{uF, uV} F ψ ν (B := permutedShape B σ) τ
      (permutedBlocks σ π) L₂ e₂)
    (h₃ : IsInversionPairFactors.{uF, uV} F ψ ν (τ * σ) π L₃ e₃)
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    (s : Fin B.length → ℂ) :
    normalizingNumerator F.canonicalTopologicalData (τ * σ) L₃ s =
      normalizingNumerator F.canonicalTopologicalData σ L₁ s *
        normalizingNumerator F.canonicalTopologicalData τ L₂ (permutedParameter σ s) ∧
    normalizingDenominator F.canonicalTopologicalData (τ * σ) L₃ e₃ s =
      normalizingDenominator F.canonicalTopologicalData σ L₁ e₁ s *
        normalizingDenominator F.canonicalTopologicalData τ L₂ e₂ (permutedParameter σ s) := by
  have hsplit := (permutationInversions_mul_of_length_additive τ σ hlen).1
  have hright : ∀ ij ∈ permutationInversions B.length σ,
      L₃ ij.1 ij.2 = L₁ ij.1 ij.2 ∧ e₃ ij.1 ij.2 = e₁ ij.1 ij.2 := by
    intro ij hij
    have h := h₃ ij (by rw [hsplit]; exact Finset.mem_union_left _ hij)
    exact ⟨h.1.unique (h₁ ij hij).1, h.2.unique (h₁ ij hij).2⟩
  have hleft : ∀ ij ∈ permutationInversions B.length τ,
      L₃ (σ.symm ij.1) (σ.symm ij.2) = L₂ ij.1 ij.2 ∧
      e₃ (σ.symm ij.1) (σ.symm ij.2) = e₂ ij.1 ij.2 := by
    intro ij hij
    have h := h₃ (permutationOnPairs σ.symm ij) (by
      rw [hsplit]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ij, hij, rfl⟩))
    exact ⟨h.1.unique (h₂ ij hij).1, h.2.unique (h₂ ij hij).2⟩
  have hprod (f : ℂ[X] → ℂˣ × ℤ → ℂ → ℂ) :
      (∏ ij ∈ permutationInversions B.length (τ * σ), f (L₃ ij.1 ij.2) (e₃ ij.1 ij.2)
        (s ij.1 - s ij.2)) =
      (∏ ij ∈ permutationInversions B.length σ, f (L₁ ij.1 ij.2) (e₁ ij.1 ij.2)
        (s ij.1 - s ij.2)) *
      (∏ ij ∈ permutationInversions B.length τ, f (L₂ ij.1 ij.2) (e₂ ij.1 ij.2)
        (s (σ.symm ij.1) - s (σ.symm ij.2))) := by
    rw [prod_permutationInversions_mul_of_length_additive τ σ hlen]
    congr 1
    · exact Finset.prod_congr rfl fun ij hij => by rw [(hright ij hij).1, (hright ij hij).2]
    · refine Finset.prod_congr rfl fun ij hij => ?_
      change f (L₃ (σ.symm ij.1) (σ.symm ij.2)) (e₃ (σ.symm ij.1) (σ.symm ij.2))
        (s (σ.symm ij.1) - s (σ.symm ij.2)) = _
      rw [(hleft ij hij).1, (hleft ij hij).2]
  exact ⟨by
    simpa only [normalizingNumerator, permutedParameter, add_sub_assoc] using!
      hprod (fun P _ z => P.eval (RankinSelberg.spectralPoint
        F.canonicalTopologicalData.residueCardinality (1 + z))),
    hprod (fun P e z => P.eval (RankinSelberg.spectralPoint
        F.canonicalTopologicalData.residueCardinality z) *
      RankinSelberg.epsilonMonomial F.canonicalTopologicalData.residueCardinality e.1 e.2 z)⟩

/-- Given the quotient `r = a/b` built from the pair factors of `inv(σ)`, multiply the
denominator of the presentation of `M(σ, π, ·)` by `a` and its numerator by `b` to
present `N(σ, π, ·) = r⁻¹ M(σ, π, ·)`. -/
theorem exists_isNormalizedPresentation_of_pairFactors {N : ℕ} {B : BlockShape N}
    {σ : Equiv.Perm (Fin B.length)} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {L : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    (hLe : IsInversionPairFactors.{uF, uV} F ψ ν σ π L e)
    {P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP₀ : IsSelfDualUnnormalizedPresentation F ψ ν σ π P₀) :
    ∃ P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation F ψ ν σ π P := by
  have hN := isOpen_dense_normalizingNumerator F.canonicalTopologicalData σ L hLe.ne_zero
  have hD := isOpen_dense_regular P₀ id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  obtain ⟨t, ht⟩ := (isOpen_dense_inter hN hD).2.nonempty
  have h : ∃ t, regularEval F.canonicalTopologicalData
      (normalizingNumeratorRegularOfPairFactors F.canonicalTopologicalData σ L * P₀.den) t ≠ 0 :=
    ⟨t, by
      rw [regularEval_mul, regularEval_normalizingNumeratorRegularOfPairFactors]
      exact mul_ne_zero ht.1 ht.2⟩
  refine ⟨P₀.rescale _ (normalizingDenominatorRegularOfPairFactors F.canonicalTopologicalData σ L e) h,
    L, e, P₀, hLe, hP₀, fun s => ?_⟩
  rw [RationalFamily.rescale_num, RationalFamily.rescale_denAt,
    regularEval_normalizingNumeratorRegularOfPairFactors, regularEval_normalizingDenominatorRegularOfPairFactors,
    smul_smul]

end BlockPair

end Langlands.NormalizedIntertwining
