import Langlands.Representation.NormalizedIntertwining.RefinementStageDescent
import Langlands.Representation.NormalizedIntertwining.SpehBlockSplitFine
import Langlands.Representation.Classification.LinkedSegmentOverlapInduction

/-!
# Splitting one block of a pair into two

Let `(π₀, π₁)` be two irreducible admissible blocks and embed `π₀` into the induced
representation `I((ρ₀, ρ₁), (x₀, x₁))` of two further blocks. Inducing in stages embeds
`I((π₀, π₁), t)` into `I((ρ₀, ρ₁, π₁), (t₀ + x₀, t₀ + x₁, t₁))`, and the operator exchanging the
two blocks of the pair is the restriction of the operator moving `π₁` in front of `ρ₀` and `ρ₁`.
If the normalizing factors agree, holomorphy of the two pair operators for `(ρ₀, π₁)` and
`(ρ₁, π₁)` gives holomorphy of the operator for `(π₀, π₁)`; symmetrically for an embedding of
the second block. This is the induction in stages of Mœglin–Waldspurger (1989), §I.6.3,
printed p. 623.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis Parabolic

universe uF uV

section StageMaps

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {B : BlockShape N} (S : BlockRefinement B)

/-- The parameter of the flattened shape whose value at the inner block `j` of `i` is
`w i j`. -/
abbrev flattenedParameter (w : ∀ i, Fin (S i).length → ℂ) : Fin (B.flatten S).length → ℂ :=
  fun k => w ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2

set_option backward.isDefEq.respectTransparency.types false in
/-- The factors of the inner inductions of the flattened twisted blocks are the twisted inner
blocks. -/
theorem orderedRefinementTensorFactors_flattened
    (δ : ∀ i, Blocks.{uF, uV} T (S i)) (w : ∀ i, Fin (S i).length → ℂ) (i : Fin B.length) :
    letI := T.topology
    orderedRefinementTensorFactors F T (B.flatten S) B S (B.flattenBlockEquiv S)
        (flatten_size_symm S)
        (twistedBlocks T (B.flatten S) (flattenedSmoothFamily F T B S δ)
          (flattenedParameter S w)) i =
      FiniteTensor.externalSmoothObject (twistedBlocks T (S i) (δ i) (w i)) := by
  let := T.topology
  let e := B.flattenBlockEquiv S
  let σ := twistedBlocks T (B.flatten S) (flattenedSmoothFamily F T B S δ)
    (flattenedParameter S w)
  let G : ∀ q : (j : Fin B.length) × Fin (S j).length,
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((S q.1).size q.2) F.Carrier) :=
    fun q => twistedBlocks T (S q.1) (δ q.1) (w q.1) q.2
  have h1 : ∀ k, HEq (σ k) (G (e.symm k)) := fun k => HEq.rfl
  have h3 : ∀ k : Fin (S i).length, HEq (G (e.symm (e ⟨i, k⟩))) (G ⟨i, k⟩) :=
    fun k => congr_arg_heq G (e.symm_apply_apply ⟨i, k⟩)
  have h2 : ∀ k : Fin (S i).length,
      HEq ((flatten_size_symm S ⟨i, k⟩).symm ▸ σ (e ⟨i, k⟩) :
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((S i).size k) F.Carrier)) (σ (e ⟨i, k⟩)) :=
    fun k => rec_heq_of_heq (C := fun x => SmoothRep.{0, uF, uV} ℂ (GeneralLinear x F.Carrier))
      _ HEq.rfl
  unfold orderedRefinementTensorFactors
  exact congrArg FiniteTensor.externalSmoothObject
    (funext fun k => eq_of_heq ((h2 k).trans ((h1 _).trans (h3 k))))

set_option backward.isDefEq.respectTransparency.types false in
/-- A representation `X` of `GL_c` is equivalent to the normalized induction from the one-block
shape of `X[0]`. -/
def oneBlockZeroTwistInducedEquiv {c : ℕ} (hc : 0 < c)
    (X : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear c F.Carrier)) :
    letI := T.topology
    X.representation.Equiv
      (T.normalizedParabolicInduced (CuspidalSupport.LeviAdmissibility.oneBlock c hc)
        (FiniteTensor.externalSmoothObject
          (twistedBlocks T (CuspidalSupport.LeviAdmissibility.oneBlock c hc) (fun _ => X)
            (fun _ => 0))).representation) :=
  letI := T.topology
  (zeroTwistEquiv T (D := CuspidalSupport.LeviAdmissibility.oneBlock c hc) (fun _ => X)
      (0 : Fin 1)).symm.trans
    (Classification.QuotientHom.oneBlockInducedEquiv c hc
      (twistedBlocks T (CuspidalSupport.LeviAdmissibility.oneBlock c hc) (fun _ => X)
        (fun _ => 0) (0 : Fin 1))).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- An injective map into the induction of twisted blocks, transported along equalities of the
shape, the blocks and the parameter. -/
def innerInducedMapCast {n : ℕ}
    (X : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier))
    {C C' : BlockShape n} (hC : C = C') {δ : Blocks.{uF, uV} T C} {δ' : Blocks.{uF, uV} T C'}
    (hδ : HEq δ δ') {x : Fin C.length → ℂ} {x' : Fin C'.length → ℂ} (hx : HEq x x')
    (g : letI := T.topology
      {g : X.representation.IntertwiningMap
        (T.normalizedParabolicInduced C
          (FiniteTensor.externalSmoothObject (twistedBlocks T C δ x)).representation) //
        Function.Injective g}) :
    letI := T.topology
    {g : X.representation.IntertwiningMap
      (T.normalizedParabolicInduced C'
        (FiniteTensor.externalSmoothObject (twistedBlocks T C' δ' x')).representation) //
      Function.Injective g} := by
  subst hC
  subst hδ
  subst hx
  exact g

variable {π : Blocks.{uF, uV} T B}

/-- Block maps into the inner inductions of twisted inner blocks. -/
abbrev InnerStageMaps (δ : ∀ i, Blocks.{uF, uV} T (S i)) (w : ∀ i, Fin (S i).length → ℂ) :=
  letI := T.topology
  ∀ i, (π i).representation.IntertwiningMap
    (T.normalizedParabolicInduced (S i)
      (FiniteTensor.externalSmoothObject (twistedBlocks T (S i) (δ i) (w i))).representation)

set_option backward.isDefEq.respectTransparency.types false in
/-- Injective block maps into the inner inductions of twisted inner blocks are fixed stage maps
of the flattened blocks. -/
def flattenedStageMaps (δ : ∀ i, Blocks.{uF, uV} T (S i)) (w : ∀ i, Fin (S i).length → ℂ)
    (b : InnerStageMaps T S (π := π) δ w) (hb : ∀ i, Function.Injective (b i)) :
    {f : FixedRefinementStageMaps T (B.flatten S) B S (B.flattenBlockEquiv S)
      (flatten_size_symm S) (J := π) (ξ := flattenedSmoothFamily F T B S δ)
      (v := flattenedParameter S w) // ∀ i, Function.Injective (f i)} := by
  let := T.topology
  let A := orderedRefinementTensorFactors F T (B.flatten S) B S (B.flattenBlockEquiv S)
    (flatten_size_symm S)
    (twistedBlocks T (B.flatten S) (flattenedSmoothFamily F T B S δ) (flattenedParameter S w))
  let M := fun (i : Fin B.length) (X : SmoothRep.{0, uF, uV} ℂ ((S i).Levi F.Carrier)) =>
    {c : (π i).representation.IntertwiningMap
      (T.normalizedParabolicInduced (S i) X.representation) // Function.Injective c}
  have hA : ∀ i, A i = FiniteTensor.externalSmoothObject (twistedBlocks T (S i) (δ i) (w i)) :=
    orderedRefinementTensorFactors_flattened T S δ w
  let c : ∀ i, M i (A i) := fun i => (congrArg (M i) (hA i)).mpr ⟨b i, hb i⟩
  exact ⟨fun i => (c i).1, fun i => (c i).2⟩

end StageMaps

section InversionProducts

open _root_.Polynomial

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData) {m : ℕ}
  {σ : Equiv.Perm (Fin m)} (L : Fin m → Fin m → ℂ[X]) (e : Fin m → Fin m → ℂˣ × ℤ)
  (s : Fin m → ℂ)

/-- The numerator of `r(σ, π, s)` when `σ` has exactly one inversion. -/
theorem normalizingNumerator_of_inversions_eq_singleton {a₀ b₀ : Fin m}
    (h : permutationInversions m σ = {(a₀, b₀)}) :
    normalizingNumerator T σ L s =
      (L a₀ b₀).eval (RankinSelberg.spectralPoint T.residueCardinality (1 + s a₀ - s b₀)) := by
  unfold normalizingNumerator
  rw [h, Finset.prod_singleton]

/-- The denominator of `r(σ, π, s)` when `σ` has exactly one inversion. -/
theorem normalizingDenominator_of_inversions_eq_singleton {a₀ b₀ : Fin m}
    (h : permutationInversions m σ = {(a₀, b₀)}) :
    normalizingDenominator T σ L e s =
      (L a₀ b₀).eval (RankinSelberg.spectralPoint T.residueCardinality (s a₀ - s b₀)) *
        RankinSelberg.epsilonMonomial T.residueCardinality (e a₀ b₀).1 (e a₀ b₀).2
          (s a₀ - s b₀) := by
  unfold normalizingDenominator
  rw [h, Finset.prod_singleton]

/-- The numerator of `r(σ, π, s)` when `σ` has exactly two inversions. -/
theorem normalizingNumerator_of_inversions_eq_pair {a₀ b₀ a₁ b₁ : Fin m}
    (h : permutationInversions m σ = {(a₀, b₀), (a₁, b₁)}) (hne : (a₀, b₀) ≠ (a₁, b₁)) :
    normalizingNumerator T σ L s =
      (L a₀ b₀).eval (RankinSelberg.spectralPoint T.residueCardinality (1 + s a₀ - s b₀)) *
        (L a₁ b₁).eval (RankinSelberg.spectralPoint T.residueCardinality (1 + s a₁ - s b₁)) := by
  unfold normalizingNumerator
  rw [h, Finset.prod_pair hne]

/-- The denominator of `r(σ, π, s)` when `σ` has exactly two inversions. -/
theorem normalizingDenominator_of_inversions_eq_pair {a₀ b₀ a₁ b₁ : Fin m}
    (h : permutationInversions m σ = {(a₀, b₀), (a₁, b₁)}) (hne : (a₀, b₀) ≠ (a₁, b₁)) :
    normalizingDenominator T σ L e s =
      (L a₀ b₀).eval (RankinSelberg.spectralPoint T.residueCardinality (s a₀ - s b₀)) *
          RankinSelberg.epsilonMonomial T.residueCardinality (e a₀ b₀).1 (e a₀ b₀).2
            (s a₀ - s b₀) *
        ((L a₁ b₁).eval (RankinSelberg.spectralPoint T.residueCardinality (s a₁ - s b₁)) *
          RankinSelberg.epsilonMonomial T.residueCardinality (e a₁ b₁).1 (e a₁ b₁).2
            (s a₁ - s b₁)) := by
  unfold normalizingDenominator
  rw [h, Finset.prod_pair hne]

end InversionProducts

section PairFactors

open _root_.Polynomial

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

/-- The pair factors of `(A₀, B₀)` split as those of `(A₁, B₁)` at `z + y₁` times those of
`(A₂, B₂)` at `z + y₂`: for all choices of the `L`-polynomials and `ε`-monomials of the three
pairs there is `c` such that for `Re z > c` the numerator `L(1 + z, A₀ × B₀)⁻¹` does not vanish,
`L(1 + z, A₀ × B₀)⁻¹ = L(1 + z + y₁, A₁ × B₁)⁻¹ L(1 + z + y₂, A₂ × B₂)⁻¹`, and the same holds for
`L(z, ·)⁻¹ ε(z, ·, ψ)`. These are the identities of normalizing factors behind the splitting of a
block in MW §I.6.3, printed p. 623. -/
def IsPairFactorSplitting {n₀ t₀ n₁ t₁ n₂ t₂ : ℕ}
    (A₀ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₀ F.Carrier))
    (B₀ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t₀ F.Carrier))
    (A₁ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₁ F.Carrier))
    (B₁ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t₁ F.Carrier))
    (A₂ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n₂ F.Carrier))
    (B₂ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t₂ F.Carrier))
    (y₁ y₂ : ℂ) : Prop :=
  ∀ (P P₁ P₂ : ℂ[X]) (ε ε₁ ε₂ : ℂˣ × ℤ),
    IsBlockPairLPolynomial.{uF, uV} F ψ ν A₀ B₀ P →
    IsBlockPairEpsilonFactor.{uF, uV} F ψ ν A₀ B₀ ε →
    IsBlockPairLPolynomial.{uF, uV} F ψ ν A₁ B₁ P₁ →
    IsBlockPairEpsilonFactor.{uF, uV} F ψ ν A₁ B₁ ε₁ →
    IsBlockPairLPolynomial.{uF, uV} F ψ ν A₂ B₂ P₂ →
    IsBlockPairEpsilonFactor.{uF, uV} F ψ ν A₂ B₂ ε₂ →
    ∃ c : ℝ, ∀ z : ℂ, c < z.re →
      P.eval (RankinSelberg.spectralPoint F.canonicalTopologicalData.residueCardinality (1 + z)) ≠ 0 ∧
      P₁.eval (RankinSelberg.spectralPoint F.canonicalTopologicalData.residueCardinality (1 + (z + y₁))) *
          P₂.eval (RankinSelberg.spectralPoint F.canonicalTopologicalData.residueCardinality (1 + (z + y₂))) =
        P.eval (RankinSelberg.spectralPoint F.canonicalTopologicalData.residueCardinality (1 + z)) ∧
      P₁.eval (RankinSelberg.spectralPoint F.canonicalTopologicalData.residueCardinality (z + y₁)) *
            RankinSelberg.epsilonMonomial F.canonicalTopologicalData.residueCardinality ε₁.1 ε₁.2 (z + y₁) *
          (P₂.eval (RankinSelberg.spectralPoint F.canonicalTopologicalData.residueCardinality (z + y₂)) *
            RankinSelberg.epsilonMonomial F.canonicalTopologicalData.residueCardinality ε₂.1 ε₂.2 (z + y₂)) =
        P.eval (RankinSelberg.spectralPoint F.canonicalTopologicalData.residueCardinality z) * RankinSelberg.epsilonMonomial F.canonicalTopologicalData.residueCardinality ε.1 ε.2 z

end PairFactors

section LeftSplit

open Shahidi _root_.Polynomial

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {a b c : ℕ} {ha : 0 < a} {hb : 0 < b} {hc : 0 < c}

local notation "T" => F.canonicalTopologicalData
local notation "D₁" => twoBlocks (a + b) c (Nat.add_pos_left ha b) hc
local notation "R₁" => rightRefinement a b c ha hb hc

variable (a b c ha hb hc) in
/-- The inner blocks `(ρ₀, ρ₁)` and `π₁` of the bracketing `(ab)c`. -/
abbrev firstSplitBlocks (π : Blocks.{uF, max uF uV} T D₁)
    (ρ : Blocks.{uF, max uF uV} T (twoBlocks a b ha hb)) :
    ∀ g, Blocks.{uF, max uF uV} T (R₁ g) :=
  Fin.cases (motive := fun g => Blocks.{uF, max uF uV} T (R₁ g)) ρ
    (Fin.cases (motive := fun g : Fin 1 => Blocks.{uF, max uF uV} T (R₁ g.succ))
      (fun _ => π 1) finZeroElim)

variable (a b c ha hb hc) in
/-- The inner parameters `(x₀, x₁)` and `0` of the bracketing `(ab)c`. -/
abbrev firstSplitParameter (x : Fin 2 → ℂ) : ∀ g, Fin (R₁ g).length → ℂ :=
  Fin.cases (motive := fun g => Fin (R₁ g).length → ℂ) x
    (Fin.cases (motive := fun g : Fin 1 => Fin (R₁ g.succ).length → ℂ) (fun _ => 0)
      finZeroElim)

/-- The inversions of `(0 1)(1 2)` are `(0, 2)` and `(1, 2)`. -/
theorem permutationInversions_pairPastLast :
    permutationInversions 3 (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) =
      {((0 : Fin 3), (2 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} := by
  decide

/-- The only inversion of `(0 1)` on two blocks is `(0, 1)`. -/
theorem permutationInversions_swap_zero_one' :
    permutationInversions 2 (Equiv.swap (0 : Fin 2) 1) = {((0 : Fin 2), (1 : Fin 2))} := by
  decide

variable (a b c ha hb hc) in
/-- The shifted parameters of the bracketing `(ab)c` map a convergence chamber of `(0 1)` into
every given convergence chamber of `(0 1)(1 2)`. -/
theorem firstSplit_chamber (x : Fin 2 → ℂ) (b' : ℝ) :
    ∃ c' : ℝ, ∀ t ∈ convergenceChamber (Equiv.swap (0 : Fin 2) 1) c',
      affineExponents (flattenOuter R₁)
          (flattenedParameter R₁ (firstSplitParameter a b c ha hb hc x)) t ∈
        convergenceChamber (refinedPermutation D₁ R₁ (Equiv.swap (0 : Fin 2) 1)) b' := by
  refine ⟨b' + |(x 0).re| + |(x 1).re|, fun t ht => ?_⟩
  have h01 : b' + |(x 0).re| + |(x 1).re| < (t 0 - t 1).re :=
    ht ((0 : Fin 2), (1 : Fin 2)) (by
      rw [permutationInversions_swap_zero_one']
      exact Finset.mem_singleton_self _)
  rw [refinedPermutation_pairPastLast]
  intro ij hij
  change ij ∈ permutationInversions 3 (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) at hij
  rw [permutationInversions_pairPastLast] at hij
  simp only [Complex.sub_re] at h01
  have hx0 := neg_abs_le (x 0).re
  have hx1 := neg_abs_le (x 1).re
  have ha0 := abs_nonneg (x 0).re
  have ha1 := abs_nonneg (x 1).re
  rcases Finset.mem_insert.mp hij with rfl | hij
  · change b' < (t 0 + x 0 - (t 1 + 0)).re
    simp only [Complex.sub_re, Complex.add_re, Complex.zero_re]
    linarith
  · obtain rfl : ij = ((1 : Fin 3), (2 : Fin 3)) := Finset.mem_singleton.mp hij
    change b' < (t 0 + x 1 - (t 1 + 0)).re
    simp only [Complex.sub_re, Complex.add_re, Complex.zero_re]
    linarith

variable (a b c ha hb hc) in
/-- The normalizing factors of `((0 1), π, t)` and of `((0 1)(1 2), (ρ₀, ρ₁, π₁), u t)`,
`u t = (t₀ + x₀, t₀ + x₁, t₁)`, agree on a convergence chamber when the pair factors split. -/
theorem firstSplit_factors (π : Blocks.{uF, max uF uV} T D₁)
    (ρ : Blocks.{uF, max uF uV} T (twoBlocks a b ha hb)) (x : Fin 2 → ℂ)
    (hfac : IsPairFactorSplitting.{uF, uV} F ψ ν (π 0) (contragredientBlock π 1)
      (ρ 0) (contragredientBlock π 1) (ρ 1) (contragredientBlock π 1) (x 0) (x 1))
    (L : Fin (D₁).length → Fin (D₁).length → ℂ[X])
    (e : Fin (D₁).length → Fin (D₁).length → ℂˣ × ℤ)
    (Lf : Fin ((D₁).flatten R₁).length → Fin ((D₁).flatten R₁).length → ℂ[X])
    (ef : Fin ((D₁).flatten R₁).length → Fin ((D₁).flatten R₁).length → ℂˣ × ℤ)
    (hLe : IsInversionPairFactors F ψ ν (Equiv.swap (0 : Fin 2) 1) π L e)
    (hLf : IsInversionPairFactors F ψ ν (refinedPermutation D₁ R₁ (Equiv.swap (0 : Fin 2) 1))
      (flattenedSmoothFamily F T D₁ R₁ (firstSplitBlocks a b c ha hb hc π ρ)) Lf ef) :
    ∃ c' : ℝ, ∀ t ∈ convergenceChamber (Equiv.swap (0 : Fin 2) 1) c',
      normalizingNumerator T (Equiv.swap (0 : Fin 2) 1) L t ≠ 0 ∧
      normalizingNumerator T (refinedPermutation D₁ R₁ (Equiv.swap (0 : Fin 2) 1)) Lf
          (affineExponents (flattenOuter R₁)
            (flattenedParameter R₁ (firstSplitParameter a b c ha hb hc x)) t) =
        normalizingNumerator T (Equiv.swap (0 : Fin 2) 1) L t ∧
      normalizingDenominator T (refinedPermutation D₁ R₁ (Equiv.swap (0 : Fin 2) 1)) Lf ef
          (affineExponents (flattenOuter R₁)
            (flattenedParameter R₁ (firstSplitParameter a b c ha hb hc x)) t) =
        normalizingDenominator T (Equiv.swap (0 : Fin 2) 1) L e t := by
  have hτ : permutationInversions ((D₁).flatten R₁).length
      (refinedPermutation D₁ R₁ (Equiv.swap (0 : Fin 2) 1)) =
        {((0 : Fin 3), (2 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} := by
    rw [refinedPermutation_pairPastLast]
    exact permutationInversions_pairPastLast
  have hσ : permutationInversions 2 (Equiv.swap (0 : Fin 2) 1) = {((0 : Fin 2), (1 : Fin 2))} :=
    permutationInversions_swap_zero_one'
  obtain ⟨hP, hε⟩ := hLe ((0 : Fin 2), (1 : Fin 2)) (by
    rw [hσ]
    exact Finset.mem_singleton_self _)
  obtain ⟨hP₀, hε₀⟩ := hLf ((0 : Fin 3), (2 : Fin 3)) (by
    rw [hτ]
    exact Finset.mem_insert_self _ _)
  obtain ⟨hP₁, hε₁⟩ := hLf ((1 : Fin 3), (2 : Fin 3)) (by
    rw [hτ]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨c', hc'⟩ := hfac _ _ _ _ _ _ hP hε hP₀ hε₀ hP₁ hε₁
  refine ⟨c', fun t ht => ?_⟩
  have h01 : c' < (t 0 - t 1).re := ht ((0 : Fin 2), (1 : Fin 2)) (by
    rw [hσ]
    exact Finset.mem_singleton_self _)
  obtain ⟨hne, hnum, hden⟩ := hc' (t 0 - t 1) h01
  have hne' : ((0 : Fin 3), (2 : Fin 3)) ≠ ((1 : Fin 3), (2 : Fin 3)) := by decide
  rw [normalizingNumerator_of_inversions_eq_singleton T L t hσ,
    normalizingDenominator_of_inversions_eq_singleton T L e t hσ,
    normalizingNumerator_of_inversions_eq_pair T Lf _ hτ hne',
    normalizingDenominator_of_inversions_eq_pair T Lf ef _ hτ hne']
  have e₀ : t 0 + x 0 - (t 1 + 0) = t 0 - t 1 + x 0 := by ring
  have e₁ : t 0 + x 1 - (t 1 + 0) = t 0 - t 1 + x 1 := by ring
  have e₀' : 1 + (t 0 + x 0) - (t 1 + 0) = 1 + (t 0 - t 1 + x 0) := by ring
  have e₁' : 1 + (t 0 + x 1) - (t 1 + 0) = 1 + (t 0 - t 1 + x 1) := by ring
  have e' : 1 + t 0 - t 1 = 1 + (t 0 - t 1) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e']
    exact hne
  · change (Lf (0 : Fin 3) (2 : Fin 3)).eval (RankinSelberg.spectralPoint _
          (1 + (t 0 + x 0) - (t 1 + 0))) *
        (Lf (1 : Fin 3) (2 : Fin 3)).eval (RankinSelberg.spectralPoint _
          (1 + (t 0 + x 1) - (t 1 + 0))) = _
    rw [e₀', e₁', e']
    exact hnum
  · change (Lf (0 : Fin 3) (2 : Fin 3)).eval (RankinSelberg.spectralPoint _
          (t 0 + x 0 - (t 1 + 0))) *
          RankinSelberg.epsilonMonomial _ (ef (0 : Fin 3) (2 : Fin 3)).1
            (ef (0 : Fin 3) (2 : Fin 3)).2 (t 0 + x 0 - (t 1 + 0)) *
        ((Lf (1 : Fin 3) (2 : Fin 3)).eval (RankinSelberg.spectralPoint _
          (t 0 + x 1 - (t 1 + 0))) *
          RankinSelberg.epsilonMonomial _ (ef (1 : Fin 3) (2 : Fin 3)).1
            (ef (1 : Fin 3) (2 : Fin 3)).2 (t 0 + x 1 - (t 1 + 0))) = _
    rw [e₀, e₁]
    exact hden

variable (a b c ha hb hc) in
set_option maxHeartbeats 1000000 in
/-- Holomorphy of the refined operator for the bracketing `(ab)c`: `N((0 1)(1 2), (ρ₀, ρ₁, π₁), ·)`
is holomorphic at `(s₀ + x₀, s₀ + x₁, s₁)` when `N((0 1), (ρ₀, π₁), ·)` is holomorphic at
`(s₀ + x₀, s₁)` and `N((0 1), (ρ₁, π₁), ·)` at `(s₀ + x₁, s₁)`. -/
theorem firstSplit_refinedHolomorphy (π : Blocks.{uF, max uF uV} T D₁)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (ρ : Blocks.{uF, max uF uV} T (twoBlocks a b ha hb))
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible)
    (x : Fin 2 → ℂ)
    (J₁ : Blocks.{uF, max uF uV} T (twoBlocks a c ha hc)) (hJ₁0 : J₁ 0 = ρ 0)
    (hJ₁1 : J₁ 1 = π 1)
    (J₂ : Blocks.{uF, max uF uV} T (twoBlocks b c hb hc)) (hJ₂0 : J₂ 0 = ρ 1)
    (hJ₂1 : J₂ 1 = π 1) (s : Fin 2 → ℂ)
    (h₁ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₁ ![s 0 + x 0, s 1])
    (h₂ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₂ ![s 0 + x 1, s 1]) :
    IsNormalizedHolomorphicAt.{uF, uV} F ψ ν
      (refinedPermutation D₁ R₁ (Equiv.swap (0 : Fin 2) 1))
      (flattenedSmoothFamily F T D₁ R₁ (firstSplitBlocks a b c ha hb hc π ρ))
      (affineExponents (flattenOuter R₁)
        (flattenedParameter R₁ (firstSplitParameter a b c ha hb hc x)) s) := by
  have h3 : a + (b + c) = a + b + c := (Nat.add_assoc a b c).symm
  let ρ3 : Blocks.{uF, max uF uV} T (threeBlocksOf a b c ha hb hc h3) :=
    Fin.cases (motive := fun i => letI := F.canonicalTopologicalData.topology
        SmoothRep.{0, uF, max uF uV} ℂ
          (GeneralLinear ((threeBlocksOf a b c ha hb hc h3).size i) F.Carrier))
      (ρ 0) (Fin.cases (ρ 1) (Fin.cases (π 1) finZeroElim))
  have hρ3 : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ3 i).representation ∧ (ρ3 i).IsAdmissible := by
    intro i
    fin_cases i
    · exact hρ 0
    · exact hρ 1
    · exact hπ 1
  have hmove := isNormalizedHolomorphicAt_moveLastToFront (ψ := ψ) (ν := ν) ρ3 hρ3
    J₁ hJ₁0 hJ₁1 J₂ hJ₂0 hJ₂1 ![s 0 + x 0, s 0 + x 1, s 1] h₁ h₂
  have hB : HEq (threeBlocksOf a b c ha hb hc h3) ((D₁).flatten R₁) :=
    blockShape_heq_of_size rfl rfl (fun i => by fin_cases i <;> rfl)
  refine (isNormalizedHolomorphicAt_congr rfl hB ?_ ?_ ?_).mp hmove
  · refine blocks_heq_of_shape_heq T rfl hB rfl ρ3
      (flattenedSmoothFamily F T D₁ R₁ (firstSplitBlocks a b c ha hb hc π ρ)) ?_
    intro i
    fin_cases i <;> exact HEq.rfl
  · refine heq_parameter_of_eq rfl _ _ (fun i => ?_)
    fin_cases i
    · rfl
    · rfl
    · exact add_zero _
  · exact heq_perm_of_val rfl _ _ (fun i => by fin_cases i <;> rfl)

variable (a b c ha hb hc) in
set_option backward.isDefEq.respectTransparency.types false in
/-- Injective maps from `π_i` into the inner induction of the bracketing `(ab)c`. -/
def FirstSplitStageMap (π : Blocks.{uF, max uF uV} T D₁)
    (ρ : Blocks.{uF, max uF uV} T (twoBlocks a b ha hb)) (x : Fin 2 → ℂ) (i : Fin 2) :=
  letI := F.canonicalTopologicalData.topology
  {g : (π i).representation.IntertwiningMap
      (F.canonicalTopologicalData.normalizedParabolicInduced (R₁ i)
        (FiniteTensor.externalSmoothObject (twistedBlocks T (R₁ i)
          (firstSplitBlocks a b c ha hb hc π ρ i)
          (firstSplitParameter a b c ha hb hc x i))).representation) //
      Function.Injective g}

variable (a b c ha hb hc) in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The injective block maps `π₀ → I((ρ₀, ρ₁), x)` and `π₁ ≅ I(π₁[0])` into the inner
inductions of the bracketing `(ab)c`. -/
def firstSplitStageMaps (π : Blocks.{uF, max uF uV} T D₁)
    (ρ : Blocks.{uF, max uF uV} T (twoBlocks a b ha hb)) (x : Fin 2 → ℂ)
    (f₀ : letI := F.canonicalTopologicalData.topology
      (π 0).representation.IntertwiningMap
        (F.canonicalTopologicalData.normalizedParabolicInduced (twoBlocks a b ha hb)
          (FiniteTensor.externalSmoothObject
            (twistedBlocks T (twoBlocks a b ha hb) ρ x)).representation))
    (hf₀ : Function.Injective f₀) :
    {f : InnerStageMaps T R₁ (π := π) (firstSplitBlocks a b c ha hb hc π ρ)
      (firstSplitParameter a b c ha hb hc x) // ∀ i, Function.Injective (f i)} := by
  let := F.canonicalTopologicalData.topology
  let M := FirstSplitStageMap a b c ha hb hc π ρ x
  let E₁ := oneBlockZeroTwistInducedEquiv T hc (π (1 : Fin 2))
  let m₀ : M 0 := innerInducedMapCast T (π (0 : Fin 2)) (C := twoBlocks a b ha hb) (C' := R₁ (0 : Fin 2)) rfl
    HEq.rfl HEq.rfl ⟨f₀, hf₀⟩
  let g₁ : {g : (π (1 : Fin 2)).representation.IntertwiningMap
      (F.canonicalTopologicalData.normalizedParabolicInduced
        (CuspidalSupport.LeviAdmissibility.oneBlock c hc)
        (FiniteTensor.externalSmoothObject
          (twistedBlocks T (CuspidalSupport.LeviAdmissibility.oneBlock c hc) (fun _ => π 1)
            (fun _ => 0))).representation) // Function.Injective g} :=
    ⟨E₁.toIntertwiningMap, fun u v huv => E₁.injective huv⟩
  have hR1 : CuspidalSupport.LeviAdmissibility.oneBlock c hc = R₁ (1 : Fin 2) := rfl
  have hδ1 : HEq (fun _ => π 1 : Blocks.{uF, max uF uV} T
      (CuspidalSupport.LeviAdmissibility.oneBlock c hc)) (firstSplitBlocks a b c ha hb hc π ρ (1 : Fin 2)) :=
    HEq.rfl
  have hx1 : HEq (fun _ => 0 : Fin (CuspidalSupport.LeviAdmissibility.oneBlock c hc).length → ℂ)
      (firstSplitParameter a b c ha hb hc x (1 : Fin 2)) := HEq.rfl
  let m₁ : M 1 := innerInducedMapCast T (π (1 : Fin 2)) hR1 hδ1 hx1 g₁
  let bmap : ∀ i, M i := fun i => Fin.cases (motive := M) m₀ (fun j => Fin.cases (motive := fun k : Fin 1 => M k.succ) m₁ finZeroElim j) i
  exact ⟨fun i => (bmap i).1, fun i => (bmap i).2⟩

variable (a b c ha hb hc) in
set_option backward.isDefEq.respectTransparency.types false in
/-- Splitting the first block, MW §I.6.3, printed p. 623. Let `π₀` embed into
`I((ρ₀, ρ₁), x)`. If the pair factors of `(π₀, π₁)` split as those of `(ρ₀, π₁)` and `(ρ₁, π₁)`
shifted by `x₀` and `x₁`, `N((0 1), (ρ₀, π₁), ·)` is holomorphic at `(s₀ + x₀, s₁)` and
`N((0 1), (ρ₁, π₁), ·)` at `(s₀ + x₁, s₁)`, then `N((0 1), π, ·)` is holomorphic at `s`. -/
theorem isNormalizedHolomorphicAt_of_firstBlockEmbedding (π : Blocks.{uF, max uF uV} T D₁)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (ρ : Blocks.{uF, max uF uV} T (twoBlocks a b ha hb))
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible)
    (x : Fin 2 → ℂ)
    (f₀ : letI := F.canonicalTopologicalData.topology
      (π 0).representation.IntertwiningMap
        (F.canonicalTopologicalData.normalizedParabolicInduced (twoBlocks a b ha hb)
          (FiniteTensor.externalSmoothObject
            (twistedBlocks T (twoBlocks a b ha hb) ρ x)).representation))
    (hf₀ : Function.Injective f₀)
    (hfac : IsPairFactorSplitting.{uF, uV} F ψ ν (π 0) (contragredientBlock π 1)
      (ρ 0) (contragredientBlock π 1) (ρ 1) (contragredientBlock π 1) (x 0) (x 1))
    (J₁ : Blocks.{uF, max uF uV} T (twoBlocks a c ha hc)) (hJ₁0 : J₁ 0 = ρ 0)
    (hJ₁1 : J₁ 1 = π 1)
    (J₂ : Blocks.{uF, max uF uV} T (twoBlocks b c hb hc)) (hJ₂0 : J₂ 0 = ρ 1)
    (hJ₂1 : J₂ 1 = π 1) (s : Fin 2 → ℂ)
    (h₁ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₁ ![s 0 + x 0, s 1])
    (h₂ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₂ ![s 0 + x 1, s 1]) :
    IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) π s := by
  let b₀ := firstSplitStageMaps.{uF, uV} a b c ha hb hc π ρ x f₀ hf₀
  let fs := flattenedStageMaps.{uF, max uF uV} T R₁ (π := π)
    (firstSplitBlocks.{uF, uV} a b c ha hb hc π ρ) (firstSplitParameter a b c ha hb hc x)
    b₀.1 b₀.2
  exact normalizedHolomorphicAt_of_fixedRefinementStageMaps.{uF, uV} R₁ hπ
    (flattenedParameter R₁ (firstSplitParameter a b c ha hb hc x)) fs.1 fs.2
    (firstSplit_chamber a b c ha hb hc x)
    (firstSplit_factors.{uF, uV} a b c ha hb hc π ρ x hfac)
    (firstSplit_refinedHolomorphy.{uF, uV} a b c ha hb hc π hπ ρ hρ x J₁ hJ₁0 hJ₁1 J₂ hJ₂0 hJ₂1 s h₁ h₂)

end LeftSplit

section RightSplit

open Shahidi _root_.Polynomial

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {a b c : ℕ} {ha : 0 < a} {hb : 0 < b} {hc : 0 < c}

local notation "T" => F.canonicalTopologicalData
local notation "D₂" => twoBlocks a (b + c) ha (Nat.add_pos_left hb c)
local notation "R₂" => leftRefinement a b c ha hb hc

variable (a b c ha hb hc) in
/-- The inner blocks `π₀` and `(ρ₀, ρ₁)` of the bracketing `a(bc)`. -/
abbrev secondSplitBlocks (π : Blocks.{uF, max uF uV} T D₂)
    (ρ : Blocks.{uF, max uF uV} T (twoBlocks b c hb hc)) :
    ∀ g, Blocks.{uF, max uF uV} T (R₂ g) :=
  Fin.cases (motive := fun g => Blocks.{uF, max uF uV} T (R₂ g)) (fun _ => π 0)
    (Fin.cases (motive := fun g : Fin 1 => Blocks.{uF, max uF uV} T (R₂ g.succ)) ρ finZeroElim)

variable (a b c ha hb hc) in
/-- The inner parameters `0` and `(x₀, x₁)` of the bracketing `a(bc)`. -/
abbrev secondSplitParameter (x : Fin 2 → ℂ) : ∀ g, Fin (R₂ g).length → ℂ :=
  Fin.cases (motive := fun g => Fin (R₂ g).length → ℂ) (fun _ => 0)
    (Fin.cases (motive := fun g : Fin 1 => Fin (R₂ g.succ).length → ℂ) x finZeroElim)

/-- The inversions of `(1 2)(0 1)` are `(0, 1)` and `(0, 2)`. -/
theorem permutationInversions_firstPastPair :
    permutationInversions 3 (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) =
      {((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3))} := by
  decide

variable (a b c ha hb hc) in
/-- The shifted parameters of the bracketing `a(bc)` map a convergence chamber of `(0 1)` into
every given convergence chamber of `(1 2)(0 1)`. -/
theorem secondSplit_chamber (x : Fin 2 → ℂ) (b' : ℝ) :
    ∃ c' : ℝ, ∀ t ∈ convergenceChamber (Equiv.swap (0 : Fin 2) 1) c',
      affineExponents (flattenOuter R₂)
          (flattenedParameter R₂ (secondSplitParameter a b c ha hb hc x)) t ∈
        convergenceChamber (refinedPermutation D₂ R₂ (Equiv.swap (0 : Fin 2) 1)) b' := by
  refine ⟨b' + |(x 0).re| + |(x 1).re|, fun t ht => ?_⟩
  have h01 : b' + |(x 0).re| + |(x 1).re| < (t 0 - t 1).re :=
    ht ((0 : Fin 2), (1 : Fin 2)) (by
      rw [permutationInversions_swap_zero_one']
      exact Finset.mem_singleton_self _)
  rw [refinedPermutation_firstPastPair]
  intro ij hij
  change ij ∈ permutationInversions 3 (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) at hij
  rw [permutationInversions_firstPastPair] at hij
  simp only [Complex.sub_re] at h01
  have hx0 := le_abs_self (x 0).re
  have hx1 := le_abs_self (x 1).re
  have ha0 := abs_nonneg (x 0).re
  have ha1 := abs_nonneg (x 1).re
  rcases Finset.mem_insert.mp hij with rfl | hij
  · change b' < (t 0 + 0 - (t 1 + x 0)).re
    simp only [Complex.sub_re, Complex.add_re, Complex.zero_re]
    linarith
  · obtain rfl : ij = ((0 : Fin 3), (2 : Fin 3)) := Finset.mem_singleton.mp hij
    change b' < (t 0 + 0 - (t 1 + x 1)).re
    simp only [Complex.sub_re, Complex.add_re, Complex.zero_re]
    linarith

variable (a b c ha hb hc) in
/-- The normalizing factors of `((0 1), π, t)` and of `((1 2)(0 1), (π₀, ρ₀, ρ₁), u t)`,
`u t = (t₀, t₁ + x₀, t₁ + x₁)`, agree on a convergence chamber when the pair factors split. -/
theorem secondSplit_factors (π : Blocks.{uF, max uF uV} T D₂)
    (ρ : Blocks.{uF, max uF uV} T (twoBlocks b c hb hc)) (x : Fin 2 → ℂ)
    (hfac : IsPairFactorSplitting.{uF, uV} F ψ ν (π 0) (contragredientBlock π 1)
      (π 0) (contragredientBlock ρ 0) (π 0) (contragredientBlock ρ 1) (-x 0) (-x 1))
    (L : Fin (D₂).length → Fin (D₂).length → ℂ[X])
    (e : Fin (D₂).length → Fin (D₂).length → ℂˣ × ℤ)
    (Lf : Fin ((D₂).flatten R₂).length → Fin ((D₂).flatten R₂).length → ℂ[X])
    (ef : Fin ((D₂).flatten R₂).length → Fin ((D₂).flatten R₂).length → ℂˣ × ℤ)
    (hLe : IsInversionPairFactors F ψ ν (Equiv.swap (0 : Fin 2) 1) π L e)
    (hLf : IsInversionPairFactors F ψ ν (refinedPermutation D₂ R₂ (Equiv.swap (0 : Fin 2) 1))
      (flattenedSmoothFamily F T D₂ R₂ (secondSplitBlocks a b c ha hb hc π ρ)) Lf ef) :
    ∃ c' : ℝ, ∀ t ∈ convergenceChamber (Equiv.swap (0 : Fin 2) 1) c',
      normalizingNumerator T (Equiv.swap (0 : Fin 2) 1) L t ≠ 0 ∧
      normalizingNumerator T (refinedPermutation D₂ R₂ (Equiv.swap (0 : Fin 2) 1)) Lf
          (affineExponents (flattenOuter R₂)
            (flattenedParameter R₂ (secondSplitParameter a b c ha hb hc x)) t) =
        normalizingNumerator T (Equiv.swap (0 : Fin 2) 1) L t ∧
      normalizingDenominator T (refinedPermutation D₂ R₂ (Equiv.swap (0 : Fin 2) 1)) Lf ef
          (affineExponents (flattenOuter R₂)
            (flattenedParameter R₂ (secondSplitParameter a b c ha hb hc x)) t) =
        normalizingDenominator T (Equiv.swap (0 : Fin 2) 1) L e t := by
  have hτ : permutationInversions ((D₂).flatten R₂).length
      (refinedPermutation D₂ R₂ (Equiv.swap (0 : Fin 2) 1)) =
        {((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3))} := by
    rw [refinedPermutation_firstPastPair]
    exact permutationInversions_firstPastPair
  have hσ : permutationInversions 2 (Equiv.swap (0 : Fin 2) 1) = {((0 : Fin 2), (1 : Fin 2))} :=
    permutationInversions_swap_zero_one'
  obtain ⟨hP, hε⟩ := hLe ((0 : Fin 2), (1 : Fin 2)) (by
    rw [hσ]
    exact Finset.mem_singleton_self _)
  obtain ⟨hP₀, hε₀⟩ := hLf ((0 : Fin 3), (1 : Fin 3)) (by
    rw [hτ]
    exact Finset.mem_insert_self _ _)
  obtain ⟨hP₁, hε₁⟩ := hLf ((0 : Fin 3), (2 : Fin 3)) (by
    rw [hτ]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨c', hc'⟩ := hfac _ _ _ _ _ _ hP hε hP₀ hε₀ hP₁ hε₁
  refine ⟨c', fun t ht => ?_⟩
  have h01 : c' < (t 0 - t 1).re := ht ((0 : Fin 2), (1 : Fin 2)) (by
    rw [hσ]
    exact Finset.mem_singleton_self _)
  obtain ⟨hne, hnum, hden⟩ := hc' (t 0 - t 1) h01
  have hne' : ((0 : Fin 3), (1 : Fin 3)) ≠ ((0 : Fin 3), (2 : Fin 3)) := by decide
  rw [normalizingNumerator_of_inversions_eq_singleton T L t hσ,
    normalizingDenominator_of_inversions_eq_singleton T L e t hσ,
    normalizingNumerator_of_inversions_eq_pair T Lf _ hτ hne',
    normalizingDenominator_of_inversions_eq_pair T Lf ef _ hτ hne']
  have e₀ : t 0 + 0 - (t 1 + x 0) = t 0 - t 1 + -x 0 := by ring
  have e₁ : t 0 + 0 - (t 1 + x 1) = t 0 - t 1 + -x 1 := by ring
  have e₀' : 1 + (t 0 + 0) - (t 1 + x 0) = 1 + (t 0 - t 1 + -x 0) := by ring
  have e₁' : 1 + (t 0 + 0) - (t 1 + x 1) = 1 + (t 0 - t 1 + -x 1) := by ring
  have e' : 1 + t 0 - t 1 = 1 + (t 0 - t 1) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e']
    exact hne
  · change (Lf (0 : Fin 3) (1 : Fin 3)).eval (RankinSelberg.spectralPoint _
          (1 + (t 0 + 0) - (t 1 + x 0))) *
        (Lf (0 : Fin 3) (2 : Fin 3)).eval (RankinSelberg.spectralPoint _
          (1 + (t 0 + 0) - (t 1 + x 1))) = _
    rw [e₀', e₁', e']
    exact hnum
  · change (Lf (0 : Fin 3) (1 : Fin 3)).eval (RankinSelberg.spectralPoint _
          (t 0 + 0 - (t 1 + x 0))) *
          RankinSelberg.epsilonMonomial _ (ef (0 : Fin 3) (1 : Fin 3)).1
            (ef (0 : Fin 3) (1 : Fin 3)).2 (t 0 + 0 - (t 1 + x 0)) *
        ((Lf (0 : Fin 3) (2 : Fin 3)).eval (RankinSelberg.spectralPoint _
          (t 0 + 0 - (t 1 + x 1))) *
          RankinSelberg.epsilonMonomial _ (ef (0 : Fin 3) (2 : Fin 3)).1
            (ef (0 : Fin 3) (2 : Fin 3)).2 (t 0 + 0 - (t 1 + x 1))) = _
    rw [e₀, e₁]
    exact hden

variable (a b c ha hb hc) in
set_option maxHeartbeats 1000000 in
/-- Holomorphy of the refined operator for the bracketing `a(bc)`: `N((1 2)(0 1), (π₀, ρ₀, ρ₁), ·)`
is holomorphic at `(s₀, s₁ + x₀, s₁ + x₁)` when `N((0 1), (π₀, ρ₀), ·)` is holomorphic at
`(s₀, s₁ + x₀)` and `N((0 1), (π₀, ρ₁), ·)` at `(s₀, s₁ + x₁)`. -/
theorem secondSplit_refinedHolomorphy (π : Blocks.{uF, max uF uV} T D₂)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (ρ : Blocks.{uF, max uF uV} T (twoBlocks b c hb hc))
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible)
    (x : Fin 2 → ℂ)
    (J₁ : Blocks.{uF, max uF uV} T (twoBlocks a b ha hb)) (hJ₁0 : J₁ 0 = π 0)
    (hJ₁1 : J₁ 1 = ρ 0)
    (J₂ : Blocks.{uF, max uF uV} T (twoBlocks a c ha hc)) (hJ₂0 : J₂ 0 = π 0)
    (hJ₂1 : J₂ 1 = ρ 1) (s : Fin 2 → ℂ)
    (h₁ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₁ ![s 0, s 1 + x 0])
    (h₂ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₂ ![s 0, s 1 + x 1]) :
    IsNormalizedHolomorphicAt.{uF, uV} F ψ ν
      (refinedPermutation D₂ R₂ (Equiv.swap (0 : Fin 2) 1))
      (flattenedSmoothFamily F T D₂ R₂ (secondSplitBlocks a b c ha hb hc π ρ))
      (affineExponents (flattenOuter R₂)
        (flattenedParameter R₂ (secondSplitParameter a b c ha hb hc x)) s) := by
  have h3 : a + (b + c) = a + (b + c) := rfl
  let ρ3 : Blocks.{uF, max uF uV} T (threeBlocksOf a b c ha hb hc h3) :=
    Fin.cases (motive := fun i => letI := F.canonicalTopologicalData.topology
        SmoothRep.{0, uF, max uF uV} ℂ
          (GeneralLinear ((threeBlocksOf a b c ha hb hc h3).size i) F.Carrier))
      (π 0) (Fin.cases (ρ 0) (Fin.cases (ρ 1) finZeroElim))
  have hρ3 : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ3 i).representation ∧ (ρ3 i).IsAdmissible := by
    intro i
    fin_cases i
    · exact hπ 0
    · exact hρ 0
    · exact hρ 1
  have hmove := isNormalizedHolomorphicAt_moveFirstToBack (ψ := ψ) (ν := ν) ρ3 hρ3
    J₁ hJ₁0 hJ₁1 J₂ hJ₂0 hJ₂1 ![s 0, s 1 + x 0, s 1 + x 1] h₁ h₂
  have hB : HEq (threeBlocksOf a b c ha hb hc h3) ((D₂).flatten R₂) :=
    blockShape_heq_of_size rfl rfl (fun i => by fin_cases i <;> rfl)
  refine (isNormalizedHolomorphicAt_congr rfl hB ?_ ?_ ?_).mp hmove
  · refine blocks_heq_of_shape_heq T rfl hB rfl ρ3
      (flattenedSmoothFamily F T D₂ R₂ (secondSplitBlocks a b c ha hb hc π ρ)) ?_
    intro i
    fin_cases i <;> exact HEq.rfl
  · refine heq_parameter_of_eq rfl _ _ (fun i => ?_)
    fin_cases i
    · exact add_zero _
    · rfl
    · rfl
  · exact heq_perm_of_val rfl _ _ (fun i => by fin_cases i <;> rfl)

variable (a b c ha hb hc) in
set_option backward.isDefEq.respectTransparency.types false in
/-- Injective maps from `π_i` into the inner induction of the bracketing `a(bc)`. -/
def SecondSplitStageMap (π : Blocks.{uF, max uF uV} T D₂)
    (ρ : Blocks.{uF, max uF uV} T (twoBlocks b c hb hc)) (x : Fin 2 → ℂ) (i : Fin 2) :=
  letI := F.canonicalTopologicalData.topology
  {g : (π i).representation.IntertwiningMap
      (F.canonicalTopologicalData.normalizedParabolicInduced (R₂ i)
        (FiniteTensor.externalSmoothObject (twistedBlocks T (R₂ i)
          (secondSplitBlocks a b c ha hb hc π ρ i)
          (secondSplitParameter a b c ha hb hc x i))).representation) //
      Function.Injective g}

variable (a b c ha hb hc) in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The injective block maps `π₀ ≅ I(π₀[0])` and `π₁ → I((ρ₀, ρ₁), x)` into the inner
inductions of the bracketing `a(bc)`. -/
def secondSplitStageMaps (π : Blocks.{uF, max uF uV} T D₂)
    (ρ : Blocks.{uF, max uF uV} T (twoBlocks b c hb hc)) (x : Fin 2 → ℂ)
    (f₁ : letI := F.canonicalTopologicalData.topology
      (π 1).representation.IntertwiningMap
        (F.canonicalTopologicalData.normalizedParabolicInduced (twoBlocks b c hb hc)
          (FiniteTensor.externalSmoothObject
            (twistedBlocks T (twoBlocks b c hb hc) ρ x)).representation))
    (hf₁ : Function.Injective f₁) :
    {f : InnerStageMaps T R₂ (π := π) (secondSplitBlocks a b c ha hb hc π ρ)
      (secondSplitParameter a b c ha hb hc x) // ∀ i, Function.Injective (f i)} := by
  let := F.canonicalTopologicalData.topology
  let M := SecondSplitStageMap a b c ha hb hc π ρ x
  let E₀ := oneBlockZeroTwistInducedEquiv T ha (π (0 : Fin 2))
  let g₀ : {g : (π (0 : Fin 2)).representation.IntertwiningMap
      (F.canonicalTopologicalData.normalizedParabolicInduced
        (CuspidalSupport.LeviAdmissibility.oneBlock a ha)
        (FiniteTensor.externalSmoothObject
          (twistedBlocks T (CuspidalSupport.LeviAdmissibility.oneBlock a ha) (fun _ => π 0)
            (fun _ => 0))).representation) // Function.Injective g} :=
    ⟨E₀.toIntertwiningMap, fun u v huv => E₀.injective huv⟩
  have hR0 : CuspidalSupport.LeviAdmissibility.oneBlock a ha = R₂ (0 : Fin 2) := rfl
  have hδ0 : HEq (fun _ => π 0 : Blocks.{uF, max uF uV} T
      (CuspidalSupport.LeviAdmissibility.oneBlock a ha))
      (secondSplitBlocks a b c ha hb hc π ρ (0 : Fin 2)) :=
    HEq.rfl
  have hx0 : HEq (fun _ => 0 : Fin (CuspidalSupport.LeviAdmissibility.oneBlock a ha).length → ℂ)
      (secondSplitParameter a b c ha hb hc x (0 : Fin 2)) := HEq.rfl
  let m₀ : M 0 := innerInducedMapCast T (π (0 : Fin 2)) hR0 hδ0 hx0 g₀
  have hR1 : twoBlocks b c hb hc = R₂ (1 : Fin 2) := rfl
  have hδ1 : HEq ρ (secondSplitBlocks a b c ha hb hc π ρ (1 : Fin 2)) := HEq.rfl
  have hx1 : HEq x (secondSplitParameter a b c ha hb hc x (1 : Fin 2)) := HEq.rfl
  let m₁ : M 1 := innerInducedMapCast T (π (1 : Fin 2)) hR1 hδ1 hx1 ⟨f₁, hf₁⟩
  let bmap : ∀ i, M i := fun i => Fin.cases (motive := M) m₀
    (fun j => Fin.cases (motive := fun k : Fin 1 => M k.succ) m₁ finZeroElim j) i
  exact ⟨fun i => (bmap i).1, fun i => (bmap i).2⟩

variable (a b c ha hb hc) in
set_option backward.isDefEq.respectTransparency.types false in
/-- Splitting the second block, MW §I.6.3, printed p. 623. Let `π₁` embed into
`I((ρ₀, ρ₁), x)`. If the pair factors of `(π₀, π₁)` split as those of `(π₀, ρ₀)` and `(π₀, ρ₁)`
shifted by `-x₀` and `-x₁`, `N((0 1), (π₀, ρ₀), ·)` is holomorphic at `(s₀, s₁ + x₀)` and
`N((0 1), (π₀, ρ₁), ·)` at `(s₀, s₁ + x₁)`, then `N((0 1), π, ·)` is holomorphic at `s`. -/
theorem isNormalizedHolomorphicAt_of_secondBlockEmbedding (π : Blocks.{uF, max uF uV} T D₂)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (ρ : Blocks.{uF, max uF uV} T (twoBlocks b c hb hc))
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible)
    (x : Fin 2 → ℂ)
    (f₁ : letI := F.canonicalTopologicalData.topology
      (π 1).representation.IntertwiningMap
        (F.canonicalTopologicalData.normalizedParabolicInduced (twoBlocks b c hb hc)
          (FiniteTensor.externalSmoothObject
            (twistedBlocks T (twoBlocks b c hb hc) ρ x)).representation))
    (hf₁ : Function.Injective f₁)
    (hfac : IsPairFactorSplitting.{uF, uV} F ψ ν (π 0) (contragredientBlock π 1)
      (π 0) (contragredientBlock ρ 0) (π 0) (contragredientBlock ρ 1) (-x 0) (-x 1))
    (J₁ : Blocks.{uF, max uF uV} T (twoBlocks a b ha hb)) (hJ₁0 : J₁ 0 = π 0)
    (hJ₁1 : J₁ 1 = ρ 0)
    (J₂ : Blocks.{uF, max uF uV} T (twoBlocks a c ha hc)) (hJ₂0 : J₂ 0 = π 0)
    (hJ₂1 : J₂ 1 = ρ 1) (s : Fin 2 → ℂ)
    (h₁ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₁ ![s 0, s 1 + x 0])
    (h₂ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₂ ![s 0, s 1 + x 1]) :
    IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) π s := by
  let b₀ := secondSplitStageMaps.{uF, uV} a b c ha hb hc π ρ x f₁ hf₁
  let fs := flattenedStageMaps.{uF, max uF uV} T R₂ (π := π)
    (secondSplitBlocks.{uF, uV} a b c ha hb hc π ρ) (secondSplitParameter a b c ha hb hc x)
    b₀.1 b₀.2
  exact normalizedHolomorphicAt_of_fixedRefinementStageMaps.{uF, uV} R₂ hπ
    (flattenedParameter R₂ (secondSplitParameter a b c ha hb hc x)) fs.1 fs.2
    (secondSplit_chamber a b c ha hb hc x)
    (secondSplit_factors.{uF, uV} a b c ha hb hc π ρ x hfac)
    (secondSplit_refinedHolomorphy.{uF, uV} a b c ha hb hc π hπ ρ hρ x J₁ hJ₁0 hJ₁1 J₂ hJ₂0 hJ₂1
      s h₁ h₂)

end RightSplit

end Langlands.NormalizedIntertwining
