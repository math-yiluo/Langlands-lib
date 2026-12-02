import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProduct
import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Representation.Classification.SegmentHeadJacquetStatement

/-! # Segments of genuine representations of covers of general linear groups

The segments `[a, b]_ρ = {ρ ν_ρ ^ a, …, ρ ν_ρ ^ b}` of Kaplan, Lapid and Zou, Definition 7.1, for
a family `σ` of central cocycles on the groups `GL_r(F)` with local splittings `D`, recorded by an
actual genuine smooth representation `ρ` of the cover of `GL_{r₀}(F)`, a real exponent `s` with
`ν_ρ = ν ^ s`, the integer `a` and the number `b - a + 1` of integer positions `a, …, b`; the
ordered families of twists `ρ ν_ρ ^ a, …, ρ ν_ρ ^ b` and `ρ ν_ρ ^ b, …, ρ ν_ρ ^ a` over the blocks
of the uniform block shape; the initial and terminal subsegments with their two-block split shapes;
and the predicate that a real number is the reducibility exponent of Proposition 6.10 (2). -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe uF uA uV uT

section Pairs

/-- The family over the two blocks of the shape `BlockShape.ofPair a b ha hb h` (block sizes
`![a, b]`) whose first entry is `x` and whose second entry is `y`, for a family of types `T`
indexed by the block size. -/
def blockPairFamily {T : ℕ → Sort uT} {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (x : T a) (y : T b) :
    ∀ i : Fin (GeneralLinear.BlockShape.ofPair a b ha hb h).length,
      T ((GeneralLinear.BlockShape.ofPair a b ha hb h).size i) :=
  Fin.cons x (Fin.cons y finZeroElim)

@[simp]
theorem blockPairFamily_zero {T : ℕ → Sort uT} {N a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a + b = N) (x : T a) (y : T b) : blockPairFamily ha hb h x y (0 : Fin 2) = x := rfl

@[simp]
theorem blockPairFamily_one {T : ℕ → Sort uT} {N a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a + b = N) (x : T a) (y : T b) : blockPairFamily ha hb h x y (1 : Fin 2) = y := rfl

end Pairs

section Segments

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : Type uA} [CommGroup A]
  (σ : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) A)
  (D : ∀ r : ℕ, LocalSplitData (projection (σ r))) (ε : FaithfulCoefficientCharacter A)

/-- A segment `[a, b]_ρ = {ρ ν_ρ ^ a, ρ ν_ρ ^ (a + 1), …, ρ ν_ρ ^ b}` (Kaplan, Lapid and Zou,
Definition 7.1), recorded by an actual genuine smooth representation `ρ` of the cover of
`GL_{r₀}(F)`, `r₀ > 0`, a real number `s` with `ν_ρ = ν ^ s`, the integer `a` and the number
`b - a + 1 > 0` of integer positions `a, a + 1, …, b`. Neither irreducibility, cuspidality nor the
reducibility property of `s` is part of the structure; in particular `s` may be `0`, and then all
positions carry the same representation, so that the number of positions is the number of elements
of the set `[a, b]_ρ` only when the twists at distinct positions are not isomorphic. -/
structure KPSegment where
  /-- The size `r₀` of the general linear group whose cover carries `ρ`. -/
  rank : ℕ
  rank_pos : 0 < rank
  /-- The representation `ρ`. -/
  base : letI : TopologicalSpace (σ rank).Extension := (D rank).topology
    GenuineSmoothRep.{uA, max uF uA, uV} (inl (σ rank)) ε
  /-- The real number `s` with `ν_ρ = ν ^ s`. -/
  exponent : ℝ
  /-- The integer `a`. -/
  start : ℤ
  /-- The number `b - a + 1` of integer positions `a, a + 1, …, b`. -/
  length : ℕ
  length_pos : 0 < length

namespace KPSegment

variable {σ D ε} (Δ : KPSegment.{uF, uA, uV} σ D ε)

/-- The degree `deg Δ = r₀ (b - a + 1)`. -/
abbrev degree : ℕ := Δ.length * Δ.rank

theorem degree_pos : 0 < Δ.degree := Nat.mul_pos Δ.length_pos Δ.rank_pos

/-- The block shape `(r₀, …, r₀)` of `deg Δ`, with `b - a + 1` blocks. -/
abbrev shape : BlockShape Δ.degree := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos

/-- The twist `ρ ν_ρ ^ (a + i) = ρ ν ^ (s (a + i))` at the index `i : ℕ`. For `i < Δ.length` these
are the members `ρ ν_ρ ^ a, …, ρ ν_ρ ^ b` of the segment; for `i ≥ Δ.length` the twist is defined
by the same formula and lies beyond the position `b`. -/
def member (i : ℕ) :
    letI : TopologicalSpace (σ Δ.rank).Extension := (D Δ.rank).topology
    GenuineSmoothRep.{uA, max uF uA, uV} (inl (σ Δ.rank)) ε :=
  letI : TopologicalSpace (σ Δ.rank).Extension := (D Δ.rank).topology
  (kpRealPowerTwist (inl (σ Δ.rank)) (projection (σ Δ.rank)) (D Δ.rank).continuous_projection
    (projection_inl (σ Δ.rank)) ε (Δ.exponent * ((Δ.start : ℝ) + i))).obj Δ.base

/-- The family `(ρ ν_ρ ^ a, ρ ν_ρ ^ (a + 1), …, ρ ν_ρ ^ b)` over the blocks of `Δ.shape`. -/
def factors :
    ∀ i : Fin Δ.shape.length,
      letI : TopologicalSpace (σ (Δ.shape.size i)).Extension := (D (Δ.shape.size i)).topology
      GenuineSmoothRep.{uA, max uF uA, uV} (inl (σ (Δ.shape.size i))) ε :=
  fun i => Δ.member i

/-- The family `(ρ ν_ρ ^ b, ρ ν_ρ ^ (b - 1), …, ρ ν_ρ ^ a)` over the blocks of `Δ.shape`. -/
def factorsDown :
    ∀ i : Fin Δ.shape.length,
      letI : TopologicalSpace (σ (Δ.shape.size i)).Extension := (D (Δ.shape.size i)).topology
      GenuineSmoothRep.{uA, max uF uA, uV} (inl (σ (Δ.shape.size i))) ε :=
  fun i => Δ.member (Δ.length - 1 - i)

theorem factors_apply (i : Fin Δ.shape.length) : Δ.factors i = Δ.member i := rfl

theorem factorsDown_apply (i : Fin Δ.shape.length) :
    Δ.factorsDown i = Δ.member (Δ.length - 1 - i) := rfl

/-- The segment `[a, a + q - 1]_ρ` with the same start and with `q` positions, for `0 < q`. For
`q ≤ b - a + 1` it is an initial subsegment of `Δ`; for `q > b - a + 1` it extends `Δ` beyond the
position `b`. -/
def initial (q : ℕ) (hq : 0 < q) : KPSegment.{uF, uA, uV} σ D ε where
  rank := Δ.rank
  rank_pos := Δ.rank_pos
  base := Δ.base
  exponent := Δ.exponent
  start := Δ.start
  length := q
  length_pos := hq

/-- The terminal subsegment `[a + q, b]_ρ`, for `q < b - a + 1`. -/
def terminal (q : ℕ) (hq : q < Δ.length) : KPSegment.{uF, uA, uV} σ D ε where
  rank := Δ.rank
  rank_pos := Δ.rank_pos
  base := Δ.base
  exponent := Δ.exponent
  start := Δ.start + q
  length := Δ.length - q
  length_pos := Nat.sub_pos_of_lt hq

theorem initial_degree (q : ℕ) (hq : 0 < q) : (Δ.initial q hq).degree = q * Δ.rank := rfl

theorem terminal_degree (q : ℕ) (hq : q < Δ.length) :
    (Δ.terminal q hq).degree = (Δ.length - q) * Δ.rank := rfl

/-- The twist of `Δ.initial q hq` at the index `i` is the twist of `Δ` at the index `i`. -/
theorem initial_member (q : ℕ) (hq : 0 < q) (i : ℕ) :
    (Δ.initial q hq).member i = Δ.member i := rfl

/-- The twist of `Δ.terminal q hq` at the index `i` is the twist of `Δ` at the index `q + i`. -/
theorem terminal_member (q : ℕ) (hq : q < Δ.length) (i : ℕ) :
    (Δ.terminal q hq).member i = Δ.member (q + i) := by
  have h : Δ.exponent * (((Δ.start + (q : ℤ) : ℤ) : ℝ) + (i : ℝ)) =
      Δ.exponent * ((Δ.start : ℝ) + ((q + i : ℕ) : ℝ)) := by
    push_cast
    ring
  simp only [member, terminal]
  rw [h]
  rfl

/-- The degrees of the initial and terminal subsegments add up to `deg Δ`. -/
theorem initial_degree_add_terminal_degree (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length) :
    (Δ.initial q hq).degree + (Δ.terminal q hqm).degree = Δ.degree := by
  rw [initial_degree, terminal_degree, ← Nat.add_mul, Nat.add_sub_cancel' hqm.le]

/-- The ordered two-block shape `(q r₀, (b - a + 1 - q) r₀)` of `deg Δ`, for `0 < q < b - a + 1`:
the initial subsegment's degree first. -/
def initialSplitShape (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length) : BlockShape Δ.degree :=
  GeneralLinear.BlockShape.ofPair (Δ.initial q hq).degree (Δ.terminal q hqm).degree
    (Δ.initial q hq).degree_pos (Δ.terminal q hqm).degree_pos
    (Δ.initial_degree_add_terminal_degree q hq hqm)

/-- The ordered two-block shape `((b - a + 1 - q) r₀, q r₀)` of `deg Δ`, for `0 < q < b - a + 1`:
the terminal subsegment's degree first. -/
def terminalSplitShape (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length) : BlockShape Δ.degree :=
  GeneralLinear.BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
    (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
    ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))

end KPSegment

end Segments

section ReducibilityExponent

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s : ℕ, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- `s₀` is the reducibility exponent of `ρ` in the sense of Kaplan, Lapid and Zou,
Proposition 6.10 (2), for the covers `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`:
`s₀ > 0`, and for every real `s`, every map of extensions `m`, every character `ω` of the centre
of the cover of `GL_{2r}(F)` and every metaplectic tensor product `τ` of `ρ` and `ρ ν ^ s` for
`ω` on the covered Levi of the two-block shape `(r, r)`, the normalized induction of `τ` is
reducible exactly when `s = s₀` or `s = -s₀`. -/
def IsKPReducibilityExponent {r : ℕ} (h : 0 < r)
    (ρ : letI := (D r).topology;
      GenuineSmoothRep.{uF, uF, uV} (inl ((K r).pointwiseMul (determinantTwist H c))) ε)
    (s₀ : ℝ) : Prop :=
  0 < s₀ ∧
    ∀ (m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle (Shahidi.twoBlocks r r h h)
            (fun i => K ((Shahidi.twoBlocks r r h h).size i)) H c)
          ((K (r + r)).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
          ((Shahidi.twoBlocks r r h h).leviEmbedding F))
      (s : ℝ) (ω : Subgroup.center ((K (r + r)).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
      (τ : letI := (D (r + r)).topology;
        GenuineSmoothRep.{uF, uF, uV}
          (leviPreimageCoefficientInclusion (Shahidi.twoBlocks r r h h)
            ((K (r + r)).pointwiseMul (determinantTwist H c))) ε),
      IsGenuineMetaplecticTensorProduct (Shahidi.twoBlocks r r h h) n
          ((K (r + r)).pointwiseMul (determinantTwist H c)) hn (D (r + r)) ε
          (fun i => K ((Shahidi.twoBlocks r r h h).size i)) H c m hA
          (fun i => D ((Shahidi.twoBlocks r r h h).size i)) Nat.zero_lt_two
          (twoBlocksFamily (T := fun s => letI := (D s).topology;
              GenuineSmoothRep.{uF, uF, uV} (inl ((K s).pointwiseMul (determinantTwist H c))) ε)
            h h ρ
            (letI := (D r).topology;
              (kpRealPowerTwist (inl ((K r).pointwiseMul (determinantTwist H c)))
                (projection ((K r).pointwiseMul (determinantTwist H c)))
                (D r).continuous_projection
                (projection_inl ((K r).pointwiseMul (determinantTwist H c))) ε s).obj ρ))
          ω τ →
        ((¬ letI := (D (r + r)).topology;
            ((kpNormalizedInduction ((K (r + r)).pointwiseMul (determinantTwist H c)) (D (r + r))
              hn ε (Shahidi.twoBlocks r r h h)).obj τ).obj.IsIrreducible) ↔
          s = s₀ ∨ s = -s₀)

end ReducibilityExponent

end Langlands.KazhdanPatterson
