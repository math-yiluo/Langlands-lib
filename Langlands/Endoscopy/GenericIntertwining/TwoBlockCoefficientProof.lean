import Langlands.Endoscopy.GenericIntertwining.TwoBlockCoefficientShahidi
import Langlands.Endoscopy.GenericIntertwining.TwoBlockCoefficientStatement

/-! # The signed two-block coefficient formula

The two-block shape `twoBlock N k` has block sizes `k` and `N - k`. Written as a shape with
literal sizes `a = m + 1` and `b = n + 1`, it is Shahidi's two-block shape, where the formula is
`twoBlockCoefficient_shahidi`. -/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

open GeneralLinear NormalizedIntertwining Whittaker HarmonicAnalysis BlockModels RankinSelberg
open _root_.Polynomial

universe u v

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

local notation "T₀" => F.canonicalTopologicalData

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

local instance : MeasurableSpace F.Carrier := borel F.Carrier

local instance : BorelSpace F.Carrier := ⟨rfl⟩

set_option maxHeartbeats 1000000 in
/-- The signed two-block coefficient formula for a two-block shape with literal block sizes
`a` and `b`: for irreducible tempered blocks, Jacquet families `Ω`, `Ω'` of the source and
exchanged inductions built from one functional `ω` of the inducing tensor product, pair factors
`L`, `e` and a nonzero dual pair L-polynomial `Pd`, the gamma factor times `Ω'(J f)` equals
`Ω(f)` for every intertwining integral `J` of the transposition, on a right half-plane. -/
theorem twoBlockCoefficient_literal (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ) (N a b : ℕ)
    (hpos : ∀ i, 0 < (![a, b] : Fin 2 → ℕ) i) (hsum : ∑ i, (![a, b] : Fin 2 → ℕ) i = N)
    [MeasurableSpace (GeneralLinear N F.Carrier)] [BorelSpace (GeneralLinear N F.Carrier)] :
    let B : BlockShape N := ⟨2, ![a, b], hpos, hsum⟩
    let w : Equiv.Perm (Fin B.length) := TwoBlock.swap
    let E := permutedShape B w
    ∀ (π : Blocks.{u, max u v} T₀ B),
      (∀ i, (π i).representation.IsIrreducible ∧
        F.canonicalTopologicalData.IsTempered (π i).representation) →
    ∀ (ω : Module.Dual ℂ (BlockTensor T₀ B π)),
    let π' := permutedBlocks (T := T₀) (B := B) w π
    let ω' := ω.comp (tensorReindex (T := T₀) (B := B) π w).symm.toLinearMap
    let U := upperUnipotent N F.Carrier
    let χ := entrywiseCharacter ψ.complex N
    ∀ (Ω : ∀ s, functionals U χ ((standard F B).ind (leviAction F B π s)))
      (Ω' : ∀ s, functionals U χ ((standard F E).ind (leviAction F E π' s))),
      JacquetFamily F B π ψ ν.val.measure ω Ω →
      JacquetFamily F E π' ψ ν.val.measure ω' Ω' →
    ∀ (L : Fin 2 → Fin 2 → ℂ[X]) (e : Fin 2 → Fin 2 → ℂˣ × ℤ) (Pd : ℂ[X]),
      IsInversionPairFactors.{u, v} F ψ ν (B := B) w π L e →
      IsBlockPairLPolynomial.{u, v} F ψ ν (contragredientBlock (B := B) π (0 : Fin 2))
        (π (1 : Fin 2)) Pd →
      Pd ≠ 0 →
      ∃ c : ℝ, ∀ s : Fin 2 → ℂ, c < (s 0 - s 1).re →
        ∀ J : InducedMap T₀ B π s π' (permutedParameter (B := B) w s),
          IsIntertwiningIntegral (T := T₀) (B := B) ν.val.measure w π s J →
          ∀ f : induced T₀ B π s,
            TwoBlock.gamma F L e Pd (s 0 - s 1) *
              (Ω' (permutedParameter (B := B) w s)).val
                (source F E π' (permutedParameter (B := B) w s) (J f)) =
              (Ω s).val (source F B π s f) := by
  have ha : 0 < a := hpos 0
  have hb : 0 < b := hpos 1
  have hma : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  have hnb : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  obtain ⟨m, rfl⟩ := hma
  obtain ⟨n, rfl⟩ := hnb
  have hN : N = m + 1 + (n + 1) := by
    rw [← hsum, Fin.sum_univ_two]
    rfl
  subst hN
  intro B w E π hπ ω π' ω' U χ Ω Ω' h h' L e Pd hL hPd hPd0
  have hex : ∃ (π₀ : SmoothRep.{0, u, max u v} ℂ (GeneralLinear (m + 1) F.Carrier))
      (π₁ : SmoothRep.{0, u, max u v} ℂ (GeneralLinear (n + 1) F.Carrier)),
      π = Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ :=
    ⟨π 0, π 1, funext (Fin.cases rfl (Fin.cases rfl finZeroElim))⟩
  obtain ⟨π₀, π₁, rfl⟩ := hex
  exact twoBlockCoefficient_shahidi.{u, v} π₀ π₁ ψ ν hπ ω Ω Ω' h h' L e Pd hL hPd hPd0

end Padic

set_option maxHeartbeats 1000000 in
/-- **The signed two-block GL coefficient formula** (AGIKMS Lemma 2.2.1, local coefficient
step). For two irreducible tempered blocks of `twoBlock N k`, the gamma factor of the pair
factors times the target Jacquet family on the signed intertwining integral equals the source
Jacquet family, on a right half-plane of parameters. -/
theorem twoBlockCoefficient : TwoBlockCoefficientStatement.{u, v} := by
  intro p _ F T ψ ν N k hk hkN B w E π hπ ω _ π' ω' U χ Ω Ω' h h' L e Pd hL hPd
  let _ : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
  let _ : MeasurableSpace (GeneralLinear N F.Carrier) := borel _
  have _ : BorelSpace (GeneralLinear N F.Carrier) := ⟨rfl⟩
  have hPd0 : Pd ≠ 0 := fun h0 =>
    (TwoBlock.shifted_ne_zero F L e Pd hπ hL hPd).2 (by simp [TwoBlock.reciprocal, h0])
  exact twoBlockCoefficient_literal.{u, v} ψ ν N k (N - k) B.positive B.sum_eq π hπ ω.val Ω Ω' h h'
    L e Pd hL hPd hPd0

end Langlands.Endoscopy.GenericIntertwining
