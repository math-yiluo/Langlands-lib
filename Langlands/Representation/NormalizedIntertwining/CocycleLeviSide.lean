import Langlands.Representation.Conductor.EssentialScaledUniqueness
import Langlands.Representation.NormalizedIntertwining.CocycleLeviScalar
import Langlands.Representation.NormalizedIntertwining.CocycleEssentialStrip
import Langlands.Representation.NormalizedIntertwining.CocycleGammaPairScalar
import Langlands.Representation.RankinSelberg.NormalizedProductWhittakerTypeProof
import Langlands.Representation.RankinSelberg.GenericModel

/-! # The opposite two-block composition for essentially square-integrable blocks

For irreducible generic essentially square-integrable blocks with Levi-stabilized
Shahidi local coefficients `C₁ = ω₁(-1)^(m+1) G₁` and `C₂ = ω₀(-1)^(n+1) G₂`, the composite of
the two opposite unnormalized intertwiners is the identity multiplied by
`(G₂(q^{-(s₁-s₀)}) G₁(q^{-(s₀-s₁)}))⁻¹` on a nonempty open set of parameters. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory Plancherel RankinSelberg Polynomial

universe uF uV

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T₀" => F.canonicalTopologicalData
local instance leviSideTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance leviSideValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance leviSideLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance leviSideT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance leviSideSecondCountable : SecondCountableTopology F.Carrier :=
  F.canonicalTopologicalData.secondCountableTopology
local instance leviSideMeasurableSpace : MeasurableSpace F.Carrier := borel F.Carrier
local instance leviSideBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩
local instance leviSideNonarchimedeanGroup (r : ℕ) :
    NonarchimedeanGroup (GeneralLinear r F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean r

section WhittakerType

/-- The canonical normalized product induction of blocks of Whittaker type is of Whittaker
type, for a block shape of positive block sizes `d i + 1`. -/
theorem canonicalProductInduced_whittakerType (ψ : UnitaryAdditiveCharacter F.Carrier) (t : ℕ)
    (D : BlockShape (t + 1)) (d : Fin D.length → ℕ) (hd : ∀ i, D.size i = d i + 1)
    {V : Fin D.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (D.size i) F.Carrier) (V i))
    (hσ : ∀ i, IsOfWhittakerType (d i) (standardCharacter ψ (d i)) (hd i ▸ σ i)) :
    IsOfWhittakerType t (standardCharacter ψ t) (F.canonicalNormalizedProductInduced D σ) := by
  cases D with
  | mk k size hpos hsum =>
    dsimp only at d hd V σ hσ ⊢
    have hs : size = fun i => d i + 1 := funext hd
    subst size
    exact normalizedProductWhittakerType p F ψ t k d hsum σ hσ

set_option maxHeartbeats 4000000 in
/-- The two-block induction of the determinant twists `ρ₁ |det|^{z/2}` and
`ρ₂ |det|^{-z/2}` of two representations of Whittaker type is of Whittaker type. -/
theorem twistedPairInduced_whittakerType (ψ : UnitaryAdditiveCharacter F.Carrier)
    {m n : ℕ} {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁}
    {ρ₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂}
    (h₁ : IsOfWhittakerType m (standardCharacter ψ m) ρ₁)
    (h₂ : IsOfWhittakerType n (standardCharacter ψ n) ρ₂) (z : ℂ) :
    IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n
        (Langlands.twist (F.canonicalTopologicalData.determinantComplexPower (m + 1) (z / 2)) ρ₁)
        (Langlands.twist (F.canonicalTopologicalData.determinantComplexPower (n + 1) (-(z / 2)))
          ρ₂)) := by
  let d : Fin 2 → ℕ := ![m, n]
  have hd (i : Fin 2) : BlockShape.size
      (Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)) i = d i + 1 := by
    fin_cases i <;> rfl
  apply canonicalProductInduced_whittakerType ψ (m + 1 + n)
    (Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)) d hd
    (Shahidi.pairFamily
      (Langlands.twist (F.canonicalTopologicalData.determinantComplexPower (m + 1) (z / 2)) ρ₁)
      (Langlands.twist (F.canonicalTopologicalData.determinantComplexPower (n + 1) (-(z / 2)))
        ρ₂))
  intro i
  fin_cases i
  · exact (isOfWhittakerType_twist_iff (standardCharacter ψ m) _ ρ₁
      (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (m + 1) (z / 2))
      (determinantComplexPower_upperUnipotent F (m + 1) (z / 2))).mpr h₁
  · exact (isOfWhittakerType_twist_iff (standardCharacter ψ n) _ ρ₂
      (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower (n + 1) (-(z / 2)))
      (determinantComplexPower_upperUnipotent F (n + 1) (-(z / 2)))).mpr h₂

set_option maxHeartbeats 900000 in
/-- The same statement read with Shahidi's twisted pair. -/
theorem shahidiTwistedPairInduced_whittakerType (ψ : UnitaryAdditiveCharacter F.Carrier)
    {m n : ℕ} {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁}
    {ρ₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂}
    (h₁ : IsOfWhittakerType m (standardCharacter ψ m) ρ₁)
    (h₂ : IsOfWhittakerType n (standardCharacter ψ n) ρ₂) (z : ℂ) :
    IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n (F.canonicalTopologicalData.shahidiTwistedPair z ρ₁ ρ₂ 0)
        (F.canonicalTopologicalData.shahidiTwistedPair z ρ₁ ρ₂ 1)) :=
  twistedPairInduced_whittakerType ψ h₁ h₂ z

end WhittakerType

section OpenSet

/-- The pair conditions of the strip of width one, for two blocks. -/
theorem strip_of_pair {s : Fin 2 → ℂ} {e : Fin 2 → ℝ}
    (h : |(s 0 - s 1).re + (e 0 - e 1)| < 1) :
    ∀ i j, |(s i - s j).re + (e i - e j)| < 1 := by
  have h' : |(s 1 - s 0).re + (e 1 - e 0)| < 1 := by
    have : (s 1 - s 0).re + (e 1 - e 0) = -((s 0 - s 1).re + (e 0 - e 1)) := by
      rw [Complex.sub_re, Complex.sub_re]
      ring
    rwa [this, abs_neg]
  intro i j
  fin_cases i <;> fin_cases j
  · simp
  · exact h
  · exact h'
  · simp

/-- A nonempty open set of two-block parameters inside the strip `|Re(s₀ - s₁) + c| < 1`
on which two nonzero polynomials do not vanish at `q^{-(s₀ - s₁)}` and `q^{-(s₁ - s₀)}`. -/
theorem exists_isOpen_strip_eval_ne_zero (c : ℝ) {P₁ P₂ : ℂ[X]} (hP₁ : P₁ ≠ 0)
    (hP₂ : P₂ ≠ 0) :
    ∃ U : Set (Fin 2 → ℂ), IsOpen U ∧ U.Nonempty ∧ ∀ s ∈ U,
      |(s 0 - s 1).re + c| < 1 ∧
      P₁.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (s 0 - s 1)) ≠ 0 ∧
      P₂.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (s 1 - s 0)) ≠ 0 := by
  obtain ⟨ho₁, hd₁⟩ := isOpen_dense_eval_pair_ne_zero F.canonicalTopologicalData
    (i := (0 : Fin 2)) (j := 1) (by decide) hP₁
  obtain ⟨ho₂, hd₂⟩ := isOpen_dense_eval_pair_ne_zero F.canonicalTopologicalData
    (i := (1 : Fin 2)) (j := 0) (by decide) hP₂
  let S : Set (Fin 2 → ℂ) := {s | |(s 0 - s 1).re + c| < 1}
  have hS : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have hSne : S.Nonempty := by
    refine ⟨fun i => if i = 0 then ((-c : ℝ) : ℂ) else 0, ?_⟩
    change |(((-c : ℝ) : ℂ) - 0).re + c| < 1
    simp
  refine ⟨S ∩ (_ ∩ _), hS.inter (ho₁.inter ho₂),
    (hd₁.inter_of_isOpen_left hd₂ ho₁).inter_open_nonempty S hS hSne,
    fun s hs => ⟨hs.1, hs.2.1, hs.2.2⟩⟩

end OpenSet

section RatFunc

/-- `num(x) / denom(x)` is the evaluation of a rational function. -/
theorem ratFunc_num_div_denom (x : ℂ) (G : RatFunc ℂ) :
    G.num.eval x / G.denom.eval x = RatFunc.eval (RingHom.id ℂ) x G := rfl

end RatFunc

/-- A nonzero linear form stays nonzero after composition with two linear equivalences. -/
theorem linearMap_comp_equiv_ne_zero {M N P : Type*} [AddCommMonoid M] [Module ℂ M]
    [AddCommMonoid N] [Module ℂ N] [AddCommMonoid P] [Module ℂ P]
    (A : P →ₗ[ℂ] ℂ) (e : N ≃ₗ[ℂ] P) (e' : M ≃ₗ[ℂ] N) (hA : A ≠ 0) :
    A ∘ₗ e.toLinearMap ∘ₗ e'.toLinearMap ≠ 0 := by
  intro h
  apply hA
  ext x
  simpa using LinearMap.congr_fun h (e'.symm (e.symm x))

section Blocks

variable {m n : ℕ}
    (π₀ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m + 1) F.Carrier))
    (π₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)
local notation "π" => Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
local notation "τ" => (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))

/-- The source functional is nonzero at every parameter if the functionals `J z` take the
value one on a family of vectors. -/
theorem leviSourceFunctional_ne_zero (ψ : UnitaryAdditiveCharacter F.Carrier)
    (J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) z
        π₀.representation π₁.representation))
    (f : ∀ z : ℂ, F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos m)
      (Nat.succ_pos n) z π₀.representation π₁.representation)
    (hf : ∀ z, (J z).val (f z) = 1) (s : Fin 2 → ℂ) :
    leviSourceFunctional π₀ π₁ ψ J s ≠ 0 := by
  have hJ : (J (s 0 - s 1)).val ≠ 0 := fun h0 =>
    one_ne_zero ((hf (s 0 - s 1)).symm.trans (LinearMap.congr_fun h0 (f (s 0 - s 1))))
  exact linearMap_comp_equiv_ne_zero _ _ _ hJ

set_option maxHeartbeats 4000000 in
/-- **The opposite composition for essentially square-integrable blocks.** Let `π₀`, `π₁` be
irreducible generic essentially square-integrable representations with central characters
`ω₀`, `ω₁`, and let `C₁`, `C₂` be the Levi-stabilized Shahidi local coefficients of
`(π₀, π₁)` and `(π₁, π₀)` for the product measures of `ν`, with `C₁ = ω₁(-1)^(m+1) G₁` and
`C₂ = ω₀(-1)^(n+1) G₂`. Then on a nonempty open set of parameters, at its points where both
opposite unnormalized intertwiners are regular, their composite multiplied by
`G₂(q^{-(s₁-s₀)}) G₁(q^{-(s₀-s₁)})` is the identity. -/
theorem leviOppositeComposition_of_essentiallySquareIntegrable
    (ν : AdditiveHaarMeasure F.Carrier) (hν : SigmaFinite ν.measure)
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (hg₀ : IsGeneric ψ m π₀.representation) (hg₁ : IsGeneric ψ n π₁.representation)
    (hesi₀ : F.canonicalTopologicalData.IsEssentiallySquareIntegrable π₀.representation)
    (hesi₁ : F.canonicalTopologicalData.IsEssentiallySquareIntegrable π₁.representation)
    {ω₀ ω₁ : F.Carrierˣ →* ℂˣ}
    (hω₀ : Classification.HasScalarCharacter π₀.representation GeneralLinear.scalar ω₀)
    (hω₁ : Classification.HasScalarCharacter π₁.representation GeneralLinear.scalar ω₁)
    {C₁ G₁ : RatFunc ℂ}
    (hC₁ : F.canonicalTopologicalData.IsLeviShahidiLocalCoefficient π₀.representation
      π₁.representation ψ (rectangularMeasure ν (n + 1) (m + 1))
      (rectangularMeasure ν (n + 1) (m + 1)) (rectangularMeasure ν (m + 1) (n + 1)) C₁)
    (hCG₁ : C₁ = ((ω₁ (-1) : ℂˣ) : ℂ) ^ (m + 1) • G₁)
    {C₂ G₂ : RatFunc ℂ}
    (hC₂ : F.canonicalTopologicalData.IsLeviShahidiLocalCoefficient π₁.representation
      π₀.representation ψ (rectangularMeasure ν (m + 1) (n + 1))
      (rectangularMeasure ν (m + 1) (n + 1)) (rectangularMeasure ν (n + 1) (m + 1)) C₂)
    (hCG₂ : C₂ = ((ω₀ (-1) : ℂˣ) : ℂ) ^ (n + 1) • G₂)
    (M₁ : RationalFamily π (permutedBlocks (T := T₀) (B := B₀) τ π) id
      (permutedParameter (B := B₀) τ))
    (hM₁ : IsUnnormalizedPresentation ν.measure τ π M₁)
    (M₂ : RationalFamily (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedBlocks (T := T₀) (B := permutedShape B₀ τ) τ
        (permutedBlocks (T := T₀) (B := B₀) τ π)) id
      (permutedParameter (B := permutedShape B₀ τ) τ))
    (hM₂ : IsUnnormalizedPresentation ν.measure τ (permutedBlocks (T := T₀) (B := B₀) τ π)
      M₂) :
    ∃ U : Set (Fin 2 → ℂ), IsOpen U ∧ U.Nonempty ∧
      ∀ s ∈ U, M₁.IsRegularAt s → M₂.IsRegularAt (permutedParameter (B := B₀) τ s) →
        OppositeCompositionIsScalar π τ (Equiv.swap_mul_self (0 : Fin 2) 1) M₁ M₂ s
          (RatFunc.eval (RingHom.id ℂ)
              (spectralPoint F.canonicalTopologicalData.residueCardinality (s 1 - s 0)) G₂ *
            RatFunc.eval (RingHom.id ℂ)
              (spectralPoint F.canonicalTopologicalData.residueCardinality (s 0 - s 1)) G₁) := by
  -- Whittaker data of the blocks and of the two inductions.
  have hA := isOfWhittakerType_of_isGeneric F hg₀
  have hB := isOfWhittakerType_of_isGeneric F hg₁
  obtain ⟨ℓ₀, hℓ₀⟩ := hg₀.2.2
  obtain ⟨ℓ₁, hℓ₁⟩ := hg₁.2.2
  have hW : ∀ z : ℂ, IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation
          π₁.representation 1)) :=
    shahidiTwistedPairInduced_whittakerType ψ hA hB
  have hW₁ : ∀ z : ℂ, IsOfWhittakerType (n + 1 + m) (standardCharacter ψ (n + 1 + m))
      (twoBlockInduced F n m
        (F.canonicalTopologicalData.shahidiTwistedPair z π₁.representation π₀.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair z π₁.representation
          π₀.representation 1)) :=
    shahidiTwistedPairInduced_whittakerType ψ hB hA
  -- The Jacquet functionals of both orderings.
  obtain ⟨J, hJ, hJa, f, -, hf⟩ := balancedShahidiJacquetAnalytic p F m n π₀ π₁ ψ hA hB
    ⟨ℓ₀.val, ℓ₀.property⟩ ⟨ℓ₁.val, ℓ₁.property⟩ hℓ₀ hℓ₁ (rectangularMeasure ν (n + 1) (m + 1))
  obtain ⟨J', hJ', hJ'a, -⟩ := balancedShahidiJacquetAnalytic p F n m π₁ π₀ ψ hB hA
    ⟨ℓ₁.val, ℓ₁.property⟩ ⟨ℓ₀.val, ℓ₀.property⟩ hℓ₁ hℓ₀ (rectangularMeasure ν (m + 1) (n + 1))
  -- Exponents of the essentially square-integrable blocks.
  obtain ⟨e₀, he₀⟩ := hesi₀
  obtain ⟨e₁, he₁⟩ := hesi₁
  have he : ∀ i, F.canonicalTopologicalData.IsSquareIntegrable
      (realPowerTwist (F.canonicalTopologicalData.determinantNorm (BlockShape.size B₀ i)) (-(![e₀, e₁] i))
        (π i).representation) := by
    intro i
    fin_cases i
    · exact he₀
    · exact he₁
  have hirr : ∀ i, Representation.IsIrreducible (π i).representation := by
    intro i
    fin_cases i
    · exact hg₀.1
    · exact hg₁.1
  -- The open set.
  have hP₁ : C₁.denom * G₁.denom ≠ 0 := mul_ne_zero C₁.denom_ne_zero G₁.denom_ne_zero
  have hP₂ : C₂.denom * G₂.denom ≠ 0 := mul_ne_zero C₂.denom_ne_zero G₂.denom_ne_zero
  obtain ⟨U, hU, hUne, hUs⟩ := exists_isOpen_strip_eval_ne_zero (F := F) (e₀ - e₁) hP₁ hP₂
  refine ⟨U, hU, hUne, fun s hs hs₁ hs₂ => ?_⟩
  obtain ⟨hstrip, hx₁, hx₂⟩ := hUs s hs
  rw [Polynomial.eval_mul, mul_ne_zero_iff] at hx₁ hx₂
  have hirrs : (induced T₀ B₀ π s).IsIrreducible :=
    essentiallySquareIntegrable_induced_irreducible T₀ (by omega) B₀ π hirr ![e₀, e₁] he s
      (strip_of_pair hstrip)
  have h := leviOppositeCompositionIsScalar π₀ π₁ ν hν (ω := ![ω₀, ω₁])
    (by intro i; fin_cases i; exacts [hω₀, hω₁]) (ω' := ![ω₁, ω₀])
    (by intro i; fin_cases i; exacts [hω₁, hω₀]) ψ hW hW₁
    ⟨ℓ₀.val, ℓ₀.property⟩ ⟨ℓ₁.val, ℓ₁.property⟩ hℓ₀ hℓ₁
    (rectangularMeasure ν (n + 1) (m + 1)) (rectangularMeasure ν (m + 1) (n + 1))
    J hJ hJa J' hJ' hJ'a M₁ hM₁ M₂ hM₂
    C₁ (hC₁.2 ℓ₀.val ℓ₀.property ℓ₁.val ℓ₁.property hℓ₀ hℓ₁)
    C₂ (hC₂.2 ℓ₁.val ℓ₁.property ℓ₀.val ℓ₀.property hℓ₁ hℓ₀)
    s hs₁ hs₂ hirrs (leviSourceFunctional_ne_zero π₀ π₁ ψ J f hf s) hx₁.1 hx₂.1
  convert h using 1
  have hu₀ : ((ω₀ (-1) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hu₁ : ((ω₁ (-1) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  simp only [Matrix.cons_val_zero, mul_div_assoc, ratFunc_num_div_denom]
  rw [hCG₁, hCG₂, Langlands.Conductor.ratFunc_eval_smul hx₁.2 _, Langlands.Conductor.ratFunc_eval_smul hx₂.2 _]
  field_simp

end Blocks

end Padic

end Langlands.NormalizedIntertwining
