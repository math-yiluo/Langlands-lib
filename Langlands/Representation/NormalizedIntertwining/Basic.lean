import Langlands.Representation.Induction.BlockFactors
import Langlands.Representation.Induction.Equivalences
import Langlands.Representation.Category.Twist
import Langlands.Representation.CuspidalSupport.BlockPermutationTensor
import Langlands.Group.GL.BlockUnipotentCoordinates
import Langlands.Group.GL.UpperBruhatFiltration
import Langlands.Group.GL.IntegralSubgroup
import Langlands.Group.GL.UnramifiedCharacter
import Langlands.Representation.Shahidi.Induction
import Langlands.Representation.Parabolic.LeviModelTransport
import Langlands.Representation.Aubert.GeneralLinearModulusCompatibilityProof
import Langlands.Representation.Plancherel.StandardIntertwiningIntegral
import Langlands.Representation.Plancherel.RationalUnramifiedOperatorContinuation

/-!
# Unnormalized local intertwining operators between block inductions of `GL_N`

For a p-adic field `F`, a block shape `N = N_1 + ⋯ + N_m`, smooth representations
`π_i` of `GL_{N_i}(F)` and `s ∈ ℂ^m`, `I(π, s)` is the normalized induction of
`π_1 ⊗ |det|^{s_1} ⊗ ⋯ ⊗ π_m ⊗ |det|^{s_m}` from the standard upper block parabolic.
For `σ ∈ S_m` this module specializes the Library's standard intertwining integral
(`Plancherel.StandardIntertwining.HasIntegral`) to MW's operator
`M(σ, π, s) : I(π, s) → I(σπ, σs)` of Mœglin–Waldspurger (1989), §I.1, p. 607, through the
Library's Levi-twisted model of `I(π, s)`, and the Library's polynomial operator families
(`Plancherel.UnramifiedOperatorFamily`) to rational families in `q^{-s}` on the compact
chart, with their holomorphy and values. The Weyl representatives are Tits lifts of the
coordinate permutations. See the paired Markdown.
-/

noncomputable section

open CategoryTheory MeasureTheory
open scoped NNReal

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Plancherel Plancherel.UnramifiedOperatorFamily

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
variable {N : ℕ} (B : BlockShape N)

/-! ### Blocks, permutations and twists -/

/-- Families of smooth complex representations of the diagonal blocks `GL_{N_i}(F)`. -/
abbrev Blocks :=
  letI := T.topology
  ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B.size i) F.Carrier)

/-- MW's permuted shape `σB`, with blocks `N_{σ⁻¹ 1}, …, N_{σ⁻¹ m}`. -/
abbrev permutedShape (σ : Equiv.Perm (Fin B.length)) : BlockShape N := B.permute σ⁻¹

variable {T B}

/-- MW's `σπ`: its block `i` is `π_{σ⁻¹ i}`. -/
def permutedBlocks (σ : Equiv.Perm (Fin B.length)) (π : Blocks.{uF, uV} T B) :
    Blocks.{uF, uV} T (permutedShape B σ) :=
  fun i => π (σ⁻¹ i)

/-- MW's `σs`: its coordinate `i` is `s_{σ⁻¹ i}`. -/
def permutedParameter (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ) :
    Fin (permutedShape B σ).length → ℂ :=
  fun i => s (σ⁻¹ i)

variable (T B)

/-- `π[s] = (π_1 ⊗ |det|^{s_1}, …, π_m ⊗ |det|^{s_m})`. -/
def twistedBlocks (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ) : Blocks.{uF, uV} T B :=
  letI := T.topology
  fun i => SmoothRep.twist (T.determinantComplexPower (B.size i) (s i))
    (T.isOpen_ker_determinantComplexPower (B.size i) (s i)) (π i)

/-- `I(π, s)`, the normalized induction of `π[s]` from the standard upper block parabolic. -/
def induced (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ) :
    letI := T.topology
    SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier) :=
  letI := T.topology
  (T.normalizedProductInductionFunctor B).obj (twistedBlocks T B π s)

/-- The values of the functions in `I(π, s)`: the tensor product of the block carriers. -/
abbrev BlockTensor (π : Blocks.{uF, uV} T B) : Type uV :=
  PiTensorProduct ℂ (fun i => (π i : Type uV))

/-- The block Levi `GL_{N_1}(F) × ⋯ × GL_{N_m}(F)` acting on `BlockTensor π` through
`π_1 ⊗ ⋯ ⊗ π_m`, without twist. -/
abbrev blockTensorRepresentation (π : Blocks.{uF, uV} T B) :
    Representation ℂ (B.Levi F.Carrier) (BlockTensor T B π) :=
  letI := T.topology
  B.blockTensor (fun i => (π i).representation)

/-- The space of the actual intertwining maps `I(π, s) → I(π', s')`. -/
abbrev InducedMap {B' : BlockShape N} (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)
    (π' : Blocks.{uF, uV} T B') (s' : Fin B'.length → ℂ) :=
  letI := T.topology
  (induced T B π s).representation.IntertwiningMap (induced T B' π' s').representation

variable {T B}

/-- Evaluation of an element of `I(π, s)` at a group element. -/
def inducedEval {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ} (f : induced T B π s)
    (g : GeneralLinear N F.Carrier) : BlockTensor T B π :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup N
  Induction.eval (B.parabolic F.Carrier)
    (twist (T.parabolicHalfModulus B)
      ((B.blockTensor (fun i => (twistedBlocks T B π s i).representation)).comp
        (B.leviProjection F.Carrier))) f g

/-! ### Parameter characters and the Library's regular functions -/

variable (T) in
/-- The norms `x ↦ |x_i|` on `(F^×)^ι`, the norm characters for the parameter `t ∈ ℂ^ι`. -/
def parameterNorms (ι : Type) : ι → ((ι → F.Carrierˣ) →* ℝ≥0ˣ) :=
  fun i => T.normalizedAbsUnits.comp (Pi.evalMonoidHom (fun _ : ι => F.Carrierˣ) i)

variable (T) in
/-- The unramified character `x ↦ ∏_i |x_i|^{t_i}` of `(F^×)^ι`; its value at `x` is
`∏_i (q^{-t_i})^{ord(x_i)}`. -/
def parameterCharacter {ι : Type} [Fintype ι] (t : ι → ℂ) :
    letI := T.topology
    (ι → F.Carrierˣ) →ₜ* ℂˣ :=
  letI := T.topology
  { toFun := fun x => ∏ i, T.unramifiedCharacter
      (LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos (t i))
      (x i)
    map_one' := by simp only [Pi.one_apply, map_one, Finset.prod_const_one]
    map_mul' := fun x y => by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
    continuous_toFun := continuous_finsetProd _ fun i _ =>
      (T.continuous_unramifiedCharacter _).comp (continuous_apply i) }

theorem parameterCharacter_mem {ι : Type} [Fintype ι] (t : ι → ℂ) :
    letI := T.topology
    parameterCharacter T t ∈ unramifiedCharacters (parameterNorms T ι) := by
  let := T.topology
  show commonNormKernel (parameterNorms T ι) ≤ (parameterCharacter T t).toMonoidHom.ker
  intro x hx
  rw [mem_commonNormKernel] at hx
  change ∏ i, T.unramifiedCharacter _ (x i) = 1
  exact Finset.prod_eq_one fun i _ => T.isUnramifiedCharacter _ (hx i)

variable (T) in
/-- The unramified characters of `(F^×)^ι`, the Library's `unramifiedCharacters` for the
norms `parameterNorms`. -/
abbrev ParameterCharacter (ι : Type) : Type uF :=
  letI := T.topology
  ↥(unramifiedCharacters (parameterNorms T ι))

variable (T) in
/-- The Library's regular functions on `ParameterCharacter T ι`: the algebra generated by
the evaluations `χ ↦ χ(x)`, that is, the Laurent polynomials in the `q^{-t_i}`. -/
abbrev RegularFunction (ι : Type) : Type uF :=
  letI := T.topology
  ↥(unramifiedRegularFunctions (parameterNorms T ι))

variable (T) in
/-- The point `χ_t` of `ParameterCharacter T ι` of the parameter `t ∈ ℂ^ι`. -/
def parameterPoint {ι : Type} [Fintype ι] (t : ι → ℂ) : ParameterCharacter T ι :=
  letI := T.topology
  ⟨parameterCharacter T t, parameterCharacter_mem t⟩

variable (T) in
/-- The value `b(χ_t)` of a regular function at the parameter `t`. -/
def regularEval {ι : Type} [Fintype ι] (b : RegularFunction T ι) (t : ι → ℂ) : ℂ :=
  letI := T.topology
  b.val (parameterPoint T t)

/-! ### The compact chart and rational families -/

variable (T B)

/-- The maximal compact subgroup `K = GL_N(O_F)`. -/
abbrev maximalCompact (N : ℕ) : Subgroup (GeneralLinear N F.Carrier) :=
  GeneralLinearGroup.integralSubgroup (Fin N) T.Integers

/-- The fixed chart space of the compact picture: all functions `K → π_1 ⊗ ⋯ ⊗ π_m`. -/
abbrev CompactChart (π : Blocks.{uF, uV} T B) : Type (max uF uV) :=
  maximalCompact T N → BlockTensor T B π

variable {T B}

/-- Restriction to `K`, which identifies `I(π, s)` with a space of functions on `K` that
does not depend on `s`. -/
def compactRestriction {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ} :
    induced T B π s →ₗ[ℂ] CompactChart T B π where
  toFun f k := inducedEval f k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A rational presentation of a family of intertwining maps
`A(t) : I(π, θ t) → I(π', θ' t)`, `t ∈ ℂ^ι`, along parameter maps `θ`, `θ'`. It consists
of a denominator `den`, a regular function in the sense of the Library's unramified operator
families (a Laurent polynomial in the `q^{-t_i}`) that does not vanish at some `t`; actual
intertwining numerators `num t`; and a numerator family on the fixed compact chart, polynomial
in the sense of `UnramifiedOperatorFamily.IsPolynomialOperatorOn`, through which `num t` acts
on restrictions to `K`. The family presented is `A(t) = den(χ_t)⁻¹ • num t` wherever
`den(χ_t) ≠ 0`. -/
structure RationalFamily {ι : Type} [Fintype ι] {B' : BlockShape N} (π : Blocks.{uF, uV} T B)
    (π' : Blocks.{uF, uV} T B') (θ : (ι → ℂ) → Fin B.length → ℂ)
    (θ' : (ι → ℂ) → Fin B'.length → ℂ) where
  /-- The denominator, a regular function of the parameter character. -/
  den : RegularFunction T ι
  den_ne_zero : ∃ t, regularEval T den t ≠ 0
  /-- The numerator on the compact chart, at every parameter character. -/
  chartNumerator : ParameterCharacter T ι → CompactChart T B π →ₗ[ℂ] CompactChart T B' π'
  chartNumerator_polynomial :
    letI := T.topology
    IsPolynomialOperatorOn (Set.univ : Set (unramifiedCharacters (parameterNorms T ι)))
      (fun χ => chartNumerator χ.val)
  /-- The numerator at `t`, an actual intertwining map `I(π, θ t) → I(π', θ' t)`. -/
  num : ∀ t, InducedMap T B π (θ t) π' (θ' t)
  chart : ∀ (t : ι → ℂ) (f : induced T B π (θ t)),
    compactRestriction (num t f) = chartNumerator (parameterPoint T t) (compactRestriction f)

namespace RationalFamily

variable {ι : Type} [Fintype ι] {B' : BlockShape N} {π : Blocks.{uF, uV} T B}
  {π' : Blocks.{uF, uV} T B'} {θ : (ι → ℂ) → Fin B.length → ℂ}
  {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- The denominator `den(χ_t)` of a presentation at `t`. -/
def denAt (P : RationalFamily π π' θ θ') (t : ι → ℂ) : ℂ :=
  regularEval T P.den t

/-- The denominator of a presentation does not vanish at `t`. -/
def IsRegularAt (P : RationalFamily π π' θ θ') (t : ι → ℂ) : Prop :=
  P.denAt t ≠ 0

/-- The value `den(χ_t)⁻¹ • num t` of a presentation at `t`. -/
def value (P : RationalFamily π π' θ θ') (t : ι → ℂ) : InducedMap T B π (θ t) π' (θ' t) :=
  (P.denAt t)⁻¹ • P.num t

/-- The Library's continuation data of the compact-chart family
`χ ↦ den(χ)⁻¹ • chartNumerator χ` on the characters where `den` does not vanish. -/
def continuationData (P : RationalFamily π π' θ θ') :
    letI := T.topology
    RationalOperatorContinuationData
      {χ : unramifiedCharacters (parameterNorms T ι) | P.den.val χ ≠ 0}
      (fun χ => (P.den.val χ.val)⁻¹ • P.chartNumerator χ.val) :=
  letI := T.topology
  { denominator := P.den
    denominator_nonzero := fun χ => χ.property
    numerator := P.chartNumerator
    polynomial := P.chartNumerator_polynomial
    clears := fun χ => by rw [smul_smul, mul_inv_cancel₀ χ.property, one_smul] }

/-- On the compact chart, the value of a presentation at a regular `t` is the Library's
continued operator of `continuationData` at the parameter character `χ_t`. -/
theorem compactRestriction_value (P : RationalFamily π π' θ θ') {t : ι → ℂ}
    (ht : P.IsRegularAt t) (f : induced T B π (θ t)) :
    letI := T.topology
    compactRestriction (P.value t f) =
      P.continuationData.continuedOperator ⟨parameterPoint T t, ht⟩ (compactRestriction f) := by
  let := T.topology
  change compactRestriction ((P.denAt t)⁻¹ • P.num t f) =
    (P.denAt t)⁻¹ • P.chartNumerator (parameterPoint T t) (compactRestriction f)
  rw [map_smul, P.chart]

end RationalFamily

section Families

variable {ι : Type} [Fintype ι] {B' : BlockShape N} {π : Blocks.{uF, uV} T B}
  {π' : Blocks.{uF, uV} T B'} {θ : (ι → ℂ) → Fin B.length → ℂ}
  {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- A family characterized by a property `IsPresentation` of its presentations is
holomorphic at `t` if some presentation with that property has nonvanishing
denominator at `t`. -/
def IsHolomorphicAt (IsPresentation : RationalFamily π π' θ θ' → Prop) (t : ι → ℂ) : Prop :=
  ∃ P, IsPresentation P ∧ P.IsRegularAt t

/-- `A` is a value at `t` of the family characterized by `IsPresentation`: it is
`den(χ_t)⁻¹ • num t` for a presentation with that property that is regular at `t`. -/
def IsValueAt (IsPresentation : RationalFamily π π' θ θ' → Prop) (t : ι → ℂ)
    (A : InducedMap T B π (θ t) π' (θ' t)) : Prop :=
  ∃ P, IsPresentation P ∧ P.IsRegularAt t ∧ A = P.value t

variable {κ : Type} [Fintype κ]

/-- Restriction of a family along a continuous parameter map `θ₀ : ℂ^κ → ℂ^ι`: `Q`
presents `t ↦ A(θ₀ t)` for the family `A` presented by `P₀` when the points `t` with
`den₀(χ_{θ₀ t}) ≠ 0` are dense and the two presentations agree after clearing
denominators at every `t`. -/
def IsRestrictionOf (θ₀ : (κ → ℂ) → ι → ℂ) (P₀ : RationalFamily π π' θ θ')
    (Q : RationalFamily π π' (fun t => θ (θ₀ t)) (fun t => θ' (θ₀ t))) : Prop :=
  Continuous θ₀ ∧ Dense {t | P₀.denAt (θ₀ t) ≠ 0} ∧
    ∀ t, P₀.denAt (θ₀ t) • Q.num t = Q.denAt t • P₀.num (θ₀ t)

/-- The presentations of the restriction along `θ₀` of the family characterized by
`IsPresentation`. -/
def IsRestrictedPresentation (IsPresentation : RationalFamily π π' θ θ' → Prop)
    (θ₀ : (κ → ℂ) → ι → ℂ)
    (Q : RationalFamily π π' (fun t => θ (θ₀ t)) (fun t => θ' (θ₀ t))) : Prop :=
  ∃ P₀, IsPresentation P₀ ∧ IsRestrictionOf θ₀ P₀ Q

end Families

/-! ### The standard intertwining integral -/

variable (B)

/-- The pairs of blocks `i' < j'` of `σB` whose order `σ⁻¹` reverses. They index the
blocks of `N_σ = U_{σB} ∩ w U⁻ w⁻¹`, the domain of the intertwining integral. -/
abbrev InvertedPair (σ : Equiv.Perm (Fin B.length)) :=
  {ij : (permutedShape B σ).UpperPair // σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1}

/-- The coordinates of `N_σ`: one entry for every position of every inverted pair. -/
abbrev InversionCoordinates (σ : Equiv.Perm (Fin B.length)) :=
  Σ ij : InvertedPair B σ,
    Fin ((permutedShape B σ).size ij.1.1.1) × Fin ((permutedShape B σ).size ij.1.1.2)

/-- The element `1 + X` of `N_σ` whose inverted blocks have the given coordinates. -/
def inversionRadical (σ : Equiv.Perm (Fin B.length))
    (x : InversionCoordinates B σ → F.Carrier) : GeneralLinear N F.Carrier :=
  (permutedShape B σ).radicalMatrix F.Carrier fun ij a b =>
    if h : σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1 then x ⟨⟨ij, h⟩, (a, b)⟩ else 0

/-- The exponent `d_j(τ) = #{k : j < k, τ k < τ j}`, the number of inversions of `τ` with
smaller entry `j`. -/
def titsExponent {n : ℕ} (τ : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun k => j < k ∧ τ k < τ j).card

variable (F) in
/-- The diagonal sign matrix `diag((-1)^{d_1(τ)}, …, (-1)^{d_n(τ)})`. -/
def titsSign {n : ℕ} (τ : Equiv.Perm (Fin n)) : GeneralLinear n F.Carrier where
  val := Matrix.diagonal fun j => (-1 : F.Carrier) ^ titsExponent τ j
  inv := Matrix.diagonal fun j => (-1 : F.Carrier) ^ titsExponent τ j
  val_inv := by simp [Matrix.diagonal_mul_diagonal, ← mul_pow]
  inv_val := by simp [Matrix.diagonal_mul_diagonal, ← mul_pow]

variable (F) in
/-- The Tits lift `t(τ)` of a permutation `τ` of the coordinates: `t(τ) e_j = (-1)^{d_j(τ)}
e_{τ j}`. It is the product along a reduced word of `τ` of the matrices
`x_α(1) x_{-α}(-1) x_α(1)`, equal to `[[0, 1], [-1, 0]]` in the coordinates of the simple
root `α`. -/
def titsLift {n : ℕ} (τ : Equiv.Perm (Fin n)) : GeneralLinear n F.Carrier :=
  permutation n F.Carrier τ * titsSign F τ

/-- The Weyl representative `w_σ`, the Tits lift of the coordinate permutation moving
block `j` of `B` onto block `σ j` of `σB`; it conjugates the block Levi of `B` onto that
of `σB`. -/
def weylRepresentative (σ : Equiv.Perm (Fin B.length)) : GeneralLinear N F.Carrier :=
  titsLift F (B.blockPermutation σ⁻¹)

/-! ### The Library's Levi-twisted model of `I(π, s)` -/

variable (T)

/-- `F` with the topology of `T` is a topological ring. -/
theorem isTopologicalRing :
    letI := T.topology
    IsTopologicalRing F.Carrier := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  infer_instance

/-- `π_1[s_1] ⊗ ⋯ ⊗ π_m[s_m]`, a smooth representation of the block Levi
`GL_{N_1}(F) × ⋯ × GL_{N_m}(F)`. -/
def leviTensor (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ) :
    letI := T.topology
    SmoothRep.{0, uF, uV} ℂ (B.Levi F.Carrier) :=
  letI := T.topology
  FiniteTensor.externalFunctor.obj (twistedBlocks T B π s)

/-- `π[s]` transported to the block diagonal matrix subgroup `M ⊆ GL_N(F)`, the Levi of the
Library's semidirect decomposition `B.generalSemidirectDecomposition` of the parabolic. -/
def embeddedInducing (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ) :
    letI := T.topology
    SmoothRep.{0, uF, uV} ℂ (B.leviSubgroup F.Carrier) :=
  letI := T.topology
  letI := isTopologicalRing T
  (Parabolic.productToEmbeddedLevi B).obj (leviTensor T B π s)

/-- The Library's Levi-inflated inducing action, twisted by the Haar half-modulus of the
Levi on the radical, is the block inducing action twisted by `δ_P^{1/2}`; this is the
proved modulus comparison `Parabolic.generalLinearModulusCompatibility`. -/
theorem leviInflatedInducing_eq (X : letI := T.topology
      SmoothRep.{0, uF, uV} ℂ (B.Levi F.Carrier)) :
    letI := T.topology
    letI := isTopologicalRing T
    letI := T.fieldT2
    letI := T.generalLinearLocallyCompactSpace N
    letI := T.generalLinearNonarchimedean N
    Plancherel.leviInflatedInducingRepresentation B.generalSemidirectDecomposition
        (B.isClosed_unipotentSubgroup F.Carrier) ((Parabolic.productToEmbeddedLevi B).obj X) =
      twist (T.parabolicHalfModulus B) (X.representation.comp (B.leviProjection F.Carrier)) := by
  let := T.topology
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace N
  let := T.generalLinearNonarchimedean N
  have hM := B.generalLeviModulus_eq (T.leviModulus B)
    (Parabolic.generalLinearModulusCompatibility F T B)
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  change ((HaarModulus.closedHalfCharacter (B.unipotentSubgroup F.Carrier)
      (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
      B.generalSemidirectDecomposition.levi_le_normalizer
      (B.generalSemidirectDecomposition.projection g) : ℂˣ) : ℂ) •
        X.representation (B.leviProjection F.Carrier (B.leviAsParabolic F.Carrier
          (B.generalSemidirectDecomposition.projection g))) v =
      (T.parabolicHalfModulus B g : ℂ) • X.representation (B.leviProjection F.Carrier g) v
  rw [B.generalSemidirectDecomposition_projection]
  unfold HaarModulus.closedHalfCharacter
  rw [hM]
  change (T.leviHalfModulus B ((B.leviEquiv F.Carrier).symm
      (B.leviEquiv F.Carrier (B.leviProjection F.Carrier g))) : ℂ) •
        X.representation ((B.leviEquiv F.Carrier).symm
          (B.leviEquiv F.Carrier (B.leviProjection F.Carrier g))) v = _
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- The identity of carriers is an equivalence between the inducing action of `I(π, s)` and
the Library's Levi-inflated inducing action of `embeddedInducing π s`. -/
def leviTwistedInducingEquiv (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ) :
    letI := T.topology
    letI := isTopologicalRing T
    letI := T.fieldT2
    letI := T.generalLinearLocallyCompactSpace N
    letI := T.generalLinearNonarchimedean N
    (twist (T.parabolicHalfModulus B)
      ((leviTensor T B π s).representation.comp (B.leviProjection F.Carrier))).Equiv
      (Plancherel.leviInflatedInducingRepresentation B.generalSemidirectDecomposition
        (B.isClosed_unipotentSubgroup F.Carrier) (embeddedInducing T B π s)) :=
  letI := T.topology
  letI := isTopologicalRing T
  letI := T.fieldT2
  letI := T.generalLinearLocallyCompactSpace N
  letI := T.generalLinearNonarchimedean N
  Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun g => by
    have h : Plancherel.leviInflatedInducingRepresentation B.generalSemidirectDecomposition
        (B.isClosed_unipotentSubgroup F.Carrier) (embeddedInducing T B π s) =
          twist (T.parabolicHalfModulus B)
            ((leviTensor T B π s).representation.comp (B.leviProjection F.Carrier)) :=
      leviInflatedInducing_eq T B (leviTensor T B π s)
    rw [h]
    rfl

variable {T B}

/-- An element of `I(π, s)` as an element of the Library's Levi-twisted induction
`DynamicNormalization.leviTwistedInductionFunctor` of `embeddedInducing π s`, with the same
underlying function. -/
def toLeviTwisted {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ} (f : induced T B π s) :
    letI := T.topology
    letI := isTopologicalRing T
    letI := T.fieldT2
    letI := T.generalLinearLocallyCompactSpace N
    letI := T.generalLinearNonarchimedean N
    (Aubert.General.DynamicNormalization.leviTwistedInductionFunctor
      B.generalSemidirectDecomposition (B.isClosed_unipotentSubgroup F.Carrier)).obj
        (embeddedInducing T B π s) :=
  letI := T.topology
  letI := isTopologicalRing T
  letI := T.fieldT2
  letI := T.generalLinearLocallyCompactSpace N
  letI := T.generalLinearNonarchimedean N
  Induction.smoothInducedEquiv (B.parabolic F.Carrier) (leviTwistedInducingEquiv T B π s) f

/-! ### The standard intertwining integral -/

variable (F B) in
/-- The Weyl-conjugated target radical `U' = w_σ⁻¹ U_{σB} w_σ`. The parabolic
`w_σ⁻¹ P_{σB} w_σ` has the same Levi as `P_B`, and the Library's standard integral
`∫_{(U ∩ U') \ U'} f(u' g) du'` is the integral of Waldspurger's `J_{P'|P}` for it. -/
def targetRadical (σ : Equiv.Perm (Fin B.length)) : Subgroup (GeneralLinear N F.Carrier) :=
  ((permutedShape B σ).unipotentSubgroup F.Carrier).map
    (MulAut.conj (weylRepresentative B σ)⁻¹).toMonoidHom

theorem inversionRadical_mem (σ : Equiv.Perm (Fin B.length))
    (x : InversionCoordinates B σ → F.Carrier) :
    inversionRadical B σ x ∈ (permutedShape B σ).unipotentSubgroup F.Carrier :=
  ⟨_, (permutedShape B σ).radicalMatrix_mem_unipotentRadical F.Carrier _, rfl⟩

variable (B) in
/-- The class in `(U ∩ U') \ U'` of `w_σ⁻¹ n(x) w_σ`, where `n(x) ∈ N_σ` has inversion
coordinates `x`. -/
def inversionQuotientPoint (σ : Equiv.Perm (Fin B.length))
    (x : InversionCoordinates B σ → F.Carrier) :
    StandardIntertwining.QuotientSpace (U := B.unipotentSubgroup F.Carrier)
      (targetRadical F B σ) :=
  Induction.quotientMap _
    ⟨(MulAut.conj (weylRepresentative B σ)⁻¹) (inversionRadical B σ x),
      Subgroup.mem_map_of_mem _ (inversionRadical_mem σ x)⟩

variable (T B) in
/-- The quotient measure on `(U ∩ U') \ U'` from the inversion coordinates: the image of the
product of the measure `μ` over the coordinates of `N_σ`, on the Borel sets of the quotient
topology. -/
def inversionMeasure [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)
    (σ : Equiv.Perm (Fin B.length)) :
    letI := T.topology
    letI : MeasurableSpace (StandardIntertwining.QuotientSpace
      (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
    Measure (StandardIntertwining.QuotientSpace (U := B.unipotentSubgroup F.Carrier)
      (targetRadical F B σ)) :=
  letI := T.topology
  letI : MeasurableSpace (StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
  Measure.map (inversionQuotientPoint B σ) (Measure.pi fun _ : InversionCoordinates B σ => μ)

/-- `A` is the standard intertwining integral at `s`, in the Library's sense:
`StandardIntertwining.HasIntegral` for the semidirect decomposition of the block parabolic,
the target radical `U' = w_σ⁻¹ U_{σB} w_σ`, the inducing representation `π[s]` on the
embedded Levi, the quotient measure `inversionMeasure`, the source function `f` in the
Library's Levi-twisted model and the representing function `g ↦ (A f)(w_σ g)`, read through
the reindexing `⊗_j V_j ≃ ⊗_i V_{σ⁻¹ i}`. Since `w_σ U' w_σ⁻¹ = U_{σB}`, this says
`(A f)(g) = ∫_{N_σ} f(w_σ⁻¹ n g) dn` weakly. -/
def IsIntertwiningIntegral [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)
    (σ : Equiv.Perm (Fin B.length)) (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)
    (A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)) : Prop :=
  letI := T.topology
  letI := isTopologicalRing T
  letI := T.fieldT2
  letI := T.generalLinearLocallyCompactSpace N
  letI := T.generalLinearNonarchimedean N
  letI : MeasurableSpace (StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
  ∀ f : induced T B π s,
    StandardIntertwining.HasIntegral B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (targetRadical F B σ)
      (embeddedInducing T B π s) (inversionMeasure T B μ σ) (toLeviTwisted f)
      (fun g => (PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ).symm
        (inducedEval (A f) (weylRepresentative B σ * g)))

/-- `P` presents MW's unnormalized operator `M(σ, π, ·)`, with intertwining integrals for
the measure `μ`: for some real `c`, at every `s` with `Re(s_i - s_j) > c` for all
`(i, j) ∈ inv(σ)`, the denominator does not vanish and the value is the convergent
intertwining integral. -/
def IsUnnormalizedPresentation [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)
    (σ : Equiv.Perm (Fin B.length)) (π : Blocks.{uF, uV} T B)
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)) : Prop :=
  ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
    (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1 - s ij.2).re) →
      P.IsRegularAt s ∧ IsIntertwiningIntegral μ σ π s (P.value s)

end Langlands.NormalizedIntertwining
