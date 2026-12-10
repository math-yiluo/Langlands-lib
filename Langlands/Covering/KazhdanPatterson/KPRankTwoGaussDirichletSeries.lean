import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussSumWellDefinedStatement
import Langlands.Covering.KazhdanPatterson.KPPartialHeckeFactor

/-! # The Dirichlet series of restricted Gauss sums in §II.3 -/

noncomputable section

set_option autoImplicit false

open Langlands.GaloisCohomology (mem_unitsPow unitsPow)
open Langlands.Global
open scoped NumberField

universe u

namespace Langlands.KazhdanPatterson

variable {K : Type u} [Field K] [NumberField K]
variable {S : Finset (FinitePlace K)} {n : ℕ}

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- The product of the local power groups at the finite places of `S` and at infinity. -/
abbrev KPGaussLocalPowerGroup (K : Type u) [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (n : ℕ) :=
  ((v : ↥S) → unitsPow (FiniteCompletion K v.val) n) ×
    ((w : InfinitePlace K) → unitsPow (InfiniteCompletion K w) n)

/-- The components of a field unit that is an `n`-th power at the specified places. -/
def kpGaussLocalPowerDiagonal (a : kpGaussLocallyNthPowers S n) :
    KPGaussLocalPowerGroup K S n :=
  let ha := Subgroup.mem_inf.mp a.property
  (fun v => ⟨Units.map (algebraMap K (FiniteCompletion K v.val)).toMonoidHom a.val,
    Subgroup.mem_iInf.mp ha.1 v⟩,
   fun w => ⟨Units.map (algebraMap K (InfiniteCompletion K w)).toMonoidHom a.val,
    Subgroup.mem_iInf.mp ha.2 w⟩)

/-- The quasicharacter `φ` on p. 131, trivial on diagonal `Uₙ(𝔄)`. -/
structure KPGaussSeriesCharacter (K : Type u) [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (n : ℕ) where
  localCharacter : KPGaussLocalPowerGroup K S n →ₜ* ℂˣ
  trivial_on_units : ∀ a : kpGaussModulusUnits S n,
    localCharacter (kpGaussLocalPowerDiagonal
      ⟨Units.map (algebraMap (R[K, S]) K).toMonoidHom a.val, a.property⟩) = 1

/-- Evaluate `φ` on a field element in the indicated local power groups. -/
def KPGaussSeriesCharacter.onDiagonal (φ : KPGaussSeriesCharacter K S n)
    (a : kpGaussLocallyNthPowers S n) : ℂˣ :=
  φ.localCharacter (kpGaussLocalPowerDiagonal a)

private def asNthPower {L : Type u} [Field L] (n : ℕ) (a : Lˣ) : unitsPow L n :=
  ⟨a ^ n, mem_unitsPow.mpr ⟨a, rfl⟩⟩

/-- The Hecke character `φ₁ⁿ` on p. 131. Its local factors on `S` and at infinity
    multiply to the pullback of `φ` by the local `n`-th power maps. -/
def KPGaussSeriesCharacter.IsHeckeExtension (φ : KPGaussSeriesCharacter K S n)
    (χ : HeckeCharacter K) : Prop := by
  classical
  exact (∀ v ∉ S, χ.IsUnramifiedAt v) ∧
    ∀ (a : (v : ↥S) → (FiniteCompletion K v.val)ˣ)
      (b : (w : InfinitePlace K) → (InfiniteCompletion K w)ˣ),
      (∏ v : ↥S, χ.finiteComponent v.val (a v)) *
          (∏ w : InfinitePlace K, χ.infiniteComponent w (b w)) =
        φ.localCharacter (fun v => asNthPower n (a v), fun w => asNthPower n (b w))

/-- A nonzero `S`-integer that is an `n`-th power at `S` and at infinity. -/
abbrev KPGaussModulus (K : Type u) [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (n : ℕ) :=
  {c : Kˣ // (c : K) ∈ R[K, S] ∧ c ∈ kpGaussLocallyNthPowers S n}

/-- The underlying `S`-integer of a modulus. -/
def KPGaussModulus.toSInteger (c : KPGaussModulus K S n) : R[K, S] :=
  ⟨c.val, c.property.1⟩

theorem KPGaussModulus.toSInteger_ne_zero (c : KPGaussModulus K S n) :
    c.toSInteger ≠ 0 :=
  fun h => c.val.ne_zero (congrArg (fun a : R[K, S] => (a : K)) h)

/-- Two moduli have the same class when their quotient is a diagonal element of
    `Uₙ(𝔄)`. This is the restriction of the group quotient relation on `Kˣ`. -/
def kpGaussModulusSetoid (K : Type u) [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (n : ℕ) : Setoid (KPGaussModulus K S n) :=
  Setoid.ker fun c =>
    (QuotientGroup.mk c.val : Kˣ ⧸
      (kpGaussModulusUnits S n).map (Units.map (algebraMap (R[K, S]) K).toMonoidHom))

/-- The index set in the sum on p. 131. -/
abbrev KPGaussModulusClass (K : Type u) [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (n : ℕ) :=
  Quotient (kpGaussModulusSetoid K S n)

/-- A choice, at the selected modulus in each class, of representatives for
    the quotient units satisfying the additive conductor bound for `ψ`. In the source
    `ψ` is the character `e₀` of pp. 129–131. -/
abbrev KPGaussRepresentativeFamily (ψ : AddChar (Adeles K) Circle)
    (S : Finset (FinitePlace K)) (n : ℕ) (X : R[K, S]) :=
  (c : KPGaussModulusClass K S n) →
    {T : Finset R[K, S] // IsKPRestrictedGaussRepresentativeSet ψ S (X : K) c.out.toSInteger T}

variable [NeZero n]

/-- The term `g_𝔄(ε,X,c) φ(c)` on p. 131, using the chosen representatives. -/
def kpGaussDirichletTerm (hζ : (primitiveRoots n K).Nonempty)
    (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle)
    (X : R[K, S]) (φ : KPGaussSeriesCharacter K S n)
    (T : KPGaussRepresentativeFamily ψ S n X) (c : KPGaussModulusClass K S n) : ℂ :=
  kpRestrictedGaussSum hζ ε ψ S (X : K) c.out.toSInteger c.out.toSInteger_ne_zero (T c).val *
    (φ.onDiagonal ⟨c.out.val, c.out.property.2⟩ : ℂ)

/-- The meromorphic finite Hecke `L`-function with all finite places included. -/
def kpGaussFiniteHeckeLFunction (χ : HeckeCharacter K) : ℂ → ℂ :=
  toMeromorphicNFOn ((exists_meromorphic_partialHeckeEulerProduct χ).choose_spec.choose ∅)
    Set.univ

/-- Evaluation of the series `ψ_𝔄⁰(φ,ε,X)` of p. 131 on supplied data: a number field with
    a primitive `n`-th root of unity, an additive character `ψ`, a representative family `T`
    and a Hecke extension of `φ`.
    It gives the source series in the setting of pp. 128–131: `K` is totally imaginary,
    the finite places outside `S` do not divide `n`, the ring of `S`-integers is
    principal, `ε` is injective and `ψ` is the character `e₀`, which satisfies
    `IsKPRankTwoGaussAdditiveCharacter ψ S`. In that setting
    `KPRankTwoGaussSumWellDefinedStatement` asserts the facts that make each term independent
    of `T` and of the choice of modulus in its class.
    The finite `L`-factor is `L_f(1 - n, χ⁻¹)`, the factor used in the proof of
    Theorem II.3.3 on pp. 139–140. It differs from the factor `L_f(1, χ)` printed on p. 131.
    The value is the source value when the terms are summable and the finite `L`-factor is
    regular at `1 - n`. -/
def kpGaussDirichletSeries (hζ : (primitiveRoots n K).Nonempty)
    (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle)
    (X : R[K, S]) (φ : KPGaussSeriesCharacter K S n)
    (T : KPGaussRepresentativeFamily ψ S n X)
    (χ : {χ : HeckeCharacter K // φ.IsHeckeExtension χ}) : ℂ :=
  (∑' c : KPGaussModulusClass K S n, kpGaussDirichletTerm hζ ε ψ X φ T c) *
    kpGaussFiniteHeckeLFunction χ.val⁻¹ (1 - (n : ℂ))

end Langlands.KazhdanPatterson
