import Langlands.Automorphic.Unramified.CyclicTransferStatement
import Langlands.Automorphic.Unramified.WeakInduction
import Langlands.Automorphic.HeckeDeterminantTwistStatement
import Langlands.Automorphic.LocalDeterminantCharacter
import Langlands.Global.CompletionPadic
import Langlands.Representation.RankinSelberg.RationalContinuation

/-!
# Twisted pair logarithmic series of unramified spectra and their limits at `s = 1`

For two spectral systems `s`, `t` over a number field `F`, a twist `ζ : FinitePlace F → ℂ`
and a finite set `S` of finite places containing both exceptional sets, the double series

`∑_{v ∉ S} ∑_{k ≥ 1} ζ_v^k tr(A_v^k) tr(B_v^(-k)) q_v^(-kσ) / k`

is the logarithm of the partial Euler product `L^S(σ, (s ⊗ ζ) × t^∨)`, `A_v`, `B_v` being the
spectra of `s` and `t` at `v`. Three proposition definitions describe its behaviour as real
`σ` decreases to `1`, after division by `log (1 / (σ - 1))`: the self-pair of a cuspidal
class (Jacquet–Shalika); the sum of the twists of the self-pair by all powers of the
character of a cyclic extension of prime degree, for a cuspidal class with a cuspidal weak
base change (Arthur–Clozel); and a twisted self-pair of a weak induction of a Hecke character
(Hecke, Artin). See the paired Markdown for the sources and the scope. No proof is given here.
-/

noncomputable section

set_option autoImplicit false

open Filter Topology

universe u uE uD uE' uV uW

namespace Langlands.Global

open Langlands.Unramified
open Automorphic (CuspidalOperatorRealization OperatorRealization)

namespace SpectralPairLog

variable {F : Type u} [Field F] [NumberField F]

/-- The residue cardinality `q_v` of the finite place `v`. -/
abbrev residueCard (v : FinitePlace F) : ℕ :=
  (CompletionPadic.padicField v).canonicalTopologicalData.residueCardinality

/-- `tr(A_v^(-k))`, the sum of the `k`-th powers of the inverses of the eigenvalues of the
system at `v`. -/
def dualPowerTrace {n : ℕ} (s : SpectralSystem (FinitePlace F) n) (v : FinitePlace F)
    (hv : v ∉ s.exceptional) (k : ℕ) : ℂ :=
  Eigenvalues.powerTrace ((s.eigenvalues v hv).map fun z => z⁻¹) k

/-- The term `ζ_v^k tr(A_v^k) tr(B_v^(-k)) q_v^(-kσ) / k`, `k = n + 1`, of the twisted pair
logarithmic series of `s` and `t` at the place `v ∉ S`. -/
def term {n m : ℕ} (s : SpectralSystem (FinitePlace F) n)
    (t : SpectralSystem (FinitePlace F) m) (ζ : FinitePlace F → ℂ) {S : Finset (FinitePlace F)}
    (hs : s.exceptional ⊆ S) (ht : t.exceptional ⊆ S)
    (x : {v : FinitePlace F // v ∉ S} × ℕ) (σ : ℂ) : ℂ :=
  ζ x.1.1 ^ (x.2 + 1) * s.powerTrace x.1.1 (fun h => x.1.2 (hs h)) (x.2 + 1) *
      dualPowerTrace t x.1.1 (fun h => x.1.2 (ht h)) (x.2 + 1) *
      RankinSelberg.spectralPoint (residueCard x.1.1) σ ^ (x.2 + 1) /
    ((x.2 : ℂ) + 1)

/-- The twisted pair logarithmic series, the sum of `term` over all places outside `S` and
all powers. -/
def series {n m : ℕ} (s : SpectralSystem (FinitePlace F) n)
    (t : SpectralSystem (FinitePlace F) m) (ζ : FinitePlace F → ℂ) {S : Finset (FinitePlace F)}
    (hs : s.exceptional ⊆ S) (ht : t.exceptional ⊆ S) (σ : ℂ) : ℂ :=
  ∑' x : {v : FinitePlace F // v ∉ S} × ℕ, term s t ζ hs ht x σ

/-- The series at the real point `σ`, divided by `log (1 / (σ - 1))`. -/
def normalized {n m : ℕ} (s : SpectralSystem (FinitePlace F) n)
    (t : SpectralSystem (FinitePlace F) m) (ζ : FinitePlace F → ℂ) {S : Finset (FinitePlace F)}
    (hs : s.exceptional ⊆ S) (ht : t.exceptional ⊆ S) (σ : ℝ) : ℂ :=
  series s t ζ hs ht σ / (Real.log (1 / (σ - 1)) : ℂ)

/-- The twist by a Hecke character `μ` of `F`: its value `μ_v(ϖ_v)` at the canonical
uniformizer of the completion at `v`. -/
def heckeTwist (μ : HeckeCharacter F) (v : FinitePlace F) : ℂ :=
  ((μ.finiteUniformizerValue v : ℂˣ) : ℂ)

end SpectralPairLog

open SpectralPairLog

/-- **Jacquet–Shalika II, Theorem 4.1**, the self-pair, in the language of spectral systems.
For a cuspidal realization `T` of `GL_(r+1)` over a number field and a spectral system `s`
attached to its class, the untwisted pair logarithmic series of `s` with itself, divided by
`log (1 / (σ - 1))`, tends to `1` as `σ → 1⁺`, for every finite set `S` of places containing
the exceptional set of `s` and some finite set `S₀`. -/
def CuspidalSelfPairLogLimitStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)
    (T : CuspidalOperatorRealization F r) (s : SpectralSystem (FinitePlace F) (r + 1)),
    CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{u, uV} T.isoClass s →
    ∃ S₀ : Finset (FinitePlace F), ∀ (S : Finset (FinitePlace F)) (hs : s.exceptional ⊆ S),
      S₀ ⊆ S → Tendsto (normalized s s (fun _ => 1) hs hs) (𝓝[>] 1) (𝓝 1)

/-- **Arthur–Clozel, Chapter III, (2.1)–(2.3) and Lemma 4.3**, in logarithmic form. Let `D/E`
be a cyclic extension of number fields of prime degree `p`, `η` a Hecke character of `E` with
kernel the norm image of the idele classes of `D`, `S₀` a cuspidal realization over `E` of
which the cuspidal realization `S` over `D` is a weak base change, and `T₀` the determinant
twist of `S₀` by a Hecke character `ψ`. For a spectral system `s` attached to `T₀`, the sum
over `0 ≤ e < p` of the pair logarithmic series of `s` with itself twisted by `η^e`, divided by
`log (1 / (σ - 1))`, tends to `1` as `σ → 1⁺`, for every finite set `S'` of places containing
the exceptional set of `s` and some finite set `S'₀`. -/
def CyclicBaseChangeTwistSumPairLogLimitStatement : Prop :=
  ∀ (E : Type uE) (D : Type uD) [Field E] [NumberField E] [Field D] [NumberField D]
    [Algebra E D] [IsGalois E D] [IsCyclic (D ≃ₐ[E] D)]
    [CompactSpace (AdeleQuotient E)] [CompactSpace (AdeleQuotient D)],
    (Module.finrank E D).Prime →
    ∀ η : HeckeCharacter E, η.HasNormKernel D →
    ∀ (r : ℕ) (S₀ T₀ : CuspidalOperatorRealization E r) (S : CuspidalOperatorRealization D r)
      (ψ : HeckeCharacter E),
      CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{uE, uD, uV, uW}
        S.isoClass S₀.isoClass →
      OperatorRealization.IsDeterminantMultiple ψ S₀.realization T₀.realization →
    ∀ s : SpectralSystem (FinitePlace E) (r + 1),
      CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{uE, uV} T₀.isoClass s →
      ∃ S'₀ : Finset (FinitePlace E), ∀ (S' : Finset (FinitePlace E)) (hs : s.exceptional ⊆ S'),
        S'₀ ⊆ S' →
        Tendsto (fun σ : ℝ => ∑ e ∈ Finset.range (Module.finrank E D),
            normalized s s (fun v => heckeTwist η v ^ e) hs hs σ) (𝓝[>] 1) (𝓝 1)

/-- **Weak inductions of Hecke characters** (Hecke, Artin): let `E'/E` be an extension of
number fields, `χ` a Hecke character of `E'`, `μ` a Hecke character of `E` of finite order and
`t` a spectral system over `E` weakly induced from `χ`. For every finite set `S` of places
containing the exceptional set of `t` and some finite set `S₀`, the pair logarithmic series of
`t` with itself twisted by `μ` converges absolutely for real `σ > 1`, and after division by
`log (1 / (σ - 1))` it tends, as `σ → 1⁺`, to a natural number: the order of the pole at
`s = 1` of `L^S(s, (Ind χ ⊗ μ) × (Ind χ)^∨)`, which has no zero there. -/
def WeakInductionTwistedPairLogLimitStatement : Prop :=
  ∀ (E : Type uE) (E' : Type uE') [Field E] [NumberField E] [Field E'] [NumberField E']
    [Algebra E E'] (χ : HeckeCharacter E') (μ : HeckeCharacter E), μ.HasFiniteOrder →
    ∀ (n : ℕ) (t : SpectralSystem (FinitePlace E) n), t.IsWeakInductionOf χ →
    ∃ S₀ : Finset (FinitePlace E), ∀ (S : Finset (FinitePlace E)) (ht : t.exceptional ⊆ S),
      S₀ ⊆ S →
      (∀ σ : ℝ, 1 < σ → Summable fun x => term t t (heckeTwist μ) ht ht x σ) ∧
        ∃ N : ℕ, Tendsto (normalized t t (heckeTwist μ) ht ht) (𝓝[>] 1) (𝓝 (N : ℂ))

end Langlands.Global
