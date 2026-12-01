# Twisted pair logarithmic series of unramified spectra and their limits at `s = 1`

Module `Langlands.Global.Factors.SpectralPairLogLimitStatement`. It defines the twisted pair
logarithmic series of two spectral systems over a number field and states three propositions
about its behaviour as the real variable decreases to `1`. Nothing is proved here: the three
propositions are definitions of type `Prop`.

## Definitions (namespace `Langlands.Global.SpectralPairLog`)

Let `F` be a number field, `s`, `t` spectral systems over `F` of ranks `n`, `m`
(`Langlands.Unramified.SpectralSystem (FinitePlace F) n`), `ζ : FinitePlace F → ℂ` a twist, and
`S` a finite set of finite places containing the exceptional sets of `s` and of `t`. Write
`A_v`, `B_v` for the spectra (multisets of nonzero complex numbers) of `s` and `t` at `v ∉ S`.

- `residueCard v`: the residue cardinality `q_v` of the canonical p-adic completion at `v`
  (the same number as `CuspidalPairFunctionalEquation.residueCardinality v`).
- `dualPowerTrace t v hv k = tr(B_v^(-k))`, the sum of the `k`-th powers of the inverses of the
  eigenvalues of `t` at `v`.
- `term s t ζ hs ht (v, n) σ = ζ_v^k tr(A_v^k) tr(B_v^(-k)) q_v^(-kσ) / k` with `k = n + 1`;
  `q_v^(-kσ)` is written `RankinSelberg.spectralPoint q_v σ ^ k`.
- `series s t ζ hs ht σ = ∑_{v ∉ S} ∑_{k ≥ 1} term`, the unconditional sum (`tsum`) over
  `{v // v ∉ S} × ℕ`. Where it converges absolutely it is the logarithm of the partial Euler
  product `∏_{v ∉ S} ∏_{α ∈ A_v, β ∈ B_v} (1 - ζ_v α β^(-1) q_v^(-σ))^(-1)`, that is of
  `L^S(σ, (s ⊗ ζ) × t^∨)`.
- `normalized s t ζ hs ht σ = series s t ζ hs ht σ / log (1 / (σ - 1))` for real `σ`.
- `heckeTwist μ v = μ_v(ϖ_v)`, the value of the Hecke character `μ` at the canonical uniformizer
  of the completion at `v` (`HeckeCharacter.finiteUniformizerValue`), as a complex number.

## The three propositions (namespace `Langlands.Global`)

**`CuspidalSelfPairLogLimitStatement.{u, uV}`.** For a number field `F` (with compact adele
quotient), a cuspidal realization `T` of `GL_(r+1)` over `F` and a spectral system `s` attached
to its class (`IsoClass.HasSpectralSystem.{u, uV} T.isoClass s`), there is a finite set `S₀`
such that for every finite `S` containing `S₀` and the exceptional set of `s`,
`normalized s s 1 S σ → 1` as real `σ → 1⁺`. This is Jacquet–Shalika II, (4.1), the theorem on
printed p. 805: for unitary cuspidal `π`, `π'`, `l(σ, π × π') / log(1/(σ − 1)) → δ_{π,π'}`, where
`l(σ, π × π') = ∑_{v ∉ S} ∑_{n ≥ 1} conj(tr A_v(π)^n) tr A_v(π')^n / (n q_v^(nσ))`. Here
`π' = π`, and `conj(tr A_v^n) = tr A_v^(-n)` for unitary `π`. The series of `s` with itself is
unchanged when the spectra are multiplied by a common scalar at each place, so a determinant
twist by `|det|^c` changes nothing and no unitarity hypothesis is needed in the statement.

**`CyclicBaseChangeTwistSumPairLogLimitStatement.{uE, uD, uV, uW}`.** Let `D/E` be a cyclic Galois
extension of number fields of prime degree `p`, `η` a Hecke character of `E` whose kernel is the
image of the idele-class norm from `D` (`HasNormKernel`), `S₀` a cuspidal realization of
`GL_(r+1)` over `E`, `S` a cuspidal realization over `D` whose class is a weak base change of
that of `S₀` (`IsoClass.IsWeakBaseChangeOf`), `T₀` a determinant multiple of `S₀` by a Hecke
character `ψ` (`OperatorRealization.IsDeterminantMultiple ψ`), and `s` a spectral system
attached to `T₀`. Then there is a finite set `S'₀` such that for every finite `S'` containing
`S'₀` and the exceptional set of `s`,

`∑_{0 ≤ e < p} normalized s s (v ↦ η_v(ϖ_v)^e) S' σ → 1` as `σ → 1⁺`.

This is the logarithmic form of Arthur–Clozel, Chapter III, Lemma 4.3 (printed p. 204): for a
weak lift `Π` of `π`, `L^S(s, Π × Π^∨) = ∏_{0 ≤ i < p} L^S(s, π × π^∨ ⊗ η^i)`, combined with
the properties (2.1)–(2.3) of §2 (printed p. 200) and Jacquet–Shalika II, (4.1), for the
cuspidal `S` over `D`. At a place `v` of `E` unramified in `D` with residue degree `f`,
`η_v(ϖ_v)` has order `f`, and `∑_e η_v(ϖ_v)^(ek)` is `p` when `f` divides `k` and `0` otherwise.
The sum over `e` therefore keeps, with weight `p`, the terms of every power `k` divisible by `f`:
all powers at the places split in `D`, the multiples of `p` at the inert places. It is the
self-pair series over `D` of a spectral system of `S`, taken over the `p / f` places above each
retained `v`, each with `q_u = q_v^f`.
The twist `ψ` multiplies the spectra of `S₀` at `v` by `ψ_v(ϖ_v)`, which does not change the
series of `s` with itself; it is allowed so that the statement applies to the twisted descents
of Henniart (2001), §5.10.

**`WeakInductionTwistedPairLogLimitStatement.{uE, uE'}`.** Let `E'/E` be an extension of number
fields, `χ` a Hecke character of `E'`, `μ` a Hecke character of `E` of finite order, and `t` a
spectral system over `E` of rank `n` weakly induced from `χ`
(`SpectralSystem.IsWeakInductionOf`). There is a finite set `S₀` such that for every finite `S`
containing `S₀` and the exceptional set of `t`: for every real `σ > 1` the terms
`term t t (heckeTwist μ) S · σ` are summable, and there is a natural number `N` with
`normalized t t (heckeTwist μ) S σ → N` as `σ → 1⁺`.

The series is the logarithm of `L^S(σ, (Ind χ ⊗ μ) × (Ind χ)^∨)`. By Mackey's formula the
representation `Ind χ ⊗ μ ⊗ (Ind χ)^∨` of the Weil group of `E` is a sum of representations
induced from characters of the composita `E' · τ(E')` inside a normal closure, one for each
double coset `τ`. By the invariance of Artin–Weil L-functions under induction (Neukirch, VII,
(10.4)(iv), printed p. 522, for Galois representations) the L-function is the product of the
Hecke L-functions of these characters, which are unitary after division by a common power of the
absolute value. By Jacquet–Shalika II, (4.1), for `GL_1`, the normalized logarithm of each of
them tends to `1` if the character is trivial and to `0` otherwise; for finite-order characters
this is the non-vanishing of Neukirch, VII, (13.3) (printed p. 544). The limit `N` is therefore
the number of trivial characters among them, the order of the pole at `s = 1`, which is the
dimension of `Hom(Ind χ, Ind χ ⊗ μ)`. The statement records only that the limit is a natural
number.

## Provenance and scope

The definitions are internal: they express the logarithms of partial Rankin–Selberg Euler
products in terms of the Library's numerical spectral systems
(`Langlands.Representation.Unramified.SpectralSystem`), with the normalization of the series
`l(σ, π × π')` of Jacquet–Shalika II, (4.1). The term uses `q_v^(-kσ)` for complex `σ`; only
real `σ` occurs in the three limits. The finite sets `S₀`, `S'₀` absorb the places where the
attached systems or the weak relations give no information. The three propositions are the
analytic inputs of Henniart's argument in §5.10 (printed p. 181): the pole of order `a²` of the
L-function of `Σ_T ⊗ Σ_T^∨`, compared with the order of the pole of the product side. They are
used in `Langlands.Global.Arithmetic.HarrisProposition48DescentPairPoleReduction`.

## Sources

- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic forms
  II*, Amer. J. Math. 103 (1981), §4, (4.1), theorem on printed p. 805 (PDF p. 30). Registered
  `jacquet-shalika-1981-euler-ii`.
- J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Ann. of Math. Stud. 120 (1989), Chapter III, §2, (2.1)–(2.3), printed p. 200
  (PDF p. 214), and Lemma 4.3, printed p. 204 (PDF p. 218). Registered
  `arthur-clozel-1989-base-change`.
- J. Neukirch, *Algebraic number theory* (1999), Chapter VII, (10.4), printed p. 522
  (PDF p. 533), and (13.3), printed p. 544 (PDF p. 555). Registered
  `neukirch-1999-algebraic-number-theory`.
- G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres Bordeaux
  13 (2001), §5.10, printed p. 181. Registered `henniart-2001-langlands-locale-gln-jtnb`.
