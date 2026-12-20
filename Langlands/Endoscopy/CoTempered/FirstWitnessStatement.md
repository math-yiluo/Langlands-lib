# The first derivative witness of AGIKMS Lemma 7.2.3 for a Jacquet spectrum

Source: H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez and S. W. Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
proof of Lemma 7.2.3 (p. 125). Also used: Definition C.2.1, Lemma C.2.3, Theorem C.1.3
(Casselman's criterion) and Theorem C.4.3.

## The printed argument

Let `π₀` be the co-tempered inducing representation and `σ` its tempered dual (Aubert
involution), with parameter `φ₀`. Suppose `π₀` is not almost supercuspidal (Definition 7.2.1).
Then some Jacquet module of `π₀` along a maximal parabolic contains `ρ ⊠ τ` with `ρ`
supercuspidal and not unitarizable. Write `ρ = ρ₀|det|^s` with `ρ₀` unitary and `s ≠ 0`. The
argument then runs as follows.

1. Lemma C.2.3: `ρ₀|det|^{-s}` occurs in a Jacquet module of `σ`.
2. Casselman's criterion for the tempered `σ`: `-s ≥ 0`, so `x = -s > 0`.
3. Good parity: `ρ₀` is attached to a block of `φ₀`, and `2x` is an integer.
4. The first claim of Theorem C.4.3: `ρ ⊠ S_{2x+1}` is a block of `φ₀`.
5. At multiplicity one, Theorem C.4.3 and Definition C.2.1 make the full derivative
   `D_{ρ|·|^x}(σ)` nonzero.

## The statement

`FirstWitnessStatement` asserts the conclusion for the derivative system `Y.system` of an
arbitrary `JacquetSpectrum` `Y`, an element `σ : Y.Rep` with `Y.param σ = X.φ₀`, and an actual
representation `rep` of the inducing group `X.D.G₀`. The field `E` carries the topology of a
`LocalFieldData` `T` (hypothesis `T.topology = t`). The hypotheses are the cited results about
the actual group:

- Lemma C.2.3: an exponent `s` occurring for `π₀` occurs as `-s` for `rep`;
- Casselman's criterion: exponents occurring for `rep` are nonnegative;
- `ClassicalParabolics.GoodParitySupport C T rep attached X.φ₀`: every occurring unitary
  supercuspidal twist is attached to a class of a block of `φ₀`, with half-integral exponent;
- `ClassicalParabolics.FirstClaim C T rep attached X.φ₀`: the first claim of Theorem C.4.3;
- the packet calculation `Y.Top σ ρ d` at every block of multiplicity one;
- `Y.DetectsFirst σ C T attached rep`: the first Jacquet operator detects actual Jacquet
  occurrence.

The decomposition of a supercuspidal representation of `GL_k(E)` as a unitarizable one twisted
by `|det|^s` is not a hypothesis. Its proof is supplied separately
(`Langlands.AllField.SupercuspidalUnitaryTwistStatement`), and the expected proof of this
statement uses it.

The conclusion `FirstDerivativeWitness Y.system σ` is the block hypothesis of
`StarChainStatement`.

## Lean declarations

- `ClassicalParabolics.GoodParitySupport` and `ClassicalParabolics.FirstClaim`: the two
  hypotheses above, as predicates on `C`, `T`, the representation, `attached` and the
  parameter.
- `FirstWitnessStatement : Prop`.

The file states the theorem and does not prove it. The intended proof combines
`FirstWitnessRealization.ofSpectrum` with `firstDerivativeWitness`.
