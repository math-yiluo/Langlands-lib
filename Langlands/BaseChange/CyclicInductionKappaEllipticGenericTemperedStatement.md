# Generic unitarizable `κ`-elliptic representations are tempered

The module `Langlands.BaseChange.CyclicInductionKappaEllipticGenericTemperedStatement` defines
the proposition `CyclicInductionKappaEllipticGenericTemperedStatement.{u, v, uV}`. It says that
an irreducible unitarizable generic representation of `GL_{md}(F)` whose `κ`-twisted character
does not vanish on the regular elliptic set is tempered. The proposition combines Henniart–Herb
1995, 5.3, Corollary 1, with the unitarity step at the end of the proof of Corollary 2. The
module states the proposition and does not prove it.

## The statement

The setting is that of `CyclicInductionDiscreteSeriesTemperedStatement`, without the basis `b`
and the element `e₀` of the transfer factor:

- `F : Type u` and `E : Type v` are nonarchimedean local fields given by instances. `F` has
  characteristic zero, and `E` is a finite extension of `F` with its module topology.
- `σ₀ : E ≃ₐ[F] E` generates a cyclic Galois group of order `d` (`IsCyclicAlgebra σ₀ d`), and
  `m > 0`.
- `κ : Fˣ →* Circle` is continuous, with kernel the norm group `LocalClassField.normSubgroup F E`.

Let `π` be a representation of `GL_{md}(F)` on `V : Type uV` with these properties:

- it is irreducible, admissible and unitarizable (`IsUnitarizable`);
- it is generic: for some `r` with `r + 1 = md` and some unitary additive character `ψ` of `F`,
  `π` (read on `GL_{r+1}(F)`) satisfies `Whittaker.IsGeneric ψ r`, as in
  `CyclicInductionDiscreteSeriesLiftStatement`;
- `A` is a `κ`-intertwiner, `IsKappaIntertwiner κ π A`: a nonzero operator with
  `π(g) ∘ A = κ(det g) • (A ∘ π(g))`.

`GL_{md}(F)` carries the topology of `LocalFieldTopology` and its Borel σ-algebra. Suppose that
for some Haar measure `μG` and some Schwartz–Bruhat function `φ` with `IsEllipticSupported φ`,
`twistedDistribution μG π hπ A φ ≠ 0`, that is `tr(π(φ) ∘ A) ≠ 0`. Then `π` is tempered
(`IsTemperedRep`). `IsEllipticSupported φ` means that `φ` vanishes off the regular elliptic
elements, those whose characteristic polynomial is separable and irreducible over `F`. The
hypothesis says that `π` is `κ`-elliptic in distribution form.

## Relation to the source

Henniart–Herb (5.3, printed pp. 151–152) use these notions for `κ`-stable irreducible
admissible `π` (`κπ ≅ π`, the class `A^κ_F` of 2.1 and 3.7):

- `π` is *`κ`-discrete* if it is tempered and not of the form `I(π₁ × ⋯ × π_r)` with `r > 1` and
  tempered `κ`-stable `π_i`;
- `π` is *essentially `κ`-discrete* if it is the twist of a `κ`-discrete representation by a
  character of `F^×`;
- `π` is *`κ`-elliptic* if its `κ`-twisted character `Θ^κ_π` is nonzero on the set of elliptic
  elements of `G = GL_{md}(F)`.

By 3.9 (printed pp. 142–144), `Θ^κ_π` is a locally constant function on the regular semisimple
set, and it represents the distribution `φ ↦ tr(π(φ) ∘ A)` there, with `A` an operator as in
`IsKappaIntertwiner` (the remark on conventions below compares it with 3.7). The regular
elliptic elements form an open subset of it. So `π` is `κ`-elliptic exactly when the distribution is nonzero on
some Schwartz–Bruhat function supported in the regular elliptic set.

The proposition follows from three results.

1. Lemma 5.3 (printed pp. 151–152, proved "in the same way as" Arthur–Clozel, 1.2.8 and 1.6.4)
   describes the essentially `κ`-discrete representations. It also says that every generic
   `κ`-stable `π` is `I(π₁ × ⋯ × π_r)` with essentially `κ`-discrete `π_i`, unique up to order.
   Essentially `κ`-discrete representations are `κ`-stable, and their degrees are multiples
   of `d`.
2. Lemma 2 of 4.6 (printed p. 150) concerns a standard Levi subgroup
   `L = GL_{m₁d}(F) × ⋯ × GL_{m_r d}(F)` and `κ`-stable irreducible representations `σ_i` of
   `GL_{m_i d}(F)` such that `π = I(σ₁ × ⋯ × σ_r)` is irreducible. Then `π` is `κ`-stable, and
   `Θ^κ_π(γ) = 0` unless `γ` is `G`-conjugate to an element of `L`. By the last sentence of 1,
   the lemma applies to the decomposition in 1. A regular elliptic element is not conjugate
   into a proper Levi subgroup, since its characteristic polynomial is irreducible.
3. Corollary 1 of 5.3 follows from 1 and 2. The representation `π` of the proposition has a
   `κ`-intertwiner, so it is `κ`-stable. If it is generic and `κ`-elliptic, then `r = 1` in 1,
   so it is essentially `κ`-discrete.

The `κ`-stability hypotheses in 2 cannot be dropped. For `d = 2` the `κ`-lift of the trivial
character of `E^×` is a principal series `I(η × κη)` (5.5, Proposition, printed p. 152), induced
from the diagonal torus, and it is `κ`-elliptic (3.11, Remark 2, printed p. 145). Here the
character `η` of `F^×` is not `κ`-stable, and the blocks have size `1`, not a multiple of `d`.

Unitarity then gives temperedness. Write `π = χ ⊗ π'` with `π'` `κ`-discrete and `χ` a
character of `F^×`. Then `π'` is tempered, so its central character is unitary. The central
character of `π` is `χ^{md}` times that of `π'`, and it is unitary because `π` is unitarizable.
So `|χ|^{md} = 1`, hence `|χ| = 1`, and `π` is tempered. In the proof of Corollary 2, this is
the step "the last assertion comes from Theorem 5.1 (a) i". There, Theorem 5.1 (a)(i) supplies
the unitarity of the lift of a discrete series.

Without genericity or without unitarity the proposition fails, already for `d = 1`, where `κ`
is trivial and `A` is a nonzero scalar. The trivial representation of `GL_n(F)`, `n ≥ 2`, is
unitary, and its character is `1`, which is nonzero on the elliptic set. But it is neither
generic nor tempered. The twist of the Steinberg representation by `|det|^s` with real
`s ≠ 0` is generic, and its character is nonzero on the elliptic set. But it is neither
unitarizable nor tempered.

Henniart–Herb, 3.7, display the relation `A_π π(g) = κ(g) π(g) A_π`. `IsKappaIntertwiner`
uses the inverse relation, which is the relation of 3.7 for `κ⁻¹`. The twisted characters of an
operator and of its inverse are not proportional when `d ≥ 3`: under conjugation by `x` they
transform by `κ(det x)` and `κ(det x)⁻¹` respectively. The choice does not affect the
proposition. `κ⁻¹` is again a continuous character with kernel the norm group. A
representation is `κ`-stable exactly when it is `κ⁻¹`-stable, so the `κ`-discrete and
essentially `κ`-discrete representations are the same for `κ` and `κ⁻¹`, and Lemma 5.3 and
Corollary 1 apply in either convention. Moreover the covariance of 3.9 goes with the direction
of `IsKappaIntertwiner`, as the page of `KappaLift` explains.

`CyclicInductionDiscreteSeriesTemperedEllipticReduction` uses the proposition, together with
`CyclicInductionKappaLiftEllipticStatement`, to prove
`CyclicInductionDiscreteSeriesTemperedStatement`.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
  fields)*, Duke Math. J. 78 (1995), 131–192. Source ID `henniart-herb-1995-induction`,
  SHA-256 `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e` (PDF page =
  printed page − 130). 2.1, printed p. 136; 3.7, printed p. 141; 3.9, printed pp. 142–144;
  3.11, Remark 2, printed p. 145; 4.6, Lemma 2, printed p. 150; 5.1, Theorem, printed p. 151;
  5.3, Lemma and Corollaries 1 and 2, printed pp. 151–152; 5.5, Proposition, printed p. 152.
  [DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
- J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Annals of Mathematics Studies 120, Princeton University Press (1989). Source ID
  `arthur-clozel-1989-base-change`. 1.2.8 and 1.6.4, cited by Henniart–Herb for the proof of
  Lemma 5.3.
