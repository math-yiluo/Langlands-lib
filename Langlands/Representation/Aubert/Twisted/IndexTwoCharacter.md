# Signed character identities of the twisted induction–Jacquet complex

This file turns the normalized induction–Jacquet complex of the module
`Langlands.Aubert.General.Complex` and its twisted action from
[ComplexAction](ComplexAction.md) into two identities of distributions. Both are the
Euler–Poincaré principle for the complex, read through ordinary characters (the inner
identity) and through twisted characters (the outer identity). They are the character
computations behind Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations
and co-tempered A-packets of classical groups* (arXiv:2410.13504), Appendix B, §B.5
("Twisted Aubert duality at the level of Grothendieck groups"), and the sign bookkeeping
of §4.4 of the same paper. The terms of the complex are indexed by the subsets `s` of
the set `ι` of simple roots (the roots removed from the standard parabolic), and the
degree of `s` is its cardinality `|s|`.

## Orbits of an involution

- `orbitCount a s` is the number of `i ∈ s` with `i ≤ a i`, for a permutation `a` of a
  linearly ordered type. When `a` is an involution stabilizing `s`, every `a`-orbit in `s`
  contains exactly one such `i`, so this is the number of orbits of `a` on `s`.
- `neg_one_pow_card_mul_orientationSign`: if `a` is an involution and `s.map a = s`, then
  \((-1)^{|s|}\cdot\mathrm{orientationSign}\,a\,s = (-1)^{\mathrm{orbitCount}\,a\,s}\).
  The proof splits the inversions of `a` on `s` into the pairs `(i, a i)` with `i < a i`,
  one for each orbit of size two, and the remaining inversions. The involution
  \((p, q)\mapsto(a q, a p)\) pairs the remaining inversions without fixed points, so there
  are evenly many. With `|s| = #fixed points + 2·#(orbits of size two)` the signs agree.

## Traces of a homogeneous degree

The section `Traces` fixes a family of semidirect decompositions `P s = M s ⋉ U s`
indexed by a finite linearly ordered type `ι : Type uI`, with `U s` closed and unimodular
modulus, `P` antitone and `U` monotone, and a smooth representation `A` of `G`. Degree
`k` of the complex is the finite product of the terms `Term s` with `|s| = k`.
The trace diagram uses the maximum of the index and carrier universes for
its degrees. Its diagonal traces are computed on the original term spaces.
This allows simple roots defined over a rational group to index the
complex directly, without relabelling them by natural numbers.

- `degreeRepresentation_apply`: the action on a degree is componentwise.
- `termInclusion k t` and `termProjection k t` are the inclusion of the term `t` into its
  degree (`Pi.single`) and the projection onto it, as intertwining maps;
  `sum_inclusion_projection` says that their composites sum to the identity.
- `termAdmissible`: if every degree is admissible, so is every term (a term embeds into
  its degree).
- `traceDiagram` packages the complex, with a family of operators commuting with the
  differentials, as an `Endoscopy.TwistedAubert.TraceDiagram`.
- `sum_degrees`: for a function `F` on the subsets of `ι` that vanishes on subsets with
  more than `m` elements, \(\sum_{k\le m}(-1)^k\sum_{|t|=k}F(t)=\sum_s(-1)^{|s|}F(s)\).

For a twist `F` of the family (a topological group automorphism `F.θ` and a permutation
`F.a` of `ι`, with `F.θ` carrying `P s`, `M s`, `U s` onto `P (F.a s)`, `M (F.a s)`,
`U (F.a s)`) and a linear map `E : A → A` with `E ∘ A(g) = A(F.θ g) ∘ E`, the degree map
`degreeTwist` of [ComplexAction](ComplexAction.md) has diagonal blocks as follows.

- `degreeTwist_single_of_stable`: if `t.map F.a = t`, the block at `t` is
  `orientationSign F.a t` times the natural transport `termTransport … ht` of the term.
- `degreeTwist_single_of_not_stable`: if `t.map F.a ≠ t`, the block at `t` is zero.

## Distributions

From here on `G` is Hausdorff and totally disconnected with a Borel σ-algebra, and `μ` is
a Haar measure on `G`.

- `twistedDistribution_subsingleton` and `twistedDistribution_zero`: the twisted
  distribution of an operator on the zero space, and that of the zero operator, vanish.
- `alternating_degree` (twisted Euler–Poincaré principle): let the complex be exact in
  every degree `k < m`, with an admissible terminal cokernel in degree `m`. Let `op k` be
  operators on the degrees commuting with the differentials, and let `T` be an operator
  on the terminal cokernel compatible with `op m` under the projection. Then
  \(\sum_{k\le m}(-1)^k\,\mathrm{tw}(\mathrm{op}_k)=(-1)^m\,\mathrm{tw}(T)\), where
  `tw` is the twisted distribution. This applies
  `Endoscopy.TwistedAubert.TraceDiagram.alternating_eq` to `traceDiagram`.
- `degree_character`: the character of degree `k` is the sum of the characters of its
  terms (`twistedDistribution_eq_sum_diagonal` with the identity operator).
- `naturalTrace μ F E hE hadm s` is the twisted distribution of the natural transport
  `termTransport` on the term `s` when `s.map F.a = s`, and `0` otherwise.
- `degree_twisted`: the twisted distribution of `degreeTwist … k` is
  \(\sum_{|t|=k}\mathrm{orientationSign}(F.a,t)\cdot\mathrm{naturalTrace}(t)\), by the
  two block lemmas above.

## The two identities

Both theorems assume that every degree is admissible, that the complex is exact in every
degree `k < m`, that every term `Term s` with `|s| > m` is the zero space, and that the
terminal cokernel in degree `m` is admissible. In the application, `m = |S| − |I|` is the
terminal degree, where `S` is the set of simple roots and `I` the set of simple roots of
the Levi subgroup of the cuspidal support.

- `inner_identity`:
  \(\sum_s(-1)^{|s|}\,\Theta_{\mathrm{Term}(s)} = (-1)^m\,\Theta_{\mathrm{Terminal}_m}\)
  as distributions, where the sum runs over all subsets `s` of `ι` and \(\Theta\) is
  `Character.distribution μ`. The proof combines `sum_degrees`, `degree_character` and
  `alternating_degree` with all operators equal to the identity.
- `outer_identity`: let `F.a` be an involution. Then
  \(\sum_{s\,:\,F.a(s)=s}(-1)^{\mathrm{orbitCount}(F.a,s)}\,\mathrm{naturalTrace}(s)
  =(-1)^m\,\mathrm{tw}(\mathrm{terminalTwist}_m)\),
  where `terminalTwist` is the operator induced by `E` on the terminal cokernel
  ([ComplexAction](ComplexAction.md)). The proof applies `alternating_degree` to
  `degreeTwist`, expands each degree by `degree_twisted` and `sum_degrees`, and converts
  \((-1)^{|s|}\,\mathrm{orientationSign}\) into \((-1)^{\mathrm{orbitCount}}\) by
  `neg_one_pow_card_mul_orientationSign`.

In AGIKMS §4.4 the outer identity appears through the sign \((-1)^{\dim A_{M_s}^{\varepsilon}}\)
attached to an `ε`-stable standard Levi subgroup `M_s`. Here \(\dim A_{M_s}^{\varepsilon}\) is the
dimension of the `ε`-fixed part of the split centre of `G` plus the number of `ε`-orbits
on `s`. The orbit count of this file is that second summand; the central contribution is
a constant sign that this file does not include.
