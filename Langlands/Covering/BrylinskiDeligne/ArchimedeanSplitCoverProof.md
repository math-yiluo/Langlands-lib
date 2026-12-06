# The cover topology over \(\mathbb R\) and \(\mathbb C\)

The module `Langlands.Covering.BrylinskiDeligne.ArchimedeanSplitCoverProof`
proves the statement
`Langlands.Covering.BrylinskiDeligne.ArchimedeanSplitCover.ArchimedeanCoverTopologyStatement`
of the module `Langlands.Covering.BrylinskiDeligne.ArchimedeanSplitCover`:

> Let \(F\) be \(\mathbb R\) or \(\mathbb C\) (`RCLike F`), \(A\) a finite
> commutative group with the discrete topology, and \(s\) a Steinberg symbol
> on \(F^\times\) with values in \(A\) such that \((a,b)\mapsto s(a,b)\) is
> continuous on \(F^\times\times F^\times\). Let `S` be a cover of \(G(F)\) by
> \(\mathbf K_2(F)\), for a split reductive group \(G\) with a split pinning,
> a simply connected derived cover, a Chevalley model and a bisector datum.
> Then the push-out `SplitK2CoverPushout.Cover S s` of `S` along \(s\)
> carries exactly one topology satisfying `IsCoverTopology s S`.

A cover topology makes the push-out a topological group whose projection to
\(G(F)\) is a local homeomorphism, and makes the root lifts and the map from
the cover of the torus continuous.

## Declarations

Namespace `Langlands.Covering.BrylinskiDeligne.ArchimedeanSplitCover`.

- `exponentSymbolOfFinite s`: a Steinberg symbol \(s\) on \(F^\times\), for
  `RCLike F`, with values in a finite commutative group \(A\), as an
  `ExponentSymbol F A (Nat.card A)`. The three conditions hold:
  - \(a^{|A|}=1\) for every \(a\in A\) (`pow_card_eq_one'`);
  - \(|A|\neq0\) in \(F\): \(|A|\geq1\) (`Nat.card_pos`) and \(F\) has
    characteristic zero;
  - the \(|A|\)-th powers form an open subgroup of \(F^\times\)
    (`ArchimedeanCoverPowers.isOpen_range_powMonoidHom`, by the inverse
    function theorem, since \(F\) is a complete normed field).
- `archimedeanCoverTopology : ArchimedeanCoverTopologyStatement.{u, v, w}`:
  the proof. It applies `SymbolSplitCover.existsUnique_isCoverTopology` to
  `exponentSymbolOfFinite s`. The instances it needs on \(F\) (topological
  ring, open units) hold for every normed field.

## The proof

`SymbolSplitCover.existsUnique_isCoverTopology` (module
`SymbolSplitCoverTopology`) proves existence and uniqueness of the cover
topology for every Steinberg symbol of exponent dividing \(n\) over a
topological field in which \(n\) is invertible and the \(n\)-th powers are
open. In outline:

1. Uniqueness (`SymbolSplitCoverUniqueness`). For every cover topology the
   lifted big-cell map
   \((a,t,b)\mapsto\prod\tilde x_{-\beta}(a_\beta)\cdot\tilde t\cdot
   \prod\tilde x_\beta(b_\beta)\) is continuous, and the big-cell map of
   \(G(F)\) is an open embedding. Since the projection is a local
   homeomorphism, the neighbourhoods of \(1\) in the cover are the images of
   the neighbourhoods of the origin. So two cover topologies have the same
   neighbourhoods of \(1\) and coincide.
2. A section (`SymbolSplitCoverSigma`). On the big cell
   \(\Omega=U^-(F)T(F)U^+(F)\) put
   \(\sigma(vtu)=s^-(v)\,\tilde t\,s^+(u)\), with the splittings \(s^\pm\) of
   the cover over \(U^\pm(F)\) and the distinguished section of the cover of
   the torus.
3. Local multiplicativity (`SymbolSplitCoverLocal`). Near \((1,1)\),
   \(\sigma(gh)=\sigma(g)\sigma(h)\), and every conjugation of the cover is
   compatible with \(\sigma\) near \(1\). The rank-one Steinberg relation
   introduces symbols \(s(c,z^n)\) and torus elements \(\alpha^\vee(z^n)\),
   where \(1+bc=z^n\) is an \(n\)-th power for \(b,c\) small. Such symbols
   are trivial since \(a^n=1\) in \(A\), and on the open subgroup of \(n\)-th
   powers of \(T(F)\) the distinguished section of the torus cover is
   multiplicative.
4. Existence (`SymbolSplitCoverTopology`). The images under \(\sigma\) of the
   neighbourhoods of \(1\) in \(G(F)\) generate a group topology
   (`Langlands.Covering.LocalSectionData.topology`). The projection is a
   local homeomorphism for it, and the root lifts and the torus map are
   continuous because they agree with \(\sigma\) composed with continuous
   maps near the identity.

Finiteness also gives continuity of \(s\). The symbol is trivial when one
argument is an \(|A|\)-th power, so it is constant on the cosets of the open
subgroup of \(|A|\)-th powers in each variable.

## Sources

- J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
  \(\mathbf K_2\)*, Publ. Math. IHÉS 94 (2001), §10.1, Lemma 10.2 and
  Construction 10.3, printed p. 69, with the remarks after Construction 10.3
  on printed p. 70. For a local field \(F\), including \(\mathbb R\) and
  \(\mathbb C\), Construction 10.3 pushes the extension of \(G(F)\) by
  \(\mathbf K_2(F)\) out along the universal locally constant symbol
  \(\mathbf K_2(F)\to\mathbf K_2^{\mathrm{cont}}(F)\) and makes the result a
  topological central extension of \(G(F)\) by a finite discrete group,
  through the multiplicative \(\mathbf K_2\)-torsor of the extension. The
  statement proved here is the archimedean case for an arbitrary continuous
  symbol with values in a finite group, with the topology characterized by
  `IsCoverTopology`. The Lean proof builds the topology from the presentation
  of the cover by the big cell and the rank-one relations.
- C. C. Moore, *Group extensions of \(p\)-adic and adelic linear groups*,
  Publ. Math. IHÉS 35 (1968), Definition 3.1 and Theorems 3.1–3.2, printed
  pp. 169–172, classifies the continuous symbols on \(\mathbb R^\times\) and
  \(\mathbb C^\times\) (in the Library,
  `Langlands.KTheory.ArchimedeanMooreSymbolStatement`). The Lean proof uses
  the exponent bound \(|A|\) and openness of the \(|A|\)-th powers directly.
