# Naturality and presentation independence of the induced Moy–Prasad comparison

This module states `InducedMoyPrasadNaturalityStatement` and does not prove it.

## Setting and notation

Let \(F\) be a nonarchimedean local field, of either characteristic, given by
the classes `Field`, `ValuativeRel`, `TopologicalSpace` and
`IsNonarchimedeanLocalField`. Let \(\Omega\) = `SeparableClosure F`, let
\(K\) = `inertiaFixedField F` be the maximal unramified extension of \(F\)
inside \(\Omega\), and let \(O\) = `fixedFieldIntegers F` be its valuation ring.
For a torus \(T\) over \(K\) (`hT : IsTorus T.toGrp`, with an instance
`IsAffine T.X.left`) write

- \(T(K)_r\) = `minimalCongruentPoints F T hT r` for the minimal congruent
  point filtration and \(\mathfrak t(K)_r\) = `minimalCongruentLie F T hT r`
  for the corresponding Lie lattices;
- `minimalCongruentQuotient F T hT r s` for \(T(K)_r/T(K)_s\), the quotient of
  \(T(K)_r\) by its intersection with \(T(K)_s\), and
  `minimalCongruentLieQuotient F T hT r s` for the \(O\)-module
  \(\mathfrak t(K)_r/\mathfrak t(K)_s\), formed in the same way (module
  `MoyPrasad`).

A homomorphism \(f : T \to U\) of such tori induces
`minimalCongruentQuotientMap F hT hU f r s` on point quotients, from the map
of \(f\) on rational points. It induces the \(O\)-linear map
`minimalCongruentLieQuotientMap F hT hU f r s` on Lie quotients, from the
differential `GenericLie.map O (CommGroupScheme.groupHom f)` (module `MoyPrasad`).

## The comparisons

The module `InducedMoyPrasadTransport` defines an `InducedWeilPresentation`
\(P\) of a torus \(T\) over \(K\). It consists of a finite index type \(I\),
intermediate fields \(K\subseteq E_i\subseteq\Omega\) finite over \(K\)
(`P.E`), and an isomorphism `P.iso` from \(T\) to
\(W=\operatorname{Res}_{(\prod_i E_i)/K}\mathbf G_m\). For an induced torus
\(T\) (`hT : IsInducedTorus T`) and \(0<r\le s\le 2r\) it defines two
isomorphisms
\(T(K)_r/T(K)_s \cong \mathfrak t(K)_r/\mathfrak t(K)_s\), with the Lie
quotient written multiplicatively through `Multiplicative`:

- `minimalCongruentMoyPrasadOfWeilIso F T hT P.E P.iso r s hr hrs hs`, the
  comparison of the presentation \(P\). It maps by `P.iso` to the point
  quotient of \(W\), applies `InducedTorusShallow.minimalCongruentMoyPrasadOfWeil`
  there, and returns by the differential of the inverse of `P.iso`. On
  \(W\) the comparison sends the class of a point to the class of the tangent
  vector whose coordinates are the coefficients of the point minus one.
- `minimalCongruentMoyPrasadOfInduced F T hT r s hr hrs hs`, the comparison
  of one presentation chosen by `Classical.choice` among those supplied by
  `nonemptyInducedWeilPresentation`.

## The statement

`InducedMoyPrasadNaturalityStatement` asserts the following for every \(F\) as
above, every commutative group scheme \(T\) over \(K\) with
`hT : IsInducedTorus T`, and all \(r,s\in\mathbb R_{\ge 0}\) with \(0<r\),
\(r\le s\) and \(s\le 2r\).

1. **Presentation independence.** For every `P : InducedWeilPresentation F T`,

   `minimalCongruentMoyPrasadOfWeilIso F T hT P.E P.iso r s hr hrs hs =
   minimalCongruentMoyPrasadOfInduced F T hT r s hr hrs hs`.

   Hence any two embedded Weil presentations of \(T\) give the same
   comparison, and the comparison of `minimalCongruentMoyPrasadOfInduced`
   does not depend on the chosen presentation.

2. **Naturality.** For every commutative group scheme \(U\) over \(K\) with
   `hU : IsInducedTorus U`, every homomorphism `f : T ⟶ U`, and every class
   `q` of \(T(K)_r/T(K)_s\),

   `minimalCongruentMoyPrasadOfInduced F U hU r s hr hrs hs
   (minimalCongruentQuotientMap F hT.isTorus hU.isTorus f r s q) =
   Multiplicative.ofAdd (minimalCongruentLieQuotientMap F hT.isTorus
   hU.isTorus f r s (Multiplicative.toAdd
   (minimalCongruentMoyPrasadOfInduced F T hT r s hr hrs hs q)))`.

   That is, the square

   ```
   T(K)_r / T(K)_s ──── comparison for T ────→ t(K)_r / t(K)_s
         │                                           │
   minimalCongruentQuotientMap f        minimalCongruentLieQuotientMap f
         ↓                                           ↓
   U(K)_r / U(K)_s ──── comparison for U ────→ u(K)_r / u(K)_s
   ```

   commutes on every class. The homomorphism \(f\) is arbitrary; it need not
   be an isomorphism.

The quotients need an instance `IsAffine T.X.left`. The statement supplies it
from inducedness by `letI : IsAffine T.X.left := hT.isAffine`
(`IsInducedTorus.isAffine`), and likewise for \(U\), as the constructions in
`InducedMoyPrasadTransport` do. So there is no separate affineness hypothesis.
Since `IsAffine` is a proposition, the quotients do not depend on the instance.

The range includes \(r=s\). There both quotients are trivial and both parts
hold trivially.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition B.6.9,
printed pp. 673–674 (PDF pp. 704–705). For \(r>0\) and \(r<s\le 2r\) the
proposition asserts that the functors \(T\mapsto T(k)^{\mathrm{std}}_r/
T(k)^{\mathrm{std}}_s\) and \(T\mapsto\mathfrak t(k)^{\mathrm{std}}_r/
\mathfrak t(k)^{\mathrm{std}}_s\) on weakly induced tori are isomorphic. In
the proof, the isomorphism for an induced torus is built from an expression of
the torus as a product of tori \(\operatorname{Res}_{\ell/k}S\) with \(S\)
split, through the map \(1+x\mapsto x\). The proof then asserts that this
isomorphism "is independent of the way \(T\) is expressed as a product of such
tori, and also functorial in \(T\)", and checks both by comparison with the
split torus over a splitting field. Parts 1 and 2 above are these two claims
for the Library's comparisons of induced tori over \(K\). They differ from the
source in the following respects.

- The filtrations are the minimal congruent ones. On induced tori the minimal
  congruent and standard point filtrations agree (Corollary B.10.13, printed
  pp. 691–692, PDF pp. 722–723; `points_eq_standard_of_induced` in
  `InducedMoyPrasad`).
- The presentations are Weil restrictions of \(\mathbf G_m\) along finite
  products of finite extensions of \(K\) inside \(\Omega\). A split torus
  over \(\ell\) is a power of \(\mathbf G_m\), so the source's product
  expressions correspond to such presentations after choosing embeddings of
  the fields into \(\Omega\). Part 1 quantifies over all such presentations,
  including all embeddings.
- The source states the proposition for \(r<s\). The statement also includes
  \(r=s\).
- Naturality is stated only for homomorphisms between induced tori. The
  weakly induced case of the proposition is not part of this statement.

Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
