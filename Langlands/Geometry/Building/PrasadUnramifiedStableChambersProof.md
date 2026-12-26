# Stable chambers in the source chart

`Langlands.Geometry.Building.prasadUnramifiedStableChambers` proves
`PrasadUnramifiedStableChambersStatement`. Write $K$ for the maximal
unramified extension of the local field $F$. Suppose $t\in G(K)$ and the
isomorphism $e:T_K\simeq T'_K$ identify the two special tori by conjugation.
We construct two ordinary chambers on the source apartment. One is stable
under the coefficient action. The other is stable under that action followed
by the source normalizer element with value $t^{-1}\sigma(t)$ for each
$\sigma\in\operatorname{Aut}(K/F)$.

## Obtaining the two chambers

Apply `unramifiedSpecialApartmentChamber` from
`UnramifiedSpecialApartmentChamberProof` to the supplied apartment datum
$D$ and compatible centralizer datum $C$. Its stable chamber input is
explained in `UnramifiedSpecialApartmentChamberStatement.md` via
Kaletha–Prasad, *Bruhat–Tits Theory*, Proposition 9.3.6 (pp. 333–334)
and §§9.10.1(2), 9.10.4 (pp. 381–382).

For the second application use $E=D.\mathrm{transport}(e,\operatorname{Int}(t))$
and `C.basedTransport` for the same square. The lemma `transport_basedIso`
in `IntegerValuationBuildingBasedTransport` gives compatibility of the
transported data. `KPApartmentData.galoisStable_transport_inner` in
`ConjugateApartmentGaloisComparison` gives coefficient stability of $E$.
Thus each application uses the specified maximal split torus over $F$
for its own special torus. The two applications yield regular points
$x$ of $D$ and $z$ of $E$ whose sign facets are invariant as sets.

## Pulling the second chamber back

Write $j_t:D\to E$ for `apartmentTransportEquiv` and put $y=j_t^{-1}(z)$.
The two pullback lemmas in this module use `CrossTorusAffineRoots`.
Each affine root of $D$ transports to an affine root of $E$ with the
same evaluation at corresponding points. Testing the transported roots
therefore pulls regularity and equality of all signs back to $D$.

For a coefficient automorphism $\sigma$, let $a$ and $a'$ be the affine
coefficient actions on $D$ and $E$. The lemma
`mem_rootStabilizer_galoisAffineAction` in `AnisotropicGaloisFixedTranslations`
gives preservation of the affine roots. The action of $a$ on points is
the apartment action of `UnramifiedBuildingDescent.semilinearData` by
its definition through `galoisQuotientActionData`.

The coefficient conjugate of the square gives another transporter
$\sigma(t)$. In `stable_facets_in_source` the formula
`galoisAction_apartmentTransport_inner` first changes the transporter to
$\sigma(t)$ and identifies the resulting target apartment with $E$.
`conjugateApartmentIdentification_transport` then rewrites the result as

$$
a'(j_t(y))=j_t(d\cdot a(y)),\qquad d=t^{-1}\sigma(t).
$$

Here `transporterDifferenceNormalizer` certifies membership of $d$ in
the source normalizer. Invariance of the two facets puts $a(x)$ in the
facet of $x$ and $a'(j_t(y))$ in the facet of $j_t(y)$. Pulling the
second relation back gives precisely the sign relation between $y$ and
$d\cdot a(y)$. The chamber representatives need not be fixed points.
No descent of the transporter or hypothesis on a common subset enters
this comparison.
