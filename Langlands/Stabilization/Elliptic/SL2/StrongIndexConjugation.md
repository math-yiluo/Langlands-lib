# Conjugation, centralizers and the derived cover of SL₂

This module collects the tools used to compare strong representatives of
the same stable class in $\mathrm{SL}_2$ over a field $F$ (see
[`StrongIndexStatement`](StrongIndex.md)), together with the derived
cover of $\mathrm{SL}_2$. Most of it is elementary matrix algebra,
transported to the group scheme `SpecialLinear.groupScheme (Fin 2) R`
through its corepresenting coordinates.

## Conjugation by invertible matrices

For a commutative ring $A$ and $g\in\mathrm{GL}_2(A)$, `matrixConj g` is
the homomorphism $x\mapsto gxg^{-1}$ of $\mathrm{SL}_2(A)$. For a base
ring $R$ and $g\in\mathrm{GL}_2(R)$, `conjTrans R g` is the natural
transformation of the functor of points that conjugates by the image
of $g$ in every $R$-algebra, and `conjMap R g` is the induced
endomorphism of the group scheme. The lemmas `pointsEquiv_conjMap` and
`affinePointsEquiv_conjMap` compute it on points: on the points with
values in an $R$-algebra $B$ it is conjugation by the image of $g$ in
$\mathrm{GL}_2(B)$. From this, `conjMap_comp_conjMap` gives
`conjMap R g ≫ conjMap R h = conjMap R (h * g)` and `conjMap_one` gives
the identity, so `conjIso R g` is an automorphism with inverse
`conjMap R g⁻¹`.

## Centralizers under isomorphisms

For an isomorphism $e : G\cong G'$ of group schemes over a scheme $S$
and a section $x$ of $G$ over $S$, `pointCentralizer_comap` proves that
the pullback along $e$ of the centralizer of $e(x)$ is the centralizer
of $x$. The proof composes with $e^{-1}$ on every test object.

## Rational matrices of sections

With `rationalCoordinates : SectionPoints F (group F) ≃* SL(2, F)` from
`Langlands.Stabilization.Elliptic.SL2.DeterminantProof`,
`rationalCoordinates_conj` shows that composing a section with
`conjMap` for $g\in\mathrm{GL}_2(F)$ conjugates its rational matrix by
$g$. The lemma `extendSection_closure` writes the point over the
algebraic closure $\bar F$ obtained from a section as the inverse
coordinates of the image of its rational matrix in
$\mathrm{SL}_2(\bar F)$; geometric classes of sections are thus read
off from rational matrices.

## Split tori are not elliptic

For a choice `a` of maximal torus and derived cover of a group scheme
over $F$, `not_isEllipticTorus_of_pairing` proves that `a` is not
elliptic whenever the preimage torus `a.scTorus` has a rational
character and a rational cocharacter with nonzero pairing. The base
change of the rational character to $\bar F$ is fixed by the Galois
action, so it pairs to a Galois-invariant linear form on the geometric
cocharacters; ellipticity forces that form to vanish, and the
compatibility `latticePairing_baseChange` of the pairing with base
change identifies its value on the base change of the cocharacter
with the given nonzero pairing.

## Simply connected derived group

`choice_parts` proves, for every choice `a` of maximal torus and simply
connected derived cover of `group F`, that `a.derived` is simply
connected and `a.scToTorus` is an isomorphism. The identity of
$\mathrm{SL}_2$ is a derived subgroup, because $\mathrm{SL}_2$ is
semisimple and hence perfect; `a.derived` is therefore isomorphic to
$\mathrm{SL}_2$, which is simply connected
(`SpecialLinear.isSimplyConnected`). The derived projection is then an
isomorphism (`Endoscopy.TransferFactor.isIso_derivedProjection`), and so
is its pullback `a.scToTorus`.
