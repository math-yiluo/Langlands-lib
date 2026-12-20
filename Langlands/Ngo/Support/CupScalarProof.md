# Scalars and the comparison for proper schemes

`Langlands.Ngo.Support.cupScalar_properties` proves `CupScalarStatement`.
This supplies the coefficient compatibility for using the proper comparison
in the cohomological action of Ngô §7.5.

For a scheme $X$ over $K$ write $F$ for pullback from the point, $A$ and
$B$ for the two tensor units and $e : F A \simeq B$ for the monoidal
identification. Given a scalar $c$, let $s$ denote the associated endomorphism
of $A$. The class of $c$ on $X$ is the degree-zero image of
$e F(s)e^{-1}$ by `ShiftedEnd.map_degreeZero`. This gives centrality by
`ShiftedEnd.degreeZero_commute`, using the shift compatibility of tensoring
and of the left unitor on the bounded constructible category. Functoriality
of pullback and the triangle over the point give naturality.

Suppose now that $X$ is proper. By centrality we can multiply a degree-$i$
class $x : B \to B[i]$ on the right by the scalar, which amounts to
precomposing $x$ with $e F(s)e^{-1}$. Shift the source down to view $x$ as
an arrow $B[-i] \to B$. Under the identification of the new source with
$F(A[-i])$, the endomorphism becomes $F(s[-i])$. The lemma
`CupScalar.down_precomp` proves this by naturality of the shift comparison
and cancellation of the unit isomorphisms. Naturality of the proper
adjunction in the source then gives precomposition by $s[-i]$ on the
point. Commuting the inclusion into the derived category past the shift
identifies this with scalar multiplication by `gradedHomHom_smul`.
Applying the inverse of `properCupEquiv` gives the claimed formula for
`compactIncl`.
