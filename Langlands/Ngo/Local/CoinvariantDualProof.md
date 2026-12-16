# Representing the fixed points of a diagonalizable group

`Langlands.Ngo.Local.coinvariantDual` proves `CoinvariantDualStatement`. This
is the duality calculation in Ngô, *Le lemme fondamental pour les algèbres
de Lie* (2010), §3.9, pp. 50–51, immediately after Lemma 3.9.4. The
registered PDF is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

The quotient $q:M\to M_I$ is surjective. The Library lemma
`Diagonalizable.isClosedImmersion_restrictMap` therefore makes $D(q)$ a
closed immersion. For a test scheme $U$, `restrict_eval` expresses the map
on points as restriction of homomorphisms to the units of global sections.
The fixed equations on a point $x$ give the fixed equations on its
character. Descending by the inverse of `coinvariantDualEquiv` and converting
the result back to a scheme point gives a lift of $x$. Evaluation on each
$m\in M$ verifies that the composite is $x$. The immersion is a monomorphism,
so this lift is unique. Conversely, $q\rho(\sigma)=q$ implies the fixed
equations for every point factoring through $D(q)$.

For an intertwiner, the square reduces by `restrictMap_comp` to the defining
formula for its induced map on coinvariants. With a normal subgroup the
same calculation uses the induced ambient action on the quotient. These
formulas hold on representatives by definition.
