# Twisting by a regular centralizer torsor

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.2, p. 31,
describes the action of \(BJ\) on the adjoint quotient over the
characteristic base. `RegularCentralizerTwistStatement` is the construction
on objects for split pinned groups over fields under `GoodCharacteristic`.
It uses the adjoint action `Lie.adjointAction G`, a characteristic map
\(\chi\) and a Kostant section \(\epsilon\).

There is one homomorphism \(\chi^*J\to I\) satisfying the comparison
on the regular open. At any parameter \(c:T\to\mathfrak c\), a torsor
under \(c^*J\) and a \(G_T\)-torsor with equivariant Lie algebra map
of parameter \(c\) admit a balanced product `SectionTorsorTwist` for
that homomorphism. Its equivariant map has parameter \(c\) and agrees
with the original map after trivializing over the first torsor.
The Lie algebra map may take singular values. This formulation concerns
objects, leaving functoriality and the action constraints separate.
