# Formal adjoints of complex enveloping operators

`Langlands.Algebra.envelopingFormalAdjoint` is the conjugate-linear anti-involution of \(U(\mathfrak g_{\mathbb C})\) sending every real Lie generator \(X\) to \(-X\). It restricts to the ring equivalence `envelopingCenterFormalAdjoint` on the commutative centre.

Give the opposite enveloping algebra the complex scalar structure obtained by conjugating the usual scalar map. The negative of the real generator is a Lie homomorphism into this opposite algebra, since reversing multiplication reverses the commutator. The universal enveloping property extends it to an algebra homomorphism. This gives a conjugate-linear map that reverses products after forgetting the opposite structure. Applying the map twice is an ordinary complex algebra homomorphism fixing every real generator. The complexification and the universal enveloping property show that the square is the identity. Reversal of products then preserves centrality.

`quotientFinite_comap_envelopingCenterFormalAdjoint` proves that the inverse image of a cofinite centre ideal remains cofinite. Formal adjunction fixes real scalars, so contraction along this real algebra map embeds the new quotient in the original finite-dimensional real quotient. The new quotient is therefore finite-dimensional over the complex scalars as well.

The involution is the formal adjoint in Delorme's norm-one pairing argument. [Delorme, *On the spectral theorem of Langlands*, §4, (4.6)](https://doi.org/10.1016/j.aim.2023.109107).
