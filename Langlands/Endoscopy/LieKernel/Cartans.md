# Rational Cartan classes and Weyl groups

For a connected reductive group over a nonarchimedean local field of characteristic zero, `CartansStatement` asks for a finite list of regular semisimple Lie algebra points. Their stabilizers in $G(F)$ must represent every rational conjugacy class of regular semisimple centralizers exactly once. It also asserts that for every regular semisimple $X$, the stabilizer $T_X$ has finite index in its normalizer in $G(F)$.

The [definitions](Analysis.md) use `Nonempty (Cartans G)` for existence of the list and `0 < weylOrder G X` for finiteness of the quotient. Indeed the quotient contains the identity coset, and `Nat.card` of an infinite type is zero. No choice of measures or additive character is needed.

These are the finiteness properties behind the Cartan sum and the rational Weyl denominators of J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), I.6(2), pp. 45–46. Indexing by regular points uses their rational stabilizers as the tori entering that sum.
