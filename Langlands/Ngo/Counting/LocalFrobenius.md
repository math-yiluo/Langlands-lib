# Geometric Frobenius on inertia invariants

`Langlands.Ngo.Counting.LocalFrobeniusStatement` supplies the local Galois input for the cyclic cocycle model of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.4, printed p. 143. We use geometric Frobenius for the action in §8.1.3, printed p. 136. On the algebraic closure of the residue field this is the inverse of the power map with exponent the residue cardinality.

Let `K` be a separable closure of a nonarchimedean local field `F`. Geometric Frobenius lifts through `LocalGalois.SepClosed.absoluteResidueHom F K`. For every lift `Fr`, the union of the cosets `Fr^n I` with `n` nonnegative and `I` the absolute inertia subgroup is dense in `Gal(K/F)`. For every positive integer `n` there is a locally constant homomorphism to the cyclic group of order `n` killing inertia and sending `Fr` to one. Together these give `IsFrobeniusLift I Fr`.

For any group with a Galois action by automorphisms and locally constant orbit maps, `Fr` acts on the inertia invariants by a unique induced automorphism. Each inertia invariant is periodic, and it is fixed by this automorphism exactly when it is fixed by the full Galois group. The group can be noncommutative. The local constancy assumption concerns the action on algebraic points. The statement imposes no such action on points over the completed unramified extension.
