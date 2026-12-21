# Correspondence of regular semisimple stable Lie classes

Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §1.7, p. 14, last two paragraphs (`waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256 `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`), identifies the Galois-fixed geometric Weyl orbits and then the semisimple stable classes. The comparison here is on the regular semisimple locus. Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I, III.6.4, pp. 383–384 (`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`) also apply the construction to corresponding standard Levis.

Let $K$ be an algebraic closure of a characteristic-zero field $F$. For a group $A$ as in [Triple](Triple.md) write
$$
 C_A(X)=\{Y\in\mathfrak a(F)\mid \operatorname{Ad}(g)Y_K=X\text{ in }\mathfrak a(K)\text{ for some }g\in A(K)\}.
$$
Here $X$ is a geometric toral Lie element in character coordinates. `Weighted.stableToralClass` implements the equality using the tangent of the specified torus inclusion. `RegularStableClass A` is the subtype of sets of rational Lie elements which are nonempty and equal to such a $C_A(X)$ with $d\alpha(X)\ne 0$ for every root. Thus a class has no preferred representative, either rational or geometric. In characteristic zero geometric conjugacy of regular semisimple rational elements gives stable conjugacy, as their centralizers are tori. `Weighted.StableToralClassStatement` spells out the geometric conjugacy criterion, orbit independence and rational nonemptiness for invariant regular orbits in the quasi-split case.

`LeviTriple.Corresponds` relates $Y$ and $Z$ when there is a regular $X$ with $Y\in C_A(X)$ and $Z\in C_B(j_*X)$. The comparison `TripleClassesStatement` asks that `lieMap` preserve and reflect regularity, Galois invariance of the full orbit and equality of full orbits. Invariance uses the simultaneous action on the lattice and on $K$. The conclusion asks for a unique bijection $e$ between the two types of regular stable classes satisfying
$$
 e(C)=D\quad\Longleftrightarrow\quad Y\text{ corresponds to }Z
 \qquad (Y\in C,\ Z\in D).
$$
It quantifies over all `LeviTriple` data and hence also applies to `Triple.toLeviTriple`. Regularity for a Levi here tests its own roots. The file states the comparison without proving it.
