# Comparison on a Levi pair from comparison on the covers

`NonstandardCoverStatement` gives the reduction in Mœglin–Waldspurger,
vol. 2, VII.9.5, pp. 928–930. It uses the modified Tamagawa number of
VII.4.1 (3), p. 796, and the form of the covering formula VII.4.6,
p. 809, in which the simply connected cover has modified number one.

## Lattices and measures

For a Levi on a root subset \(R\), `LeviMeasure` specifies a based
Galois action, with open kernel, on the ambient root datum whose simple
coroots span the full cocharacter lattice. The simple indices in \(R\)
are stable. Restriction to the dual centre gives an equivariant quotient
of the cocharacters by the span of those simple coroots. Denote its
character module by \(P\). As in `CoveringLeviIndex`, use the lattice

\[
  A_{M,\mathbb Z}=\operatorname{Hom}
    (\operatorname{Hom}(P,\mathbb Z)^{\Gamma_F},\mathbb Z).
\]

An integral isomorphism realizes this lattice as a full discrete lattice
in a real vector space with Haar measure. `eval` sends a cocharacter to
evaluation on the invariant characters after restriction. `project` is
its rational extension into the real space. `modified` is the centre
order ratio `C.tau` divided by the covolume.

Take a `SimpleCorootMatching` for a Levi pair. Assume both based Galois
actions come from its common action through the same finite quotient of
absolute Galois. Suppose the real identification preserves the measures
and intertwines the projections with the rational isogeny. For **every**
clearing of the scales, the statement gives

\[
  \frac{\tau'(M_2)}{\tau'(M_1)} = c_{M_1,M_2}^{G_1,G_2}.
\]

The coefficient is `N.coefficient` computed in `matchedCenter q`.
This equality needs no induction hypothesis.

## Distributions

Assume correspondence below a bound in `Presentations`. Supply a triple
of strictly smaller bound at good places. For its two nilpotent tensor
spaces, suppose pushforwards \(i,k\) commute with every identification
of the local nilpotent distributions and a linear map \(J\) on the Levi
distributions. Assume the pushforward of any realizing tensor on either
side is \(\tau'(M_i)^{-1}\) times the given Levi distribution on that
side. Then the comparison supplies data `Cover` for `NonstandardReduction`
and gives \(c_{M_1,M_2}^{G_1,G_2} J(x)=y\).

In VII.9.5 the smaller triple comes from the simply connected covers of
the proper Levi subgroups. The statement uses that triple through its
bound, good places, pushforward formulas and commutation. It does not
construct the smaller triple or assert these geometric hypotheses.
