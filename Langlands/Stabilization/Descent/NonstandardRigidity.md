# Rigidity and Galois orbit sizes of nonconstant components

`NonstandardRigidityStatement` gives a way to check the orbit inequality
in `Bound.Restriction`. It is a consequence of the Cartan restrictions
behind the profiles of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, III.6.1, p. 376. The intended use is the
induction on Levi covers in vol. 2, VII.9.5, p. 929.

Let $R$ be a connected component of the simple diagram of the second
group of a nonstandard triple. Suppose that its simple scales are
nonconstant. If two automorphisms of the absolute root datum have
the same image of $R$ as a set of root indices, they agree on every
vertex of $R$. The automorphisms may move the chosen base.

Now take a second pinned group over the same field, with a component $S$
of its simple diagram, and an injection $e$ from its absolute root indices
to those of the group containing $R$. Suppose that for each $x\in S$
there exists $y\in R$ such that for every Galois automorphism $\sigma$,
$$
  e(\sigma x)=\sigma y.
$$
Then the number of Galois translates of $S$ is at most that of $R$.
Here both numbers count distinct sets of absolute root indices, as in
`Bound.degree`. No condition on the scales of $S$ is needed.
