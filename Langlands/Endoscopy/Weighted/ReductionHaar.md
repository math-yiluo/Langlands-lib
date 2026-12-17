# A torus measure from the positive subgroup and the inertia action

Let $F$ be a nonarchimedean local field with residue cardinality $q$. Let
$T$ be an affine torus over $F$ and let $e$ identify the free abelian group
$X$ with its geometric character lattice over the separable closure of $F$.
In these coordinates `torusInertiaFixed e` is
$$
  D=(\mathbf Q\otimes_{\mathbf Z}X)^{I_F}.
$$
Here `separableInertia F` uses the kernel of the action on the separable
closure's residue field, and `latticeAction` conjugates the actual character
action through $e$. Write $d=\dim_{\mathbf Q}D$. The nonnegative real
`reductionMass e` is $q^{-d/2}$. With $P=$ `torusPositive T hT`, the predicate
`ReductionHaar e hT mu` means that $\mu$ is a Borel Haar measure on $T(F)$
and $\mu(P)=q^{-d/2}$.

`ReductionHaarStatement` states positivity of this number and existence
and uniqueness of such a measure. The common kernel $K$ of all rational
character absolute values is compact, contains $P$ and contains every
compact subgroup. For any compact subgroup $V$ containing $P$, including
$K$, the index $[V:P]$ is finite (`0 < P.relIndex V`) and the measure satisfies
$$
  \mu(V)=[V:P]q^{-d/2}.
$$
Thus the mass for comparing with a normalization giving the maximal compact
volume one is $[K:P]q^{-d/2}$. See Halleck-Dubé, *The weighted fundamental
lemma for non-split groups*, p. 149 before Definition 16.1. Remark 17.7
instead requires compatible measures for a nonstandard pair.

The definition uses the torus form of the mass in Waldspurger, *Endoscopie
et changement de caractéristique*, §§2.2–2.3 and Lemma 3.1.1(1). In the tame
setting, the group of inertia fixed points of the split residue torus has
character group the inertia coinvariants. Its dimension is the rational
rank of the coinvariants, equal by finite-group averaging to $d$. The
positive subgroup describes the kernel when the reduction has an open
pro-$p$ kernel of prime-to-$p$ index in $K$, by `TorusPositiveStatement`.
These facts explain the normalization. The statement treats the intrinsic
measure directly and makes no assertion about the special fibre of a
chosen integral model.
