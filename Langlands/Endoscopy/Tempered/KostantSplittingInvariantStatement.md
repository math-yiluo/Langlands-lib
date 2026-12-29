# The splitting invariant for a torus in Kostant position

`Langlands.Endoscopy.Tempered.KostantSplittingInvariantStatement` is a
version of the Kostant section computation of Kottwitz, *Transfer factors
for Lie algebras*, §§5.5–5.9, pp. 136–137, for the splitting invariant
used in the change of splitting in AGIKMS, Appendix D, Lemma D.3.1,
pp. 185–188. The chart, torus identification and root coordinates are
explicit inputs to this version.

Let $K/F$ be a field extension with $K$ infinite. Let $G$ be affine and
locally of finite type over $F$, with rational splitting $d$. Write $q$
for its split pinning over $K$. The pinning $p$ has the same torus, root
datum and base and uses the root vectors $c_a X^q_a$, where
$\sum_a c_a\alpha_a^\vee$ is the principal cocharacter for $p$. Assume
`GoodCharacteristic K p.base`.

Fix a regular Cartan point $z$ and a `KostantChart` $W$ for $z$ with
the inverse of the canonical affine base change equivalence as its group
map. This includes equivariance for the adjoint action, stability of the
two unipotent subgroups under coefficient automorphisms and invariance
of the Cartan parameters on the Weyl invariant algebra. Take a Lie vector
$Y$ fixed by $\operatorname{Aut}(K/F)$ such that $W.\mathrm{lie}(Y)$
is a Kostant value for $z$. Suppose $h\in G(K)$ maps in the chart to a
normalized lift from $z$ to this value, with trivial torus coordinate in
the ordered big cell.

Let $i:T\to G$ be a maximal torus. Suppose the isomorphism $e$ from
the pinned torus to $T_K$ is conjugation by $h$ on points. Given a
unit-valued function $A$ on the geometric characters of $T$ such that
$$
 A(\alpha_j\circ e^{-1})=d\alpha_j(z)
$$
for each pinned root, the conclusion is `IsSplittingInvariant d i A 1`.
Thus the identity class has a representative satisfying the splitting
cocycle formula. The statement imposes no constraint on $A$ away from
the transported roots and makes no uniqueness claim for that class.
