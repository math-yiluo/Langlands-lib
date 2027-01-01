# A pinned rational unitary chart with prescribed origin

`Langlands.Stabilization.Descent.unitaryChart` proves `UnitaryChartStatement` by constructing one `UnitaryOrbit.Chart`. The construction refines the one in `PairExpansionUnitaryGeometricProof`. To control the origin, it exhibits the pinning on the quasi-split form and specifies the inner factor relating the two twists before constructing the twisted inner form.

## Root vectors and the alternating form

Over $K=\overline{\mathbb Q}$ use the diagonal torus of $SL_4$ and the three maps
$$
 x_i(t)=1+tE_{i,i+1},\qquad 0\le i<3.
$$
The dual-number calculation `vector_matrix` evaluates each derivative at the standard tangent vector of the additive group. It gives exactly $E_{i,i+1}$, which is nonzero and lies in the weight space for the ratio of the two successive diagonal characters. `SpecialLinear.FinSucc.exists_coordinateRootDatum` identifies these weights with a base. Each of the three one-dimensional spaces can therefore be trivialized by sending $1$ to this derivative. Transport this pinning to the geometric fibre of the quasi-split group via its splitting $f$.

Write $J=\operatorname{diag}(1,-1,1,-1)S$ with $S$ the antidiagonal permutation matrix. In the splitting, the automorphism $\theta_J$ is determined by $YJX^t=J$ for $Y=\theta_J(X)$. The signs in $J$ give
$$
 x_{2-i}(t)Jx_i(t)^t=J.
$$
Thus $\theta_J$ reverses the simple roots while preserving the scalar parameters. Since $J$ has rational entries, this duality commutes with entrywise conjugation. It also commutes with conjugation followed by the same duality. `rational_J` descends the resulting automorphism to the rational quasi-split group.

## Descent of the pinning

[The lemma `UnitaryOrbit.FrameProof.torus_mem`](UnitaryFrameProof.md) characterizes the diagonal torus on geometric points. Every diagonal element of determinant one centralizes that torus, which equals its own centralizer. Entrywise conjugation and alternating duality preserve diagonality. The smoothness of the torus allows the pointwise stability to give equality of subgroup functors under Galois transport. `descend_torus` uses effective descent of Galois-invariant closed subgroups and reflects commutativity through the field extension.

For a Galois element $\tau$ the parameter on the transported additive group is $\tau(t)$. On the unitary group the line index is unchanged on the trivial quadratic branch and reversed on the other branch. `semilinear_curve` in `UnitaryScalarDescent` upgrades this equality on points to equality of the transported homomorphisms by reducedness of the additive group and density of its $K$-points. The scalar descent formula for the derivative now gives the semilinear action on the chosen vectors. Distinct weights have disjoint weight spaces, so the vectors determine their indices. The group law for Lie transport gives the group law for the permutations. Applying uniqueness of the weight again, on the base change of the descended torus, identifies the resulting character action. `SplitPinning.rootMapsGaloisCompatible_of_rootVectors` supplies compatibility of the normalized whole root maps.

Finally, alternating duality and its inverse preserve the torus on points and hence as a closed subgroup. Its differential carries each chosen vector to the reversed one. Factor the automorphism by `PinnedTwist.exists_pinned` into a pinned automorphism followed by an inner one. The inner factor still normalizes the torus and permutes the specified vectors, so `PinnedTwist.inner_trivial` makes it the identity. This proves that the descended $\theta_J$ preserves the Galois-compatible pinning just constructed.

## The common chart

`pairExpansionUnitaryArithmetic` and `split_form` from the unitary example supply the two forms and their point charts. The first uses $P=\operatorname{diag}(1,1,1,-1)$ and the second uses a scalar multiple $iJ$ with $i^2=-1$. An entry of the latter matrix places $i$ in the image of the quadratic field. For the supplied $a$ with $a^4=-1$, one has $a^2=\pm i$. The involution $\sigma$ satisfies $\sigma(a)a=1$, so it moves $a^2$. Every Galois element on the nontrivial branch acts on the quadratic field as $\sigma$ does. Hence the branch in the arithmetic data agrees with `UnitaryOrbit.outer a` on the entire Galois group.

Identify the two geometric fibres by their splittings. The matrix $R=aPJ^{-1}$ has determinant one, and $RJ=aP$ gives
$$
 \theta_P(X)=R\theta_J(X)R^{-1}.
$$
`inner_chart` lifts $R$ to a geometric point, uses its image on the quasi-split side as the origin, and uses that very point on the nontrivial branch of the group cochain. On the trivial branch the cochain is $1$. The same matrix identity gives compatibility of the twists and group descent on the nontrivial branch. Equality on geometric points implies equality of the scheme isomorphisms by smoothness of the source and separatedness of the target. The `InnerFormCochain` identities for `zeta` then give centrality, the defect formula and descent of the twisted space.

As in `PairExpansionUnitaryGeometricProof`, the involutive duality on the first form gives quasi-semisimplicity. The full stabilizer of the identity consists of the determinant-one isometries of $P$. The commutant calculation `SpecialPrenormObstruction.unitary_commutant` gives split regularity, ellipticity and triviality of the positive twisted centre by the corresponding unitary example lemmas. At $\sigma$ the cochain has matrix $R$, so `SpecialPrenormObstruction.unitary_geometric_obstruction` excludes a special endpoint at every geometric translate of the identity for this same twisted inner form.
