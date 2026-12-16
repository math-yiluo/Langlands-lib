# Commuting actions on the affine Lie scheme

`Langlands.GroupScheme.Lie.vectorAction_spec` proves `VectorActionStatement`
for any commutative ring $R$ and any group scheme $G$ affine over
$\operatorname{Spec} R$. The proof uses the dual-number description of
points of `vectorScheme G` and requires no smoothness or finiteness hypothesis.

`vectorActions G` chooses the pair given by the theorem. Its two projections
`adjointAction G` and `dilationAction G` are left scheme actions of $G$ and
$\mathbb G_m$ respectively. For a commutative $R$-algebra $A$, let $v_A$ be
`vectorPoints G A`. This equivalence identifies the kernel of reduction
$G(A[\varepsilon]/(\varepsilon^2))\to G(A)$ with the $A$-points of the Lie
scheme. Write $\iota$ for the constant lift to dual numbers. Then

\[
  g\cdot v_A(x)=v_A(\iota(g)x\iota(g)^{-1}),\qquad
  t\cdot v_A(x)=v_A(u x),
\]

where $u\in A^\times$ corresponds to $t$ under `Gm.affinePointsEquiv`.
These are `adjointAction_act_vectorPoints` and
`dilationAction_act_vectorPoints`. The first formula uses `G.adjoint A g`,
the linear map given by that conjugation. Its compatibility with scaling by
every $c\in A$, including nonunits, is `adjointAction_act_vectorPoints_smul`.
The equation $g\cdot(t\cdot v)=t\cdot(g\cdot v)$ holds on every test scheme
by `adjointAction_dilationAction_commute`.

## Proof

Let $H$ be a group scheme over the same base. Suppose that for each $A$,
$H(A)$ acts on the kernel by a representation $\rho_A$ and that the
representations commute with change of coefficients. On affine points of
$H\times_R\operatorname{Lie}(G)$ use the rule

\[
 (h,v)\longmapsto v_A\bigl(\rho_A(h)(v_A^{-1}(v))\bigr).
\]

`realize` proves naturality of this rule by writing $v=v_A(x)$ and applying
`vectorPoints_naturality` before and after the representation. The affine
point gluing theorem `exists_over_hom` gives a morphism over the base.
Precomposing this morphism with a pair of points recovers the displayed rule.
By `over_hom_ext` the two action laws can be tested after precomposition
with all affine points. There they follow from preservation of identity and
multiplication by $\rho_A$. `schemeActionOfPointLaws` turns the morphism
and these laws into a scheme action.

For $H=G$, take `G.adjoint A` and apply `adjoint_naturality`. For
$H=\mathbb G_m$, `realizeDilation` composes the affine unit equivalence,
the inclusion of units in $A$, and `Algebra.lsmul` on the kernel. Under
an algebra map $f:A\to B$, `Gm.affinePointsEquiv_naturality_of_left` sends
$u$ to $f(u)$. Semilinearity of `lieKernelMapLinear G f` therefore gives
the required compatibility for dilation.

Finally, `commute_of_represents` pulls the two composites back to each
affine refinement by `SchemeAction.naturality`. Writing the pulled-back
point as $v_A(x)$, the two formulas reduce commutation to $A$-linearity
of `G.adjoint A g`. The same linearity proves the formula for all scalars.

This is an internal derivation from `Lie.VectorSchemeProof`, `Lie.Adjoint`,
`CocharacterAffineTransport` and `Langlands.AlgebraicGeometry.AffinePointGluing`.
The geometric motivation and the scope of the arbitrary-ring formulation
are described in [the statement](VectorAction.md).
