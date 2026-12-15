# The invariant pairing criterion for conjugate self-duality

`conjugateDualityPairing` proves [ConjugateDualityPairingStatement](ParityComparisonStatement.md)
for every group $\Gamma$, conjugation datum $(c,d)$ and representation
$\rho\colon\Gamma\to\mathrm{GL}_N(\mathbb C)$, including $N=0$.
The [duality convention](ConjugateDuality.md) puts the conjugate action on
the first argument of a complex bilinear form. The criterion concerns only
invariance, so the square $d$ and the choice of parity play no role.

Fix $g\in\Gamma$ and write $C=\rho(c(g))$ and $R=\rho(g)$. For any matrix
$A$, let $B_A(x,y)=x^t A y$ on column vectors. The lemma `gram_invariant_iff`
first uses extensionality to express invariance as equality of the form
$(x,y)\mapsto B_A(Cx,Ry)$ with $B_A$. By `Matrix.toBilin'_comp` the first
form has Gram matrix $C^t A R$. The matrix-to-form equivalence is injective,
so we get
$$
  (\forall x,y,\ B_A(Cx,Ry)=B_A(x,y))
  \iff C^t A R=A
  \iff A R=(C^{-1})^t A.
$$
The last step multiplies on the left by $(C^{-1})^t$ in one direction and
by $C^t$ in the other. These are ordinary transposes because the pairing is
bilinear over $\mathbb C$.

Starting from an invertible intertwiner $A$, take $B_A$. Its nondegeneracy
follows from $\det A\ne 0$ by `LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero`,
and the calculation gives invariance for every $g$. Conversely, surjectivity
of `Matrix.toBilin'` writes any invariant pairing as $B_A$. Nondegeneracy
gives $\det A\ne 0$ by the same criterion, so `GeneralLinearGroup.mkOfDetNeZero`
packages $A$ as an invertible matrix. The calculation then gives the required
intertwiner from $\rho$ to $(\rho\circ c)^\vee$.

This is the unsigned part of the coordinate comparison in Mok,
`mok-1206-0882-v5`, §2.2, pp. 11–12, (2.2.4) and the first equation of
(2.2.6) (PDF SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`).
The calculation uses only linear algebra and therefore applies beyond the
admissible representations considered there.
