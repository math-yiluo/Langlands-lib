# Genericity of the pinned characters in split types B and C

`Langlands.Endoscopy.SplitBC.whittakerStatement` proves
[`WhittakerStatement`](SplitBCStatement.md) for $\mathrm{Sp}_{2n}$ and
$\mathrm{SO}_{2n+1}$ over any characteristic-zero field $F$. Given a
nontrivial additive character $\psi$ with values in $\mathbb C^\times$,
the [pinned character](SplitBC.md) $\chi$ of the upper unitriangular subgroup
$U$ satisfies

$$\chi(u)=\psi\left(\sum_{j=0}^{n-1} u_{j,j+1}\right),\qquad
  \chi(x_i(t))=\psi(t)\quad(0\le i<n).$$

Here indices start at zero. For each $i$, the statement takes `RootLaws`
for that index to form the homomorphism $x_i$ called `rootHom`.

## Evaluation and restriction

In `whittaker_val`, `MonoidHom.finsetProd_apply` evaluates the product of
coordinate homomorphisms at $u$. Their values lie in `Multiplicative F`,
the additive group of $F$ written multiplicatively. Thus `toAdd_prod`
turns this product into a sum, and `coordinate_toAdd` identifies the
summands with $u_{j,j+1}$. Applying $\psi$ gives the first formula. At
rank zero the sum is empty, so the character is trivial and there are no
simple roots to test.

For `whittaker_comp_rootHom`, equality of homomorphisms into
$\mathbb C^\times$ reduces by extensionality to equality of their complex
values at each parameter $t$. The underlying matrix of $x_i(t)$ is
`rootMatrix b i t`. The [entry computation](SplitBCCoordinateProof.md)
`rootMatrix_adjacent` gives

$$\sum_{j=0}^{n-1} x_i(t)_{j,j+1}=\sum_{j=0}^{n-1}\delta_{ji}t=t.$$

In particular, the reflected and quadratic terms for the final odd
orthogonal root contribute nothing to this sum. The restriction is exactly
`ψ.toMonoidHom.toHomUnits`. Both formulas hold even for the trivial
character. Finally `AddChar.ne_one_iff` supplies a $t$ with $\psi(t)\ne 1$
when $\psi\ne 1$. If a restriction were trivial, evaluating it at this $t$
and taking the underlying complex value would give $\psi(t)=1$.

The computation uses the splitting and character conventions of AGIKMS,
`agikms-2410-13504-v3-pdf`, §§1.1–1.2, pp. 16–17, and the root vectors of
Appendix A.3, pp. 140–141 (PDF SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The source fixes a local field and a unitary additive character. The
algebraic restriction calculation needs neither topology nor unitarity.
