# Local descent coefficients

The conventions are those of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.2, printed p. 185, II.1.7,
p. 199, and II.1.14(b), pp. 233–234.

## Measure ratio

Take Levi spaces $\tilde R\subseteq\tilde M,\tilde L\subseteq\tilde G$,
with both intermediate spaces containing $\tilde R$. In a common real
Euclidean cocharacter space write `aG`, `aR`, `aM`, `aL` for the
**twisted** split components. They satisfy
$a_G\subseteq a_M,a_L\subseteq a_R$. Use the invariant positive form
of II.1.2, restricted to the subspaces. Thus
$\mathcal A_{\tilde R}^{\tilde M}=a_R\cap a_M^\perp$, and likewise
for the other pairs.

`descentD aG aR aM aL` is `Langlands.GMFamily.dDescent aM aG aR aL`.
For the addition map

$$
\mathcal A_{\tilde R}^{\tilde M}\oplus
\mathcal A_{\tilde R}^{\tilde L}\longrightarrow
\mathcal A_{\tilde R}^{\tilde G}
$$

the coefficient vanishes unless this is an isomorphism. In equal
dimensions `GMFamily.measureFactor` computes the volume spanned by
the concatenated orthonormal bases. That volume vanishes in the
dependent case. In the isomorphism case it is the ratio of the
target measure pulled back by addition to the product measure, in
the direction specified on p. 199. If `aG = GMFamily.centralSpace R₀`
for ambient roots `R₀`, the formula unfolds to
`GMFamily.dCoeff R₀ aR aM aL`. In particular, the argument `aG`
allows the actual twisted centre to be specified directly.

## Stable coefficient

When the triplet is quasi-split and inner, `DescentComplementary`
uses the decomposition on p. 233,
$\mathcal A_M^G\oplus\mathcal A_L^G=\mathcal A_R^G$.
The two summands here are the orthogonal complements inside
$\mathcal A_R^G$ of the two source spaces of the addition map above.
`descentE` is zero outside this case. Under the decomposition it gives

$$
e^{\tilde G}_{\tilde R}(\tilde M,\tilde L)
=\frac{d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)}
 {[(Z(\widehat M)^{\Gamma_F}\cap Z(\widehat L)^{\Gamma_F})
      : Z(\widehat G)^{\Gamma_F}]} .
$$

The inputs `ZG`, `ZM`, `ZL` are the full fixed centres in a common
group, with `ZG ≤ ZM ⊓ ZL`. The finite index of p. 234 is therefore
`ZG.relIndex (ZM ⊓ ZL)`. There is no global twisting factor in this
local formula. `matrixDescentE` takes the centres from
`Langlands.Stabilization.Coefficient.fixedG`. The two homomorphisms
are to be the embeddings induced by realizing the dual Levi groups
inside the common dual group. The formulas are defined on general
subspaces and subgroups. Verifying the stated containment, finiteness
and embedding properties for specific geometric data is separate.
