# Split symplectic and odd special orthogonal matrices

`Langlands.Endoscopy.SplitBC` uses columns in the basis order of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin (AGIKMS). We use their splitting over a
characteristic-zero field $F$. The definitions also elaborate over an arbitrary
field. In particular, evaluation of the polynomial involving division by two
in characteristic two carries no pinning claim. There are no topological
assumptions.

## Matrix groups and flags

Write $J_d$ for the $d$ by $d$ antidiagonal of ones. For each `Family` the
matrix subgroup `points` uses `UnitaryGroup.ofForm` with the identity on
coefficients, so $g^tQg=Q$ with $Q$ given by `gram`.

| Family | `size` $d$ | $Q$ | Additional equation | `dual` |
|---|---|---|---|---|
| `sp` | $2n$ | $\left(\begin{smallmatrix}0&J_n\\-J_n&0\end{smallmatrix}\right)$ | none | $\mathrm{SO}_{2n+1}(\mathbb C)$ |
| `oddSO` | $2n+1$ | $J_{2n+1}$ | $\det g=1$ | $\mathrm{Sp}_{2n}(\mathbb C)$ |

`standard` is inclusion of the dual subgroup in the complex general linear
group in the indicated dimension. This uses the sign and dimension conventions
of §1.5. In particular the determinant cut on the odd group distinguishes
special from full orthogonal matrices.

`flag k` spans the first $k$ coordinate vectors (all vectors of the basis if
$k\ge d$). The first $n$ steps are isotropic by the antidiagonal pairing.
`borel` and `unipotent` pull back the Library's `upperTriangularSubgroup`
and `upperUnipotent` along the inclusion in GL. Thus the latter has every
diagonal entry one. This uses the full flag, as opposed to the single
subspace used by `EpsilonHermitianForm.siegelParabolic`.

For $t\in(F^\times)^n$, `diagonal` uses `weight` to put $t_1,\ldots,t_n$
first and $t_n^{-1},\ldots,t_1^{-1}$ last. The odd middle entry is one.
`torus` pulls the range of this homomorphism back to `points`.

## Pinning and character

Here we number positions from one. Lean uses `Fin n`, and `row` and `nextCol`
embed the index of the simple root as the two successive positions $i,i+1$.
Put $\bar i=d+1-i$. The table gives `simpleRoot`, `rootVector` and the
correction term $C$ in `rootMatrix` $x_i(a)=I+aX_i+C$.

| Root | $\alpha_i(t)$ | $X_i$ | $C$ |
|---|---|---|---|
| $i<n$ | $t_i/t_{i+1}$ | $E_{i,i+1}-E_{\overline{i+1},\bar i}$ | $0$ |
| $i=n$, Sp | $t_n^2$ | $E_{n,n+1}$ | $0$ |
| $i=n$, odd SO | $t_n$ | $E_{n,n+1}-E_{n+1,n+2}$ | $-a^2 E_{n,n+2}/2$ |

These polynomials come from exponentiating the displayed vectors of A.3.
The square of the last odd orthogonal vector is $-E_{n,n+2}$ and its cube
vanishes. Every other square vanishes. `RootLaws` specifies the value at
zero, the addition law and membership of each GL realization in the group
and the upper unitriangular subgroup. `rootHom` bundles these matrices given
those laws. The inverse comes from evaluation at $-a$ by `toHomUnits`, so
the membership clause applies without a further invertibility assumption.
This file does not prove `RootLaws`.

`coordinate i` is the restriction of `UpperUnipotent.adjacentEntry` to
$U$, with value $u_{i,i+1}$ in the additive group of $F$ written
multiplicatively. Using exactly these $n$ entries gives the pinned character

$$\chi(u)=\psi_F\Big(\sum_{i=1}^n u_{i,i+1}\Big).$$

Indeed each $x_i(a)$ places $a$ at its own selected entry and zero at all
other selected entries. The reflected entry lies outside the sum. This
explains the coefficient one even for the short root. `whittaker` takes
any `AddChar F ℂ`, using `toHomUnits` for values in $\mathbb C^\times$.
For a Whittaker datum take $\psi_F\ne 1$. Rank zero gives an empty product.
`functionals` specializes `Whittaker.functionals` to this subgroup and
character for a complex representation in an independent universe.

## Source

AGIKMS, `agikms-2410-13504-v3-pdf`, §1.2 pp. 16–17 (splitting and
Whittaker datum), §1.5 pp. 19–20 (standard dimensions, signs and
determinants), A.3 pp. 140–141 (symplectic and odd special orthogonal
matrices and simple root vectors). PDF SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The exponential polynomials and adjacent-entry formulas are coordinate
consequences of the pinning. Measures and classification are outside this
construction.
