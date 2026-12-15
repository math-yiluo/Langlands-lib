# The general linear image of even orthogonal sections

The general linear description in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §1.5, pp. 19–20,
uses parity $+1$ and the discriminant character as determinant for an even
orthogonal parameter. The following comparison isolates the linear algebra
behind that description. Its source group $\Gamma$ is arbitrary. Thus the
comparison itself does not address continuity, algebraicity or boundedness.

Fix $n=m+1$ and a character $\chi:\Gamma\to\mathbf Z^\times$.
`complexSign` is the induced character with values in $\mathbf C^\times$.
`orthogonalBasis` numbers the coordinate basis of the split orthogonal
space by $\operatorname{Fin}(2n)$. No particular ordering is required.
`orthogonalGL` expresses a full orthogonal transformation in that basis.
Composing with the standard realization of a section $\varphi$ gives
`OrthogonalSection.toGL`, denoted $r_\varphi$.

`OrthogonalParityStatement` asserts two comparisons.

* A representation $\rho:\Gamma\to\mathrm{GL}_{2n}(\mathbf C)$ satisfies
  `Parameter.ForEvenO` for this complex character exactly when it is
  linearly isomorphic to $r_\varphi$ for some section $\varphi$ over $\chi$.
* The representations $r_\varphi$ and $r_\psi$ are isomorphic exactly when
  `OrthogonalSection.Intertwines` holds for some special isometry $h$ and
  some sign $a$. Both components are allowed, so the comparison retains
  the distinction between special conjugacy and full conjugacy.

## Equivariant comparison of forms

The auxiliary theorem `invariant_symmetric_congruence` is proved here.
Let $B,D$ be nondegenerate symmetric bilinear forms on a finite-dimensional
complex vector space, both invariant under every member of a family of
automorphisms. The two maps to the dual define an automorphism $A$ by
$B(Ax,y)=D(x,y)$. Symmetry makes $A$ self-adjoint for $B$. Invariance and
surjectivity of each family member show that it commutes with $A$.
Induction on powers and then on polynomials preserves both properties.
Applying `Langlands.complexPolynomialRoots` with exponent two gives a
polynomial $T$ in $A$ with $T^2=A$. It is injective, hence bijective, and
$B(Tx,Ty)=B(Ax,y)=D(x,y)$.

In particular one can pull a target form back along an arbitrary linear
intertwiner, then correct the intertwiner by such a commuting change of
variables. Taking the family to be trivial also compares two forms without
a group action. The auxiliary argument requires no semisimplicity.
