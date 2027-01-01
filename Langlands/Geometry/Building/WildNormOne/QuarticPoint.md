# The quartic and its rational norm-one point

Let $F$ be a nonarchimedean local field of characteristic two, $t$ a
uniformizer and $\zeta^2+\zeta+1=0$ in $F$. The elements $0,1,\zeta,1+\zeta$
form the field of four elements in $F$.

`QuarticPointStatement` asserts that there is a finite Galois extension
$D/F$ and $v\in D$ satisfying `IsQuartic F D t v`. This predicate records
$[D:F]=4$, $D=F(v)$, $v^4+v=t^{-1}$ and $N_{D/F}(v)=t^{-1}$. For each
$c\in F$ with $c^4=c$ it also gives an $F$-automorphism $v\mapsto v+c$.
The statement supplies an $F$-rational point $x$ of the torus with
coordinate $1+tv$.

The abbreviation `torus F D` denotes `WeilGm.normOneCommGroupScheme`,
the group-scheme kernel of the determinant norm on the Weil restriction
of the multiplicative group. The homomorphism `coord F D` first applies
the kernel inclusion `WeilGm.normOneι` on rational points and then
`WeilGm.rationalUnitsEquiv` to obtain a unit of $D$. The definition of
`torus` needs only finite dimensionality. The Galois assumption in the
conclusion gives separability, as required by
`WeilGm.normOne_isTorus_of_finite_separable`.

## Origin

This is the lower field construction in the section “Fields and point” of
[the wild norm-one torus example](../../../../notes/errata/kaletha-prasad-2023-bruhat-tits-new-approach.md),
with the uniformizer and the four constants as the only extra local
field data. For $u=1/v$ the equation becomes $u^4+tu^3+t=0$, which is
Eisenstein. The roots of the original polynomial differ by the four
constants. Its constant coefficient gives the norm of $v$. Finally
$1+tv=tv^4$ has norm $t^4(t^{-1})^4=1$, which explains why the coordinate
specifies a point of the kernel.
