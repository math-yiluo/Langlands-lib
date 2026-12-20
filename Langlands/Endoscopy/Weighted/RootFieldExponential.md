# Exponentiation in a character field

Let $T$ be a torus over $F$ and $\alpha$ a character over a splitting
field $E$. Write $K_\alpha$ for the subfield of $E$ fixed by the
stabilizer of $\alpha$. `rootFieldCharacter` is the map
$T(F)\to K_\alpha$ given by `rootFieldValue`, with its multiplicative
law. Scalar extension and evaluation at a character both preserve
multiplication and the identity. Consequently a point $\epsilon$ killed
by an integer $n$ prime to $p$ gives a prime-to-$p$ root of unity in
each character field.

## Passage to the character field

Suppose $F$ is a nonarchimedean local field of characteristic zero and
residue characteristic $p$. The splitting field is a finite extension
with a complete ultrametric field norm and continuous structural map.
`torusCharacterField_complete` restricts the structural map to
$K_\alpha$ and composes it with $\mathbb Q_p\to F$. Finite dimensionality
over $\mathbb Q_p$ then gives completeness for the restricted norm.

`rootField_exponential` assumes `TorusExponentialStatement`, the
splitting condition and `WaldspurgerGroupBound` for the torus. Let $X$
be topologically nilpotent and let $g$ satisfy `IsLieExponential` at
$X$. In $K_\alpha$, writing $x=d\alpha(X)$, the conclusions are

$$
  \lVert p\rVert<1,\qquad
  \lVert x\rVert^{p-1}<\lVert p\rVert,\qquad
  \alpha(g)=\exp(x).
$$

The norm inequalities descend by restriction. The radius in Waldspurger,
*Endoscopie tordue*, Appendix B, p. 77, permits use of `hasSum_root_exp`
in $K_\alpha$. Mapping this series into $E$ gives the series in the
character test for $g$, so uniqueness of the sum gives the identity.

## The shifted exponential

For $p>2$, $\zeta=\alpha(\epsilon)$ and $x$ as above, the equalities
$\zeta\exp(x)=\pm1$ hold precisely when $\zeta$ equals the corresponding
sign and $x=0$. Indeed $\lVert\exp(x)-1\rVert=\lVert x\rVert<1$, while
a prime-to-$p$ root of unity other than one has distance one from one.
Apply this argument also to $-\zeta$ for the negative sign.
`rootField_regular_iff` therefore tests `Regular` at $\epsilon g$ by
requiring $x\ne0$ on an active orbit. The test is independent of the
auxiliary multiplicative character.

For a finite list of characters, `rootField_correctedDeltaII` applies
`correctedDeltaII_factor` in the individual fields. For tame auxiliary
characters and nonzero linear denominators $b_i$, the corrected product
at $\epsilon g$ is `rootConstant` times `rootLinearProduct` on the
$d\alpha_i(X)$. The constant uses only the root data, $\alpha_i(\epsilon)$
and $b_i$. The convention is Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, I.2.2, pp. 32–33, with case (c) divided by
the character value at two according to Waldspurger's errata, §2.
The product here allows arbitrary finite indexing. Identifying the
characters and fields for an endoscopic diagram and accounting for the
compensating sign in the absolute factor are separate questions.
