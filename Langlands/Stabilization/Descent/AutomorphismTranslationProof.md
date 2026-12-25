# Proof of the central translation formula

`automorphismTranslation` proves
[AutomorphismTranslationStatement](AutomorphismTranslation.md), following
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`,
VI.6.4, printed p. 708.

Let $x$ be an automorphism of $D$. The self-equivalence condition gives
$x\tilde s x^{-1}=z\tilde s$ with $z\in Z(\widehat G)$. For $y$ in the
endoscopic extension write $h$ for its matrix coordinate and $w$ for
its projection. In the convention of `EndoscopicDatum.conj` we have
$$
\tilde s h=c(w)h\tilde s,
$$
where $c$ is the actual cocycle `D.cocycle`. The proof uses only this
representative and the fact that its values lie in $Z(\widehat G)$; the
class $a$ plays no role. Apply the relation to $x^{-1}yx$ and conjugate
back by $x$. This is possible since $x$ normalizes the extension and
commutes with $c(w)$. Thus $z\tilde s$ satisfies the same relation as
$\tilde s$. Substituting the two formulas and cancelling $c(w)$ and
$\tilde s$ gives $hz=zh$.

For any element of the ambient $L$-group the section in `D.split` gives
an element of the endoscopic extension with the same projection. Their
quotient lies in $\widehat G$. It too commutes with $z$, which therefore
belongs to `fixedG L`. This proves the left translation formula.
Cancellation gives multiplicativity because $x$ centralizes every such
factor and these factors commute with each other.

Finally, conjugation by the inverse twist preserves the fixed centre.
`twistFixed` uses the two normalization hypotheses on the matrix twist,
one to preserve the dual group and the other to test commutation against
all lifts. Since $\tilde s\widehat\theta^{-1}\in\widehat G$, the right
factor is $\widehat\theta^{-1}z\widehat\theta$. This gives the second
homomorphism and the right coset asserted in the remark.
