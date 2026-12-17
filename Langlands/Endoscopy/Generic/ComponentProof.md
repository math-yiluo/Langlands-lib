# Recovering the generic member by character orthogonality

`Langlands.Endoscopy.Generic.component` proves
[`ComponentStatement`](Component.md), the finite inference from equation (†)
in Appendix D.3 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin. It takes
the off-identity relation as a hypothesis. The argument applies to any finite
group $S$, including a nonabelian component group.

Write $c_a$ for the indicator of genericity, $\chi_a$ for the character of
$\rho_a$, and $\tau$ for the trivial complex line. Set

$$
F(x)=\sum_{a\in I}c_a\chi_a(x),\qquad k=\frac{F(1)-1}{|S|}.
$$

The lemma `coefficient_difference` tests $F-1$ against the character of an
arbitrary irreducible representation $\sigma$. By `OffIdentity` only $x=1$
contributes to the sum. Expanding $F$ and applying
`Representation.char_orthonormal` gives

$$
\sum_{a\in I}c_a[\sigma\simeq\rho_a]-[\sigma\simeq\tau]
=\frac1{|S|}\sum_{x\in S}(F(x)-1)\chi_\sigma(x^{-1})
=k\dim\sigma,
$$

where brackets denote indicators. For $\sigma=\rho_b$, injectivity on
isomorphism classes reduces the first sum to $c_b$.

Suppose no generic member has label isomorphic to $\tau$. Testing with
$\sigma=\tau$ gives $k=-1$, even if the trivial line is absent from the
family entirely. Every label $\rho_b$ inequivalent to $\tau$ would then
satisfy $c_b+\dim V_b=0$. Lean transfers this equality from $\mathbb C$ to
$\mathbb N$. Irreducibility makes $V_b$ nonzero, so its dimension is
positive. Thus all labels would be trivial, contradicting injectivity since
$|I|>1$.

Choose a generic $a$ with $\rho_a\simeq\tau$. Its character is identically
one by `Representation.char_iso`. The coefficient equation at $a$ now gives
$k=0$. At every generic $b$ the same equation forces $\rho_b\simeq\tau$,
so injectivity gives $b=a$. These are precisely the assertions of `Strong`.
