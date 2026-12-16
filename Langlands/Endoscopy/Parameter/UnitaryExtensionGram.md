# Gram relations for a fixed lift

`Langlands.Endoscopy.Parameter.UnitaryExtension.gram` proves
[`GramStatement`](UnitaryExtension.md) for a group $W$, a subgroup $H$ of
index two, a lift $c\in W\setminus H$, $N>0$, a representation
$\rho:H\to\mathrm{GL}_N(\mathbb C)$ and a fixed $C\in\mathrm{GL}_N(\mathbb C)$.
Write $\gamma(h)=c^{-1}hc$, $d=c^2$, $\varepsilon=(-1)^{N-1}$ and
$A=\Phi C^{-1}$, where $\Phi$ is the signed antidiagonal matrix.
The proof uses $AC=\Phi$ in both relations.

## Invariance

Write $T(X)=(X^{-1})^t$. By `glTwist_one` and `twist_apply`, the action is
$\theta(X)=\Phi T(X)\Phi^{-1}$ with ordinary transpose. Since $\Phi^2$ is
central (`signedAntidiagonalUnit_mul_self_comm`), `phi_theta` gives
$$
\Phi\theta(X)=\Phi^2 T(X)\Phi^{-1}=T(X)\Phi.
$$
For $X=\rho(\gamma(h))$ and $Y=\rho(h)$, `invariant_iff` multiplies the
first relation on the left by $A$ and then cancels $C$ on the right.
$$
YC=C\theta(X)\iff AYC=T(X)AC\iff AY=T(X)A\iff X^t A Y=A.
$$
The last step multiplies by $T(X)^{-1}=X^t$. These cancellations take place
in the general linear group. Equality there is equivalent to equality of the
underlying matrices by `Units.val_inj`.

## The square of the lift

The inverse in `signedAntidiagonalUnit` is $\Phi^t$, and
`signedAntidiagonal_mul_self` gives $\Phi^2=\varepsilon I$. Thus `signed_square`
computes
$$
A(C\theta(C))=\Phi^2 T(C)\Phi^t
=\varepsilon (C^{-1})^t\Phi^t=\varepsilon A^t.
$$
Multiplication by $A$ on the left therefore takes $C\theta(C)=\rho(d)$
to $\varepsilon A^t=A\rho(d)$. Since $\varepsilon^{-1}=\varepsilon$, this
is equivalent to $A^t=\varepsilon A\rho(d)$. Together the two equivalences
give the criterion for the specified $C$ without choosing a section.

This is the matrix calculation in C. P. Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, §2.2, pp. 11–12, (2.2.3)
and (2.2.6)–(2.2.8) in Lemma 2.2.1 and its discussion. The calculation
works in both directions for the abstract group data above. The source is
`mok-1206-0882-v5`, PDF SHA-256
`48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
