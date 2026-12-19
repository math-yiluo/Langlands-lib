# Comparison of the first-variable truncated twisted kernel: proof

`Langlands.Endoscopy.Truncation.kernelComparison` proves
[`KernelComparisonStatement`](KernelComparison.md) with no added hypothesis. It combines three
results: `equivariance` proves [`EquivarianceStatement`](Equivariance.md),
`splitCentre` proves [`SplitCentreStatement`](SplitCentre.md) and `kernelFiniteness` proves
[`KernelFinitenessStatement`](KernelFiniteness.md). Every remaining step is a pointwise
identity.

Write $A=G(\mathbb A_F)$, $\Gamma$ for the rational image and $Z$ for the canonical positive split
centre. Write $K_f(x,y)$ for `column f y x`, that is $\sum_{\delta\in\Gamma}f(x^{-1}\delta y)$.

## The automorphism

Fix `Compatible hG hi D hK hρ e σ w` and put $b=$ `adelicPointsIso F e`. The proof uses the
generic cocharacter and these data to obtain two results:

- the first clause of `equivariance` gives `Equivariant hG hi D hK hρ b w`. Its first
  component says that $b^{-1}$ preserves $\Gamma$, so $b$ does as well;
- `splitCentre` gives `CentreAction hG hi D hK hρ b`. Its first component says that $b$
  preserves $Z$, so $b^{-1}$ does as well.

The proof then replaces `adelicPointsIso F e` by a variable $b$ satisfying these properties.

## The central datum

Suppose $\chi$ is trivial on $Z\cap\Gamma$. The structure `RationalPullback.Central.Datum` takes
the following fields:

- `canonicalSubgroup_le_center` for centrality;
- $\theta=b^{-1}$ together with the two preservation properties above;
- the characters $\omega$ and $\chi$, with triviality of $\omega$ on $\Gamma$ and the assumed
  triviality of $\chi$ on $Z\cap\Gamma$.

Its compatibility condition is $\chi(\theta z)=\chi(z)\,\omega(z)$ for $z\in Z$. This is
`CarriesCharacter b ω χ χ` applied to the pair $(\theta z, z)$, since $b(\theta z)=z$. That gives
$\chi(\theta z)=\omega(z)\chi(z)$, and the circle group is commutative.

## Finiteness and the twisted column

Let $f$ satisfy `KernelTest χ f`. The first conclusion of `kernelFiniteness` is
`FiniteKernel (ContinuousMulEquiv.refl _) f`. Its last conclusion, applied to $b$, gives
`FiniteKernel b.symm (f ∘ b)` together with the reindexing
$$
\sum_{\delta\in\Gamma}(f\circ b)\bigl(x^{-1}\delta\,b^{-1}(y)\bigr)=K_f(b(x),y).
$$
Evaluated at $xa$, this identifies the twisted column with the weighted pullback of the ordinary
column:
$$
L_y(x)=\omega(b(xa))\,K_f(b(xa),y)=(U K_f(\cdot,y))(x),
\qquad U\varphi(x)=\omega(b(xa))\,\varphi(b(xa)).
$$
Here $U$ is `weighted b.toMulEquiv ω a`.

## The pointwise comparison

By `kernelFiniteness`, each column $K_f(\cdot,y)$ is locally bounded and $\Gamma$-invariant, and
it is a section with character $\chi$.

The section property follows from `CentreAction`. Its last clause says: if
`CarriesCharacter b ω χ χ'` holds and $\varphi$ is a section with character $\chi$, then
$\Lambda^p U\varphi$ is a section with character $\chi'$. The hypothesis
`CarriesCharacter b ω χ χ` is the case $\chi'=\chi$; apply it to $\varphi=K_f(\cdot,y)$.

For the comparison, regard the column as an element $\varphi$ of `RationalPullback.Functions Γ`.
By `RationalPullback.action_apply` with automorphism $b^{-1}$ and rational lift $d=1$, the
function `action Γ b.toMulEquiv.symm _ ω _ 1 a φ` is $x\mapsto\omega(b(xa))\varphi(b(xa))$,
which is $L_y$.
`Equivariant` at $(\omega,1,a,\varphi,p,x)$ then yields the following, where the function there
called $\psi$ is $t\mapsto K_f(t\,b(a),y)$:

- `ConvergesAt` for $L_y$ at $x$ and for $\psi$ at $b(x)$;
- the identity $(\Lambda^pL_y)(x)=\omega(b(xa))\,(\Lambda^{wp}\psi)(b(x))$;
- for $a\in K$, `ConvergesAt` for the column at $b(xa)$ and
  $(\Lambda^pL_y)(x)=U(\Lambda^{wp}K_f(\cdot,y))(x)$.

The clause of `Equivariant` for a fixed parameter $wp=p$ is not used.

## Descent of the diagonal

Let $k_0(x)=(\Lambda^pL_x)(x)$, which is `truncatedDiagonal`. Taking $y=x$ in the comparison gives
$$
k_0(x)=\omega(b(xa))\,\Lambda^{wp}[t\mapsto K_f(t\,b(a),x)](b(x)).
$$
The proof shows that $k_0$ is a section with trivial character, through `isSection_iff`.

By `kernelFiniteness`, each row $y\mapsto K_f(t,y)$ is a section with character $\chi^{-1}$.

- **Rational invariance.** For $r\in\Gamma$, $K_f(t,rx)=K_f(t,x)$, so $L_{rx}=L_x$. The
  truncation $\Lambda^pL_x$ is $\Gamma$-invariant, so $k_0(rx)=k_0(x)$.
- **Central invariance.** For $z\in Z$, $K_f(t,zx)=\chi(z)^{-1}K_f(t,x)$, so
  $L_{zx}=\chi(z)^{-1}L_x$. `ArthurTruncation.truncation_const_mul` moves the constant out of
  the truncation. The section property of $\Lambda^pL_x$ then gives
  $$
  k_0(zx)=\chi(z)^{-1}(\Lambda^pL_x)(zx)=\chi(z)^{-1}\chi(z)\,k_0(x)=k_0(x).
  $$

The second component of `CentreAction` says that a section with trivial character descends. So
there is a unique $k:Q\to\mathbb C$ with $k([x])=k_0(x)$, where $Q$ is the canonical quotient.
By the displayed identity, $k$ also satisfies the second required equation. Every function
satisfying both equations satisfies the first, so uniqueness follows.
