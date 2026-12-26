# Periodic representatives from a toral Frobenius product

This file states the step of
[`DiagramWeylPeriodicStatement`](DiagramWeylPeriodic.md) that uses Lang's
theorem over the completed maximal unramified extension. It applies once some
Frobenius product of the normalizing element lies in the torus. Finiteness of
the Weyl group ([`GeometricWeylTorsionStatement`](GeometricWeylTorsion.md))
supplies such a product.

## Setting

The setting is that of `DiagramWeylLangStatement` and
`DiagramWeylPeriodicStatement`. $F$ is a nonarchimedean local field of
characteristic zero and $\sigma$ is `diagramFrobenius F`, a lift of arithmetic
Frobenius to $F^{\mathrm{sep}}$. $H$ is connected reductive over $F$ with a
reductive integral model $M$. $t\colon T\to H$ is a maximal $F$-torus with an
integral model $Q$ satisfying `IsIntersectedModel t Q M`. $U\subseteq
H(F^{\mathrm{sep}})$ is the image of $T(F^{\mathrm{sep}})$ under $t$, and $K$
is `unramifiedUnit M`, the integral points of $M$ over the ring of integers of
the maximal unramified extension $F^{\mathrm{ur}}$, viewed in
$H(F^{\mathrm{sep}})$.

## Statement

`DiagramWeylCompletedStatement` asserts the following. Let $n\in K$ satisfy
$nUn^{-1}=U$, and let $d>0$ be such that the iterate
`(fun x => (σ • x) * n⁻¹)^[d] 1` lies in $U$. This iterate is
\[
  \sigma^{d-1}(n^{-1})\cdots\sigma(n^{-1})\,n^{-1}
  =\bigl(n\,\sigma(n)\cdots\sigma^{d-1}(n)\bigr)^{-1},
\]
so the condition says that $P=n\,\sigma(n)\cdots\sigma^{d-1}(n)$ lies in $U$.
Then there is $c\in K$ such that $c^{-1}$ has a periodic Frobenius defect
(`PeriodicDefect σ c⁻¹`) and
\[
  c\,a\,c^{-1}=n\,a\,n^{-1}\qquad(a\in U).
\]

## Mathematical content

Write $L$ for the completion of $F^{\mathrm{ur}}$ and $\mathcal O_L$ for its
ring of integers. The Frobenius $\sigma$ acts on $F^{\mathrm{ur}}$ and extends
continuously to $L$.

1. **The product is an integral torus point.** $K$ is stable under $\sigma$,
   so $P\in K\cap U$. By the last clause of `IsIntersectedModel t Q M`,
   $P=t(p)$ for an integral point $p$ of $Q$ over the integers of
   $F^{\mathrm{ur}}$.
2. **Lang's theorem for the torus model.** $Q$ is a smooth model of $T$ with
   connected special fibre. Lang's theorem over $\mathcal O_L$ (Greenberg's
   theorem, as in `CompletedLangStatement` of `Langlands.Ngo.Counting`) applied
   to the $d$-th power of Frobenius gives $v\in Q(\mathcal O_L)$ with
   $v^{-1}\sigma^d(v)=p^{-1}$.
3. **A periodic integral point over $L$.** Put
   $m=v^{-1}\,n\,\sigma(v)\in M(\mathcal O_L)$, where $v$ is viewed in
   $H(L)$ through $t$. Since $T(L)$ is commutative,
   \[
     m\,\sigma(m)\cdots\sigma^{d-1}(m)=v^{-1}P\,\sigma^d(v)
     =v^{-1}P\,v\,P^{-1}=1 .
   \]
   Applying $\sigma$ and comparing gives $\sigma^d(m)=m$.
4. **Descent of the periodic point.** Over $L$, the Frobenius-periodic points
   of an affine group of finite type are the images of the points over
   $F^{\mathrm{ur}}$ (`CompletedPointsStatement` of `Langlands.Ngo.Counting`),
   and integrality is detected over $L$. So $m$ is the image of some $c\in K$,
   and $c\,\sigma(c)\cdots\sigma^{d-1}(c)=1$. Equivalently
   $\sigma^{d-1}(c^{-1})\cdots\sigma(c^{-1})\,c^{-1}=1$, which is
   `PeriodicDefect σ c⁻¹` with period $d$.
5. **Same conjugation on $U$.** Choose a field $\Omega$ containing $L$ and
   $F^{\mathrm{sep}}$ compatibly over $F^{\mathrm{ur}}$, for instance an
   algebraic closure of $L$. In $H(\Omega)$, for $a\in U$,
   \[
     c\,a\,c^{-1}=v^{-1}n\,\sigma(v)\,a\,\sigma(v)^{-1}n^{-1}v
     =v^{-1}(n\,a\,n^{-1})\,v=n\,a\,n^{-1},
   \]
   because $\sigma(v)$, $v$, $a$ and $nan^{-1}$ all lie in the commutative
   group $T(\Omega)$. Since $H(F^{\mathrm{sep}})\to H(\Omega)$ is injective, the
   identity holds in $H(F^{\mathrm{sep}})$.

## Origin

The argument follows the proof of §5.9(ii) of Waldspurger's
*L’endoscopie tordue n’est pas si tordue* (manuscript dated 15 May 2006,
pp. 69–70). There the Frobenius action on a reference torus is corrected by a
Weyl element. Here the correction is carried out by Lang's theorem for the
integral torus model over the completed maximal unramified extension, followed
by descent of a periodic point. This file states the theorem and does not
prove it.
