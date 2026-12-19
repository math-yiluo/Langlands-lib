# Proof that Levi elements meeting the twisted unit coset do so in the Levi

`Langlands.Endoscopy.Weighted.leviUnitClassStatement_holds` proves
`Langlands.Endoscopy.Weighted.LeviUnitClassStatement` of the module
`Langlands.Endoscopy.Weighted.LeviUnitClasses`, assertion (1) of W4 §5.4,
p. 153 (J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009)). The proof follows the source's argument: write the
conjugating element by the Iwasawa decomposition, move the conjugate of
$\delta_0$ into $\tilde M$ by the Levi part, and use good position to put
its coordinate in $K\cap M$. It is written for the right conjugation
$g\cdot x=g^{-1}xg$ of `TwistedSpace.conj`, with
`TwistedSpace.conj_mul` giving $(xy)\cdot p=y\cdot(x\cdot p)$. The proof
uses only the axiom `propext`.

## Auxiliary lemmas

In the namespace `Langlands.Endoscopy.Weighted.LeviUnitClassesProof`:

- `conj_left_eq`: if $\dot\delta x=h\dot\delta$, then
  $x^{-1}(a\dot\delta)x=(x^{-1}ah)\dot\delta$. This uses the axioms
  `mul_left` and `commute` of the twisted space.
- `conj_mem`: if $\dot\delta H\subseteq H\dot\delta$, then $H\dot\delta$ is
  stable under conjugation by elements of $H$: for $x,a\in H$ choose
  $h\in H$ with $\dot\delta x=h\dot\delta$ and apply `conj_left_eq`, which
  gives $x^{-1}ah\in H$.

## The proof

Let $g$ satisfy $g^{-1}\delta g\in\tilde K$; by hypothesis
$g^{-1}\delta_0 g\in\tilde K$. Write $g^{-1}=kum$ with $k\in K$, $u\in U$,
$m\in M$ by the Iwasawa hypothesis, so $g=m^{-1}u^{-1}k^{-1}$.

1. By `conj_mem` for $M$, the element $\delta'=m\delta_0m^{-1}$ (the
   conjugate of $\delta_0$ by $m^{-1}$) lies in $\tilde M$; write
   $\delta'=m'\dot\delta$ with $m'\in M$.
2. Conjugating $g^{-1}\delta_0g$ by $k$ gives $(gk)^{-1}\delta_0(gk)$ with
   $gk=m^{-1}u^{-1}$, that is $u\delta'u^{-1}$. It lies in $\tilde K$ by
   `conj_mem` for $K$.
3. Since $\dot\delta U\subseteq U\dot\delta$, choose $u_2\in U$ with
   $\dot\delta u^{-1}=u_2\dot\delta$; then `conj_left_eq` gives
   $u\delta'u^{-1}=(um'u_2)\dot\delta$. As $x\mapsto x\dot\delta$ is
   injective (`left_bijective`), $um'u_2=k_3$ for some $k_3\in K$.
4. Now $um'u_2=(u\cdot m'u_2m'^{-1})\,m'$, and $u\cdot m'u_2m'^{-1}\in U$
   because $M$ normalizes $U$. The good position hypothesis gives
   $m'\in K$.

Hence $m\delta_0m^{-1}=m'\dot\delta\in(K\cap M)\dot\delta=\tilde K_M$, and
the required element of $M$ is $m^{-1}$.
