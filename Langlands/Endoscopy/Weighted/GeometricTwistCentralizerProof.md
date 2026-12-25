# Proof of the geometric centralizers of the descent pairs

`Langlands.Endoscopy.Weighted.geometricTwistCentralizerStatement_holds`
proves
[`GeometricTwistCentralizerStatement`](GeometricTwistCentralizer.md) at all
four universe levels. This is the group argument for the connected
centralizer in the denominator of the fibre count in Waldspurger, *A propos
du lemme fondamental pondéré tordu*, §5.4, pp. 152–153. The proof is pure
group theory and uses only the hypotheses of the statement. The hypothesis
$N\le I$ and the $\Gamma$-fixedness of $Z$ are not used.

Conjugation in the twisted space is right conjugation,
$p^g=g^{-1}pg$, written `B.conj g p`. For a subgroup $H$, the subgroup
`H.map (MulAut.conj g).toMonoidHom` is $gHg^{-1}$.

## Auxiliary lemmas

- `geometricTwist_mem_map_conj_iff`: $x\in yHy^{-1}$ if and only if
  $y^{-1}xy\in H$.
- `HasAllRoots.map`: the image of a divisible subgroup under a group
  homomorphism is divisible.
- `HasAllRoots.le_of_relIndex_ne_zero`: if $A\le H$ is divisible and $K$
  has finite index $k$ in $H$ (that is, $K\cap H$ has index $k$ in $H$), then
  $A\le K$. For $a\in A$ choose $b\in A$ with $b^{k!}=a$. Mathlib's
  `Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd` gives $b^{k!}\in K$, since
  every $d$ with $0<d\le k$ divides $k!$. That Mathlib lemma is the
  pigeonhole principle: two of the $k+1$ elements $b^0,\dots,b^k$ of $H$ lie
  in the same left coset of $K\cap H$, so $b^d\in K$ for some
  $0<d\le k$. No normality is needed.
- `geometricTwist_centralizer_conj`: $Z(p^g)=g^{-1}Z(p)g$. Indeed
  $x$ centralizes $p^g$ if and only if $gxg^{-1}$ centralizes $p$, by
  `TwistedSpace.conj_mul` and the inverse relations `descent_conj_inv_conj`
  and `descent_conj_conj_inv` of `DescentParametrizationProof`.
- `IsGeometricTorusPart.conj`: if $C$ is a torus part at $\delta$, then
  $g^{-1}Cg$ is a torus part at $\delta^g$. Containment is transported by
  the previous lemma. The index is preserved by Mathlib's
  `Subgroup.relIndex_map_map_of_injective`, and divisibility by
  `HasAllRoots.map`.
- `IsGeometricTorusPart.unique`: two torus parts $C,C'$ at the same point
  are equal. Each is divisible and lies in $Z(\delta)$, and the other has
  finite index in $Z(\delta)$, so `HasAllRoots.le_of_relIndex_ne_zero` gives
  $C\le C'$ and $C'\le C$.
- `geometricTwist_centralizer_inf_eq`: let $D\le Z(p)$ and $Z\in V$. Then
  $Z(\exp(Z)p)\cap D=\operatorname{Stab}(Z)\cap D$. For $x\in D$,
  `descent_conj_exp` gives $(\exp(Z)p)^x=\exp(x^{-1}\cdot Z)\,p$. Injectivity
  of $u\mapsto up$ and of $\exp$ on the $G$-stable set $V$ shows that $x$
  centralizes $\exp(Z)p$ if and only if $x^{-1}\cdot Z=Z$.

## The main proof

The lemma `geometricTwistCentralizer_pair` states the conclusions for one
pair $(y,Z)$ with the local definitions unfolded. The theorem applies it
after introducing the data.

Let $Z\in$ `transportedClass Γ (lieOrbit N Z₀) y`. Then
$y^{-1}\cdot Z=n\cdot Z_0$ for some $n\in N$. Put $w=yn$,
$\delta_0=\exp(Z_0)\eta$, $\delta=\exp(Z)\,y\eta y^{-1}$ and
$D=yNy^{-1}$. The proof establishes the following facts.

1. $Z=w\cdot Z_0$ and $D=wNw^{-1}$; the second holds because $n\in N$.
2. $\delta=\delta_0^{w^{-1}}$. By `descent_conj_exp`,
   $\delta_0^{w^{-1}}=\exp(w\cdot Z_0)\,(\eta^{n^{-1}})^{y^{-1}}$, and
   $n^{-1}$ fixes $\eta$ because $N\le Z(\eta)$.
3. $Z(\delta)=wZ(\delta_0)w^{-1}$, by `geometricTwist_centralizer_conj`.
   Also $\operatorname{Stab}(Z)=w\operatorname{Stab}(Z_0)w^{-1}$, by
   Mathlib's `MulAction.stabilizer_smul_eq_stabilizer_map_conj`.
4. At the base point, `geometricTwist_centralizer_inf_eq` with $p=\eta$
   and $D=N$ gives
   $Z(\delta_0)\cap N=\operatorname{Stab}(Z_0)\cap N$.
5. The index of $Z(\delta_0)\cap N$ in $Z(\delta_0)$ is the index of
   $N\cap Z(\delta_0)$ in $Z(\delta_0)$, by Mathlib's
   `Subgroup.inf_relIndex_left`. It is finite because
   $Z(\delta_0)\le I$ and $N$ has finite index in $I$, by Mathlib's
   `Subgroup.relIndex_eq_zero_of_le_right`.
6. Conjugation by $w$ is injective, so it commutes with intersections
   (Mathlib's `Subgroup.map_inf_eq`). Hence
   $Z(\delta)\cap D=w\,(Z(\delta_0)\cap N)\,w^{-1}$.

By 6 and 3, $Z(\delta)\cap D$ has the same index in $Z(\delta)$ as
$Z(\delta_0)\cap N$ has in $Z(\delta_0)$, which is finite by 5. By 6 and 4,
$Z(\delta)\cap D$ is the conjugate of the divisible group
$\operatorname{Stab}(Z_0)\cap N$, so it is divisible. Thus
$Z(\delta)\cap D$ is a torus part at $\delta$, which is the first
conclusion. By 6, 4 and 3,
$$
 Z(\delta)\cap D=w\,(\operatorname{Stab}(Z_0)\cap N)\,w^{-1}
 =\operatorname{Stab}(Z)\cap D,
$$
which is the second conclusion. For the third, let $\delta'^g=\delta$ and
let $C$ be a torus part at $\delta'$. By `IsGeometricTorusPart.conj`,
$g^{-1}Cg$ is a torus part at $\delta$. By `IsGeometricTorusPart.unique`
it equals $Z(\delta)\cap D$.

## Relation to the source

Waldspurger's §5.4 uses the connected centralizer of a strongly regular
twisted element, a torus. The statement page explains how the definitions
`HasAllRoots` and `IsGeometricTorusPart` record its geometric points: they
are divisible and have finite index in the full centralizer. The proof above
derives the description at $\exp(Z)\,y\eta y^{-1}$ from the base point
$\exp(Z_0)\eta$ by conjugation with $yn$, as the
[statement page](GeometricTwistCentralizer.md) indicates. Uniqueness
replaces connectedness: a divisible subgroup lies in every subgroup of
finite index of a group containing it.
