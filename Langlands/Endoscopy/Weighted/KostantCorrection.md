# Weyl transition for normalized Kostant lifts

Let $H$ be the vector of a [regular Cartan point](KostantBigCell.md)
$z$ and $Y$ a Kostant value with the same characteristic. Work in a
split group over $k$ under `Ngo.GoodCharacteristic`, with the
[aligned root maps](KostantPinning.md) $r$ for the simple coroot
expansion of $2\rho^\vee$.

`simpleWord` multiplies simple reflections from left to right.
`IsReducedSimpleWord p w L` requires the list $L=(a_1,\ldots,a_m)$
to have minimal length among all such expressions for $w$.
`simpleRootPoint` evaluates an additive group map on a scalar.
For the maps $x_{\pm a}$ of $r$, `KostantRootMaps.simpleLift` is
$$
 n_a=x_a(1)x_{-a}(-1)x_a(1).
$$
`correctionRoots` selects the positive roots $\beta$ that are images
under $w$ of negative roots. Using the actual cocharacter evaluation
`cartanCoroot`, `cartanCorrection` forms the product in the torus and
then includes it in the group. `KostantRootMaps.correction` is
$$
 m_z(w,L)=
 \left(\prod_{\beta>0,\ w^{-1}\beta<0}
       \beta^\vee(\beta(H))\right)n_{a_1}\cdots n_{a_m}.
$$
This is $a_Z n_Z$ in the order of Waldspurger E §6.5, with the
representatives of §1.5. `IsCartanTranslate z w H'` uses precomposition
by `Ngo.toralAction` on functions. On a character $\lambda$ this gives
$(w\lambda)(H)$, so $H'=w^{-1}H$.

`KostantCorrectionStatement` asserts existence of a normalized lift
$C$ taking $H$ to $Y$ and existence of reduced expressions for each
$w$. For every such expression and every normalized lift $C'$ from
$w^{-1}H$ to $Y$ it asserts
$$
 C^{-1}C'=m_z(w,L).
$$
It also gives the specialization $C^{-1}\sigma(C)=m_z(w,L)$ for an
element $\sigma$ of any group acting by group automorphisms on the
group points and acting on the Lie algebra as a set. The element must
respect the adjoint action, send each of $U^+(k),U^-(k)$ into itself,
fix $Y$, and satisfy $\sigma(H)=w^{-1}H$ in the stated coordinates.
Indeed $\sigma(C)$ is then a normalized lift from $\sigma(H)$ to $Y$.
The same $C$ works for all $\sigma$. In a Galois application the
descent action and the Weyl relation on the Cartan point must be
supplied. With these data the correction has the coboundary form
needed for the trivial base class of E §6.5.

The formula is motivated by Kottwitz Lemma 4.3 in characteristic zero.
For a simple crossing set $t=a(H)$. The rank-one identity
$$
 x_{-a}(t^{-1})\,a^\vee(t)n_a=x_a(t)x_{-a}(-t^{-1})
$$
explains both the sign and the order. In the step from $H$ to
$H+\operatorname{principalMinus}(p)$ the $-a$ coordinate is $t^{-1}$.
All other negative roots remain negative under this reflection.
Along a reduced word the successive roots transported by the prefixes
are precisely the roots in the product. The field formulation with
the principal grading bound, including positive characteristic, and the
action formulation are derived extensions.

## Sources

* Kottwitz, `kottwitz-transfer-lie-1999-pdf`, Lemmas 3.2 and 4.1–4.3 pp. 133–135, SHA-256 `061b0afa0463613f86b5320cf657f635c466126df2c2d88daa15408f16f862f7`.
* Waldspurger E, `waldspurger-endoscopie-changement-caracteristique-preprint`, §1.5 pp. 8–9 and §6.5 p. 57, SHA-256 `17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`.
* Ngô, `ngo-2010-fundamental-lemma-published`, §§1.1–1.2 pp. 8–9, SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
