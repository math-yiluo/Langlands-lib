# Proof of the descent of fixed hyperspecial cosets

The module proves `integralFixedCosetDescent : IntegralFixedCosetDescentStatement`
(namespace `Langlands.Endoscopy.Weighted`): the fixed-coset assertion over the
completion $L$ of the maximal unramified extension of $F$
(`IntegralFixedCosetCompletedStatement`) implies the fixed-coset assertion over
$F$ (`IntegralFixedCosetStatement`). This is the descent at the end of
Waldspurger's proof of Lemma 5.7(i) (*L’endoscopie tordue n’est pas si tordue,
intégrales orbitales*, manuscript dated 15 May 2006, p. 66), carried out with
Lang's theorem over $\mathcal O_L$ in place of the manuscript's Lemma 4.2(i).

## Proof

Fix the data of `IntegralFixedCosetStatement` and $x \in G(F)$ with
$x^{-1}\alpha(x) \in K = M(\mathcal O_F)$.

1. **Frobenius.** `Ngo.Counting.completedPoints` provides a lift `Fr` of
   geometric Frobenius; let $\tau$ be the automorphism `completedFieldAut` of
   $L$ it induces. `Ngo.Counting.completedFixed` shows that the elements of
   $L$ fixed by $\tau$ are those of $F$, and `completedFieldAut_integer` that
   $\tau$ preserves $\mathcal O_L$. Write $\rho_G$, $\rho_D$ for the
   conjugation actions of $\tau$ on $G(L)$ and $D(L)$ (`rationalConjugate`);
   by `mem_baseChange_integralPoints_rationalConjugate_iff`, $\rho_G$
   preserves $M(\mathcal O_L)$.
2. **Integral points over $\mathcal O_L$.** By
   `mem_integralPoints_rationalExtend_iff_valued`, a point of $G(F)$ is in $K$
   exactly when its image in $G(L)$ is in $M(\mathcal O_L)$. The closed
   embedding `e` stays a closed embedding after base change to
   $\mathcal O_L$ (`IsClosedSubgroup.baseChange`), so by
   `Hom.integralPoints_eq_comap` the integral points of `N.baseChangeValued L`
   are the preimage under $j_L$ of $M(\mathcal O_L)$. The private lemmas
   `homBaseChangeValued` and `baseChangeValued_integralPoints_eq_comap`
   construct the base-changed model homomorphism and record this preimage
   property.
3. **The step over $L$.** The image $x_L$ of $x$ in $G(L)$ satisfies
   $x_L^{-1}\alpha_L(x_L) \in M(\mathcal O_L)$ (naturality
   `rationalExtend_map`), so the hypothesis gives
   $x_L = j_L(d)\,k$ with $d \in D(L)$ and $k \in M(\mathcal O_L)$.
4. **The cocycle.** Since $x_L$ is fixed by $\rho_G$
   (`GaloisPoint.conjugate_extend`) and $j_L$ commutes with the actions
   (`affinePointsTarget_naturality`), the element $a = d^{-1}\rho_D(d)$
   satisfies $j_L(a) = k\,\rho_G(k)^{-1} \in M(\mathcal O_L)$, so $a$ is an
   integral point of `N.baseChangeValued L`.
5. **Lang's theorem.** $N$ is smooth (`hN.smooth`) and its special fibre is
   connected (`hasConnectedSpecialFibre_of_hasConnectedFibres` with
   `isConnectedReductive_residueFiber`). `Ngo.Counting.completedLang` with
   $n = 1$ gives an integral point $b$ of `N.baseChangeValued L` with
   $a\,\rho_D(b) = b$, so $d b$ is fixed by $\rho_D$.
6. **Descent.** $D$ is affine, being isomorphic to the generic fibre of the
   affine model $N$. By `Ngo.Counting.exists_rationalExtend_of_fixedAut`, the
   fixed point $d b$ is the image of some $d_0 \in D(F)$. Put
   $k_0 = j(d_0)^{-1} x$. Then $x = j(d_0)\,k_0$, and the image of $k_0$ in
   $G(L)$ is $j_L(db)^{-1} j_L(d)\,k = j_L(b)^{-1} k$, which lies in
   $M(\mathcal O_L)$; by step 2, $k_0 \in K$.

The group-theoretic identities of steps 4–6 are proved for abstract groups in
the private lemmas `cocycle_of_fixed`, `fixed_of_lang` and `coset_cancel`.
