# Removing the p-part of a denominator by restriction to the kernel tower

`pDivisibleGroupPrimeLocalReflection` applies the affine-base lemma
`exists_homPToHom0_eq_of_integral_tower` over the given perfect field of
characteristic $p$. The proof uses the torsion **group schemes** at finite
levels, so it also works when those kernels have a connected part.

## Clearing the denominator

Write $i$ for `homToHom0`. By `Tate.exists_positive_integral_multiple`
choose an integer $n>0$ and an actual homomorphism $a:A\to B$ such that
$i(a)=nf$. Write $n=p^e m$ with $e$ the exponent of $p$ in $n$. The
factorization lemmas `Nat.ordProj_dvd` and `Nat.coprime_ordCompl` yield
this equality and $\gcd(m,p)=1$.

Let $T$ denote `pDivisibleGroupFunctor`, let $F$ be the map on rational
Hom groups and write $j$ for `PDivisibleGroup.RationalHom.ofHom`. By
`rationalPDivisibleGroupFunctor_map_homToHom0`, additivity and the
hypothesis on $f$,

$$j(T(a))=F(i(a))=nF(f)=n j(h)=j(nh).$$

Injectivity of $j$ gives $T(a)=p^e(mh)$ as integral tower maps. At level
$e$, multiplication by $p^e$ on the source is zero by
`level_nsmul_id_eq_zero`. Composing it with the level map of $mh$ shows
that $T(a)$ vanishes at level $e$.

## Division and localization

`exists_nsmul_eq_of_pDivisibleGroup_map_app_eq_zero` converts this vanishing
into $a=p^e b$ for an actual $b:A\to B$. Indeed,
`pDivisibleGroupFunctor_map_app_toMul` identifies the level map with
restriction to $A[p^e]$. Composing with the inclusion of $B[p^e]$ and
using `torsionMap_ι` shows that $a$ kills the scheme kernel of $[p^e]_A$.
The nonzero integer $p^e$ defines an isogeny by
`GroupScheme.multiplicationIsogeny`. Thus `IsogenyFactorization.lift`
gives $b$ with $b\circ[p^e]_A=a$, which is the required equality by
`Tate.groupHom_nsmul_id`. This argument includes $e=0$, when the kernel
is trivial and multiplication by $p^0$ is the identity.

Now $p^e i(b)=p^e(mf)$. Since `Hom0 A B` is a rational vector space,
`nsmul_right_injective` cancels $p^e$. The image of $m$ is a unit $v$
in $\mathbb Z_{(p)}$ by `PrimeLocalIntegers.isUnit_natCast`. The witness
is $v^{-1}$ times `homToHomP p b`. Its rationalization is $f$ by
`homPToHom0_smul` and `homPToHom0_homToHomP`.
