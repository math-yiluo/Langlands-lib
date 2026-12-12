# Exactness of finite locally free Cartier duality

`Langlands.GroupScheme.Cartier.finiteCartierDualExactness` proves `FiniteCartierDualExactnessStatement`. Over any affine base $S=\operatorname{Spec}R$, an affine fppf short exact sequence of finite locally free commutative group schemes

$$G\xrightarrow{i} H\xrightarrow{q} J$$

gives an affine fppf short exact sequence

$$J^D\xrightarrow{q^D} H^D\xrightarrow{i^D} G^D.$$

Here the objects and arrows are `schemeDual` and `schemeDualMap`. The source is J. Tate, *p-Divisible Groups* (1967), §§1.2–1.3, printed pp. 159–160. Section 1.2 describes the dual spectrum and its interpretation by characters. The final sentence of §1.3 gives dual exactness for the sequences of equation (1). The [affine comparison](FiniteAffineExactness.md) explains the exactness convention. The proof uses no fixed rank or restriction on $R$.

## Descent of characters

By `quotient_of_affineExact`, $i$ is monic and $q$ is an fppf quotient by its range. The finite map $q$ is quasi-compact. After any test base change $T\to S$, the quotient and quasi-compactness persist and the range becomes the range of $i_T$.

For any commutative target, precomposition with the quotient is injective since its underlying fpqc map is an epimorphism. A homomorphism out of the middle group trivial on the first group kills the entire kernel. Indeed the universal kernel inclusion factors through the first arrow by the equality of ranges. `FpqcHomDescent.hom` and `FpqcHomDescent.fac` now supply a factorization through the quotient. Conversely every such factorization is trivial on the first group since $qi=0$.

Apply this argument over $T$ with target the pullback of $\mathbb G_m$. The isomorphism `schemeDualCharacters` identifies dual points with these relative characters. Its compatibility `schemeDualCharacters_precompose` identifies composition with the actual dual maps with precomposition of characters, and the group isomorphism carries the identity point to the zero character. Thus $q^D$ is monic and its range is exactly the kernel of $i^D$ on every test.

## Lifting along the dual restriction

The finite monomorphism $i$ is a closed immersion. By `AffineHopfMorphism.isClosedImmersion_iff_surjective` its coordinate Hopf map $\varphi:\mathcal O(H)\to\mathcal O(G)$ is surjective. Its transpose `dualBialgHom` is injective because two linear forms agreeing after composition with $\varphi$ agree on every element. Naturality of `Scheme.ΓSpecIso` transfers this injectivity to pullback on global functions along $i^D$.

`schemeDual_finiteLocallyFree` supplies the finiteness, flatness and local finite presentation hypotheses for all three duals. The kernel calculation and injectivity on functions now give the fppf quotient property for $i^D$ by `quotient_of_injective_appTop`. Finally `affineExact_of_quotient` produces the faithfully flat finitely presented algebra extension and lifted point required for each affine test, together with injectivity and the kernel equality.
