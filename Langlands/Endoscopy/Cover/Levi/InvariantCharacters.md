# The abelian quotient and invariant characters

This is the lattice identification used in T. Kaletha, *On L-embeddings
and double covers of tori over local fields*, Amer. J. Math. **148**
(2026), §2 p. 1235, §6.1 opening and proof of Lemma 6.1.1(2)
pp. 1277–1278, proof of Lemma 6.1.6(2) p. 1279 and Fact 6.1.7(1)
p. 1280 (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

`IsLeviAbelianization q` for $q:M\to A$ says that $A$ is a torus and
$q$ is an fppf quotient with kernel the subgroup functor `derivedSubgroup M`.
This uses the scheme-theoretic derived group. At a maximal torus $j:S\to M$,
`leviTorusMap j q` is the composite $f:S\to A$ as a morphism of commutative
group schemes. For a field $K$ splitting $S$, `leviWeylGroup K hj` is the
image of the actual normalizer on $X^*(S_K)$, using inverse precomposition
for the left action. The split maximal torus comparison `GroupScheme.weylGroup`
identifies this image with the Weyl action of the root datum.

`LeviInvariantCharactersStatement` asserts existence of the quotient for
every connected reductive $M/F$. For **every** such quotient and every
maximal torus as above, $A_K$ is split, $X_*(f_K)$ is surjective and
pullback identifies

$$X^*(A_K)\ \simeq\ X^*(S_K)^{\Omega(S,M)}.$$

The image equality and injectivity are integral. The pullback is
`characterLattice.baseChangePullback F K f`, so its equivariance for the
two ordinary Galois actions is `characterLattice.baseChangePullback_galois`.
This formulation allows $K=F_s$ or any splitting extension. It uses no
topology or ambient group.

The extra cocharacter assertion is the one in
`GroupScheme.CocenterQuotientExistenceStatement`, transported by uniqueness
of the quotient. It distinguishes a saturated sublattice from one of
finite index in it. The kernel on cocharacters comes from the maximal
torus of the derived group, whose coroots span that lattice rationally.
Thus annihilating the kernel is equivalent to annihilating the coroots,
which is precisely invariance under all reflections. This explains the
integral formulation of the identity used for Weyl orbit sums.
