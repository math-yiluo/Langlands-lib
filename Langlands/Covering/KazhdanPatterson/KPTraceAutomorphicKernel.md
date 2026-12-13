# Scalar powers modulo the automorphic subgroup

The central character relation of Flicker and Kazhdan, *Metaplectic
correspondence* (1986), §6, pp. 60–61, motivates prescribing a character on
the product of the coefficient group and the ideles. The result here checks
that these values respect all the relations coming from the automorphic
subgroup. It is derived from the description of `kpSplitCentreLift` and
`adelicCoefficientScalarPower_rational`.

## Central elements of the automorphic subgroup

Use the number field cover $E$ in the `WeilHilbertSymbol` convention with
Steinberg defects given by the inverse place symbols. Write $L$ for the
adelic scalar power map, $d$ for the embedding of positive real units as
ideles and $\sigma$ for a splitting over the rational points. The subgroup
`WeilHilbertSymbol.automorphicCentre` is the preimage of
`kpAutomorphicSubgroup` under the inclusion of the center of $E$.

Every $d(t)$ has an $n$-th root among positive real ideles. The self-pairing
is a homomorphism with values in $\mu_n$, so it vanishes on this subgroup.
Thus $L(d(t))$ equals the ordinary $n$-th power of any element over the scalar
$d(t)I_r$. These elements $L(d(t))$ form a subgroup and exhaust the generators
of the lifted split center. They are central, so each automorphic element is
a product $L(d(t))\sigma(\gamma)$. If this is central, $\sigma(\gamma)$ is
central too. Injectivity of the splitting follows by projection to the
rational embedding. Hence $\gamma$ lies in the center of the rational general
linear group and is a scalar. Conversely $L$ carries both positive and
principal ideles to `automorphicCentre`, using `adelicScalarPower_principal`
for the latter.

## The character constraint

Assume positive rank, Hausdorff topological group structures on the local
covers, open lifted levels almost everywhere and local homeomorphism
projections. Let $\omega$ be a continuous complex character of the ideles
trivial on principal and positive real ideles and all inserted local $n$-th
roots of unity. Let $\varepsilon$ be any complex character of $\mu_n(K)$.
Write $j(\xi,x)=i(\xi)L(x)$ with $i$ the coefficient inclusion.
`adelicCoefficientScalarPower_automorphic` proves

$$ j^{-1}(\mathrm{automorphicCentre}) \subseteq
   \ker((\xi,x)\mapsto\varepsilon(\xi)\omega(x)). $$

Indeed, for $j(\xi,x)=L(d(t))\sigma(aI_r)$, divide the pair by $(1,d(t))$.
The resulting pair maps to the split rational scalar. The rational kernel
calculation gives value one there, and the removed pair also has value one.
This verifies the algebraic relation needed for descent. Continuity of a
character on the image and extension to the full center are separate issues.
