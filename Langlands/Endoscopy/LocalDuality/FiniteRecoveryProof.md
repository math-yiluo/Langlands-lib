# Finite recovery and vanishing of continuous cocycles

`Langlands.Endoscopy.LocalDuality.localCocycleComparison` proves
[`LocalCocycleComparisonStatement`](FiniteRecovery.md) by combining
`continuousFiniteRecovery` and `simplyConnectedH1`. Let $K/F$ be any Galois
extension, $G$ an affine group scheme over $F$, and $c$ a left cocycle of
$\Gamma=\operatorname{Gal}(K/F)$ with values in $G(K)$.

## The fibre of the identity

The cocycle law at $(1,1)$ gives $c(1)=c(1)c(1)$, hence $c(1)=1$. Local
constancy therefore makes $c^{-1}(1)$ a neighbourhood of the identity.
Conversely, if this fibre is a neighbourhood, then for $\tau$ sufficiently
close to any fixed $\sigma$ we have $c(\sigma^{-1}\tau)=1$ by continuity of
left translation. Thus
$$
c(\tau)=c(\sigma)\,\sigma\bigl(c(\sigma^{-1}\tau)\bigr)=c(\sigma).
$$
This proves `locallyConstant_iff_unitFiber` for any topological group acting
by automorphisms on a group.

## Two uses of the Krull neighbourhood basis

For the first equivalence, `krullTopology_mem_nhds_one_iff` says the unit fibre
is a neighbourhood exactly when it contains the subgroup fixing some finite
intermediate field. The multiplicative equivalence `baseChangeCoeffEquiv`
preserves and reflects the identity. Applying it to the cocycle law in rational
coordinates and using `baseChangeCoeffEquiv_rationalConjugate` gives the
original cocycle law. These verify both clauses of `IsFiniteGaloisCocycle`
for the values transported by the inverse equivalence.

For the second equivalence,
`InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois` lets us choose the
intermediate field $E$ finite **and Galois** over $F$. The affine structure
morphism makes the total space affine, so the
[coefficient descent construction](../../GroupScheme/GaloisCocycleFiniteRecovery.md)
applies. Triviality on the fixing subgroup gives values in $G(E)$ indexed by
$\operatorname{Gal}(E/F)$. `GaloisCocycleFiniteRecovery.value_mul` supplies the
law required by [`GaloisCocycle.ofValues`](../../GroupScheme/GaloisCocycleConstruction.md)
to construct a scheme cocycle $\xi$ on $\operatorname{Spec}E\to\operatorname{Spec}F$.
By `GaloisCocycle.value_ofValues` and `GaloisCocycleFiniteRecovery.extend_value`,
extending its value at $\sigma|_E$ gives $c(\sigma)$ for every $\sigma$.

Conversely, this equality expresses $c$ as the composite of restriction and
the function sending a finite automorphism to the extended value of $\xi$.
Restriction is continuous by `InfiniteGalois.restrictNormalHom_continuous`,
and the latter function is locally constant because its domain is discrete.

## Extending a trivialization

Suppose $F$ is a nonarchimedean local field and $G$ is simply connected.
Apply the second equivalence to a locally constant $c$. Since $E/F$ is finite
separable, [`localSimplyConnectedCocycleVanishing`](../../GroupScheme/SimplyConnected/LocalCocycleVanishingProof.md)
trivializes $\xi$ in either characteristic. By `GaloisCocycle.isTrivial_iff`
its values are $f\,\tau(f)^{-1}$ for some $f\in G(E)$. Write $a$ for the
extension of $f$ to $K$. Extension is multiplicative and intertwines the
action of $\sigma|_E$ with that of $\sigma$ by
`GaloisPoint.relativeExtend_conjugate`. Pointwise recovery now gives
$c(\sigma)=a\,\sigma(a)^{-1}$. Consequently
$a^{-1}c(\sigma)\sigma(a)=1$, exactly the change of cochain witnessing
class equality with `TwistedConjugacy.neutral` via `Quotient.sound`.
