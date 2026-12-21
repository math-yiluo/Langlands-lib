# Orbital domains from Levi induction

Arthur, *A stable trace formula I*, §2, pp. 30–32 and §7, pp. 93–95,
defines the domains by taking constituents of induced classes. For the
full group the induction is the identity. The finite family `OrbitalLevis`
indexes the other terms. In applications this family must enumerate the
proper Levis relative to the chosen minimal Levi, with the conventions of
§10, p. 130. Finiteness of the index type alone gives no completeness
claim about this enumeration.

Each `LeviInduction` has an embedding of global K-groups, an identification
of the central tori respecting their characters, and the same place set
on both sides. The proper group has strictly smaller derived dimension.
The inputs specify induction of each ordinary basis vector as a finite
family of distributions over the target semisimple parts. They include
representatives of the constant term and (1.7) on these tests. The
constant term is given by a relation since its invariant image suffices.

`indΔ` applies this induction to the finite expansion (5.3).
`resΓ` and `resΔ` are matrix entries of the two transposes as in (1.9)
and §5, pp. 75–76, 78. `RestrictionLaws` records the external finiteness
and stable subspace properties in coordinates. In a nonzero entry, a
stable source forces a stable target by induction, while a stable target
forces a stable source by adjoint restriction.

* `Γ` uses the ordinary elliptic sets in the inducing groups.
* `ΓE` uses their extended ordinary elliptic sets.
* `ΔE` uses the extended endoscopic elliptic sets.
* `Δ` uses the stable elliptic sets.

These sets concern occurrence of a nonzero coordinate, regardless of
its multiplicity. `OrbitalComparison` is Global Theorem 1′ on these
domains, including vanishing on the difference of the last two sets
for a quasi-split ambient group. It is a proposition about the specified
families. The hypotheses on places for the implication from Global
Theorem 1 belong to the reduction.
