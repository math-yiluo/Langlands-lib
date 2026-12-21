# A reduction of fixed-centre lifting to bounds for orthogonal pairs

`HasUniqueFiniteLift` packages the conclusion of
`KPFixedCentreIrreducibleMeticGlobalLiftStatement` for fixed parameters
and a pair of finite places $a,b$. It requires a genuine discrete
subspace with the prescribed full central character, matching at every
finite place. Every discrete genuine subspace with that central action,
cofinite matching and elliptic components at $a,b$ must equal it.
Ellipticity here requires a lift to an essentially square-integrable
ordinary representation.

`uniqueFiniteLift_of_starBounds` proves this conclusion over a totally
complex number field with the three distinct places of the global
problem. It assumes `KPIrreducibleMeticLocalComponentLiftStatement` and
`HasStarMultiplicityBound` for both $(a,b)$ and $(a,w)$, where $a$ is
the supercuspidal place and $w$ is the third place. These inputs remain
hypotheses. The deduction is internal to the fixed-centre trace comparison.

1. `full_in_expansion_of_starBounds` takes finite character lifts and any
   sector expansion. Choose local target pairs and local models of the
   expansion. With Haar measures on the local covers, the same family
   of orbital product identities supplied by `eventually_orbitalProducts`
   yields `HasListedWeakLifts` using either auxiliary place. Apply
   `HasListedWeakLifts.full` with the two bounds to obtain an index
   matching at all finite places.
2. `uniqueFiniteLift_of_expansion` takes a spanning orthogonal family of
   competitors and extends it to a sector expansion. A fully matching
   member of this expansion belongs to the original family, by the two
   discrete series witnesses. It matches at $a$ and has a nonzero star
   value at $b$. Every member of the original family is elliptic at $a$
   and has a nonzero star value at $b$ by `star_of_elliptic`. Thus the
   first bound identifies all these indices with the fully matching one.
   `IsKPDiscreteFamily.eq_of_single` then gives equality also for any
   competitor outside the chosen family.
3. Local existence, via `IsKPCompatibleCentralCharacter.localTargets`
   and `finiteCharacterLifts_of_irreducibleMetic`, supplies both the
   targets for `exists_nearSpectrum` and the pairs in the first step.
   Applying the second step to this spectrum proves the conclusion.
