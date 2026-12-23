# Differentials of integral root maps

Let `R` be a domain with fraction field `K`, `G` a group scheme over `K` and `N` an integral
model of `G` over `R`. For a homomorphism `u : 𝔾ₐ ⟶ N.group` over `R`, its tangent vector
is `du(ε)`, the image under the Lie map of `u` of the tangent vector `ε` of `𝔾ₐ` (the point
`1 + ε` over the dual numbers). The module compares these tangent vectors over `R`, after
base change to `K`, and over the residue field.

- `kernelBaseChange_targetMap_baseChangeRoot`: the tangent vector of the base change
  `u_K : 𝔾ₐ ⟶ (N.group)_K` is the coefficient change to `K` of the tangent vector of `u`.
  Both sides are computed on the point `1 + ε`, using that base change of points commutes
  with composition (`baseChangePointsEquiv_rootPoint`, `comp_rootPoint`).
- `lieMap_targetMap_gaEpsilon`: the Lie map `N.lieMap : Lie(N) → Lie(G)` sends the tangent
  vector of `u` to the tangent vector of the generic map `N.genericRootHom u : 𝔾ₐ ⟶ G`,
  read in `Lie(G)` through `GenericLie.equiv`. This follows from the previous item and
  `genericRootHom_eq`.
- `gaEpsilon_ne_zero`: over every nontrivial coefficient ring the tangent vector `ε` of
  `𝔾ₐ` is nonzero, since its coordinate is the nonzero dual-number unit `ε`.
- `targetMap_ne_smul_of_mono`: if `R` is local and `u` is a monomorphism, then the tangent
  vector of `u` is not of the form `r • Y` with `r` in the maximal ideal and `Y` in `Lie(N)`.
  Otherwise its image in the Lie kernel of `N.group` with coefficients in the residue field
  `κ` would vanish, since `r` maps to `0` in `κ`. That image is the value of the Lie map of
  `u` on the tangent vector `ε` of `𝔾ₐ` over `κ`, which is nonzero by the previous item. The
  Lie map of a monomorphism is injective on points with coefficients in `κ`
  (`Lie.targetMapLinear_injective`), a contradiction.

The last item is the integral form of the statement that the differential of a root group
parametrization is a primitive vector of the Lie lattice.
