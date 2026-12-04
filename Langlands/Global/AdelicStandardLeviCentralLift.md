# Central points in the split centre of a standard Levi subgroup

Module `Langlands.Global.AdelicStandardLeviCentralLift`, namespaces
`Langlands.Global.StandardParabolicFamily` and `Langlands.Global.ArthurTruncation`.

## Purpose

Let `Q = M_Q U_Q` be a standard parabolic subgroup of a connected reductive group `G` over a
number field. The split centre `A_G` of `G(𝔸)` (`RestrictionSplitCentre.canonicalSubgroup F G`)
is contained in the split centre `A_Q` of `M_Q(𝔸)`, and the modulus character `δ_Q` is trivial
on it. In the factorization of Lapid's integral `I_Q` through the Levi integral (Lapid, *On
Arthur's asymptotic inner product formula of truncated Eisenstein series*, 2011, §7, p.324)
this is the reason why the exponent `Λ = x + x̄' − 2ρ_Q` and the exponent `x + x̄'` agree on
`𝔞_G`. The module proves the statement in the form "every `z ∈ A_G` is the image of some
`a ∈ A_Q` with `a^{ρ_Q} = 1`", and records that the integrand of `I_Q` is left invariant under
`U_Q(𝔸)`.

## For a standard parabolic family

* `StandardParabolicFamily.isSplitComponent_topSplitComponent`: the split component of the top
  parabolic subgroup of a standard parabolic family, composed with the isomorphism of its Levi
  subgroup onto `G`, is a split component of `G`.
* `StandardParabolicFamily.exists_canonical_lift_of_central`: for an index `J` and `z ∈ A_G`
  there is `a` in the split centre of `M_J(𝔸)` with image `z` in `G(𝔸)` and `a^{ρ_J} = 1`.
  Proof: `z` is a positive point of the split component of the top parabolic subgroup
  (`RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup`); it lifts to the positive split
  component of `P_J` (`splitLift`, `map_splitLift`); on the lift the half modulus of `P_J` is
  the half modulus of the top parabolic subgroup
  (`standardNestedHalfModulusCompatibility`), which is trivial because that subgroup is
  isomorphic to the connected reductive group `G`
  (`Lie.connectedReductiveAdjointDeterminant`).

## For the canonical family and the standard subgroups

* `ArthurTruncation.exists_canonical_lift_of_central`: the same statement for the standard
  Levi and parabolic subgroups of a set `J` of characters equal to the index set of `Q` in the
  canonical family (`StandardParabolicFamily.ofMaximalSplitTorus`).
* `twistedPairingIntegrand_familyRadical_mul`: for `R ⊆ Q` and continuous functions `φ`, `ψ`
  on `U_Q(𝔸) M_Q(F) \ G(𝔸)`, the integrand of the `R`-term of `I_Q`
  (`twistedPairingIntegrand`) is left invariant under `U_Q(𝔸)`. Proof: `U_Q(𝔸) ⊆ U_R(𝔸)`
  (`StandardParabolicFamily.radical_le_of_le`); the relative truncations are invariant
  (`relativeTruncation_familyRadical_mul`) and so is the height `H_0`
  (`height_familyRadical_mul`).
* `twistedPairingIntegrand_standardRadical_mul`: the same statement for the unipotent radical
  of the standard parabolic subgroup of a set `J` of characters equal to the index set of `Q`.
