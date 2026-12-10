# Existence of a minimal parabolic pair

`ArchimedeanMinimalParabolicPairExistenceStatement` says that every linear real
reductive group has a `ParabolicPair R` with maximal abelian split part in
the dagger-fixed Lie directions. Those directions form the subspace `𝔭`
for the Cartan involution `X ↦ -X†`. The proposition applies to all
`RealReductiveGroup` data.

Wallach, *Real Reductive Groups I* (1988), §2.1.6, printed pp. 44–45,
chooses a maximal abelian subspace `𝔞` of `𝔭` and an element `H₀` at
which every restricted root is nonzero. The centralizer of `H₀` is then
the centralizer of `𝔞`. In §§2.2.6–2.2.7, printed pp. 50–51, the empty
subset of the simple restricted roots gives the minimal parabolic
subgroup and its pair. The Lean proposition expresses this construction
in the `ParabolicPair` interface, where `𝔞` is the split part and `H₀`
is the regular element.
