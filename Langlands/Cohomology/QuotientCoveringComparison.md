# Cohomology of local coefficients on a quotient covering

The covering equivalence transports injectives to the local-homeomorphism site. Over the whole base, the Galois covering comparison makes sections of those injectives group-cohomologically acyclic. The invariant-section comparison identifies derived invariant global sections with ordinary cohomology on the quotient. If the underlying sheaf on the cover is acyclic for ordinary global sections, dimension shifting therefore computes the quotient cohomology by the group cohomology of its section representation.

For locally constant functions with the diagonal action, the descent formula is the sheaf of equivariant functions on the inverse images of opens. If the cover is connected, every locally constant global function is constant. The map by constant functions intertwines the global diagonal representation with the given coefficient action. This gives the module-linear comparison for associated coefficients under the explicit acyclicity hypothesis on the cover.

`locallyConstantUnderlyingIso` identifies the underlying sheaf of the moving-space sheaf of locally constant functions with `LocallyConstantFunctions.sheaf X R M`. When the cover `X` is contractible, `TopologicalDerivedSections.isZero_ordinaryCohomology_of_contractible` supplies the acyclicity hypothesis, and `orbitSheafCohomologyIsoOfContractible` identifies `Hⁱ(Y, orbitSheaf p ρ)` with `groupCohomology (Rep.of ρ) i` for every `i`.

The covering-space description is the one used in Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, second edition, VII.2, pp. 139–141.
