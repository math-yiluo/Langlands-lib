# Normalization on the endoscopic hyperspecial coset

In a `DiagramLevi.TargetChart`, `extension` gives the normalization of `ExtensionData` using the subgroup transported from `D.N.integralPoints`. The level condition of the chart ensures that the character is trivial on this subgroup. The original open subgroup of `UnramifiedLift` may be larger. `normalized` keeps that neighborhood and the character, and uses the normalized function on the twisted space.

The construction starts with an arbitrary point of the rational target. `DiagramCentralCocycle.targetOrigin` produces an integral coordinate satisfying the twisted Galois equation, and `exists_target` realizes it in the chart. For any such origin `o`, `mem_coset_iff` identifies the coset of `extensionAt o` with the entire integral locus. Indeed the ratio of two integral coordinates is integral, and `DiagramTorsionCoordinate.mem_integralPoints_iff` detects membership of the corresponding rational translation in the integral model. The converse follows by multiplication.

Consequently `extension_eq` follows by rebasing, and `extension_one` holds at every integral coordinate. The initial lift is this function if and only if it is one at a single integral origin (`lift_eq_iff`). This criterion follows by simple transitivity and the common translation character. No normalization of an arbitrary equivariant lift is inferred from its translation law alone.

`killsCover_of_parameter` also verifies `KillsCover` whenever the pullback of the character is given by a dual cycle for the diagram's maximal torus and derived cover. A rational point of the cover gives a fixed geometric lift of its projection. The abelianization lemma `TorusAbelianization.trivial_on_sc` therefore applies to this projection.
