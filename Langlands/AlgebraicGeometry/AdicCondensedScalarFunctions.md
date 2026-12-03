# Functions acting on the adic and condensed coefficient units

Let `E` be a finite subextension of `ℚ̄_ℓ`. The global sections of the condensed coefficient
ring `E_X` on the pro-étale site of `X` are continuous functions from the underlying space of
`X` to `E`. The inclusion `E_X → ℚ̲̄_ℓ,X` sends these sections to the corresponding bounded
`ℚ̄_ℓ`-valued functions.

`adicUnitEnd_eq_subfieldSection` identifies an endomorphism of the adic coefficient unit that
acts by such a function with multiplication by the corresponding section of `ℚ̲̄_ℓ,X`.
The proof checks the two finite-field coefficient comparisons on profinite test objects,
then computes the image of the section through the inclusion into the adic coefficient ring.
An endomorphism of the condensed regular module is determined by the image of its unit.

`Γ_map_integersToPadicAlgCl` identifies the image of a continuous `𝒪_E`-valued function under
the composite `𝒪_E → E → ℚ̄_ℓ` with the section obtained from the corresponding `E`-valued
function. The composite inclusion of condensed coefficients is monic by the inclusion of
integers and the retraction onto the finite subextension.
