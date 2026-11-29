# Representatives of irreducible ℓ-adic Galois classes

`irreducibleLadicClassOf` takes a finite-dimensional action of the
absolute Galois group of a nonarchimedean local field on its actual
`PadicAlgCl ℓ`-vector space. It takes continuity, finite coefficient
definition, irreducibility and a positive rank identity as inputs.
The underlying algebraic class of the result is the class of the
given action, as recorded by
`ladicClassForget_irreducibleLadicClassOf`.
`irreducibleLadicClass_rep_properties` starts from equality with that
algebraic class. It chooses a certified representative and applies the
continuity, finite model, irreducibility and rank invariance lemmas
along the resulting invertible intertwiner.

`ladicScalarExtension_restrict_isContinuous_isIrreducible` supplies
continuity and irreducibility for the actual complex Weil representation
obtained from the given action. It applies when `ℓ` is different from the
residue characteristic, using any supplied embedding `PadicAlgCl ℓ →+* ℂ`.
Irreducibility gives positive rank. The proof passes to the certified
Galois class, applies `Langlands.Henniart.ladicWeilTransport`, and uses
the observed equality in the algebraic quotient to transport the
certificates of the Weil class to the scalar-extended action.

Laumon (1987), `laumon-1987-fourier-weil`, (2.1.2) and (2.1.2.1),
p. 152, gives the continuous finite-coefficient representation
convention. Henniart (1988), `henniart-1988-numerical`, §§4.1–4.2,
pp. 509–510, uses those classes and compares finite-image representations
over the two coefficient fields. The declarations here use the
Library's genuine isomorphism quotients and its Weil transport for
continuous irreducible classes.
