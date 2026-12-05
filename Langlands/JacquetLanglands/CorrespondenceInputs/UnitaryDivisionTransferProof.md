# Existence of the inverse Jacquet–Langlands transfer

`unitaryDivisionTransferExistence` proves [the inverse transfer statement](UnitaryDivisionTransfer.md)
with independent field and representation universes `u`, `uV` and `uW`. For a
characteristic-zero nonarchimedean local field `F` and a central division algebra `D`
with its module topology and dimension `n²` over `F`, every irreducible admissible
smooth representation of `Dˣ` with unitary scalar character has a smooth partner
on `GL_n(F)`. The partner is irreducible, admissible and essentially square-integrable,
and its character on matching regular elements is the division character times
`(-1)^(n-1)`.

The proof first applies `divisionOutsideComponentsPlaceLevel_of_gamma` to the
existence, conductor bounds and comparison theorems for the local gamma factors.
This gives uniform local levels for summands with prescribed outside components.
`divisionAlgebraRelativeHeckeClassPlaceLevelReduction` uses these levels, fixed-level
finiteness on the compact quotient and archimedean isotypy to obtain relative
Hecke-class finiteness. The gamma-factor argument follows the order comparison of
Deligne–Kazhdan–Vignéras, §B.1.e, printed pp. 80–81, which uses epsilon factors.

The proof supplies that finiteness result, the cuspidal trace comparison, the
split cuspidal spectral expansion, the exact restricted-product trace factorization
and local genericity to `divisionTwoPlaceIdentityReduction`. This gives the two-place
character identity with all fields and representation carriers in `Type`.

`unitaryDivisionTransferExistence_of_smallInputs` combines this identity with
`divisionEllipticOrthogonality`. Elliptic orthogonality makes the sum of squares of the
positive integer multiplicities equal to one, so only the prescribed division
representation paired with the auxiliary trivial representation contributes.
The auxiliary split character is constant on the regular elliptic set. Pairing
it with the Steinberg character identifies the constant as `(-1)^(n-1)`, which
gives the character identity at the original place. Compatible local-model
isomorphisms and representation equivalences transport the pair to the requested
field, division algebra and carrier universes.

The two-place comparison, multiplicity argument and Steinberg sign are from
Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples p-adiques*
(Hermann, 1984), §B.1, printed pp. 78–82 (PDF pp. 82–86). The
[statement's source notes](UnitaryDivisionTransfer.md#sources) give the bibliographic
record and the precise scope of the formal statement.
