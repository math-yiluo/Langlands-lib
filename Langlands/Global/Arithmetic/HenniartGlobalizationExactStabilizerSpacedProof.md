# Spaced Harris data in relative globalization

`Langlands.Global.henniartGlobalizationExactStabilizerSpacedTC_of_inputs`
proves `HenniartGlobalizationExactStabilizerSpacedTCReductionStatement`.
Given a p-adic field `K` and a homomorphism `q` from its absolute Galois
group to a finite group, `exists_open_normal_le` gives an open normal
subgroup whose Weil preimage lies in `factoringKernelClosure K q`. This is
the closure of the kernel of `q` composed with the Weil projection. The
open normal subgroup has a finite Galois fixed field `M` over `K`.
`henniartCommonBaseRealizationEven` gives one CM base `F` of even real degree
and a distinguished place `v` for all subextensions of `M`.
`familyGaloisOverfield` embeds the inducing fields of the paired
configurations into one finite Galois extension `E` of `F`. The CM
structure on `F` gives the required totally complex base.

The relevant submodule is the image of `weilImage F E c v` under exact
realization and restriction to the given local Weil group.
`realizeExact_includeUnitary_mem_of_induced` reduces membership for all
classes factoring through `q` to membership for unitary monomial generators
from subextensions of `M`. For each such generator,
`exists_regularHeckeInduction_datum_at` uses the even degree, the spaced
character realization and the spaced Harris proposition at its paired
configuration. It gives a regular conjugate-inverse Hecke character, its
cuspidal weak induction, a unique place above `v` and a modulus-one
unramified correction. Its equality identifies the corrected induced local
class with the prescribed monomial generator.

`Henniart.Numerical.exists_weilImage_realizeExact_monomialTC` places the
corrected class in the realized Weil image. It uses
`cuspidalAllLocalIrreduciblePresentationExistence`, the restriction and
central-character premises, and totally complex supercuspidal induction.
The statement retains the local transfer premise of
`henniartGlobalizationExactStabilizerTC_of_inputs`. The monomial theorem
applies `localTransferReciprocity` in its proof of the unramified twist.
Restriction along `completionWeilTransport` proves membership in the
submodule.

`Langlands.Global.henniartGlobalizationExactStabilizerSpacedReduction`
proves `HenniartGlobalizationExactStabilizerSpacedReductionStatement`.
It specializes unrestricted supercuspidal induction to totally complex
fields, inserts `harrisDatumCharacterRealizationExactStabilizerSpaced` and
returns the field, place, completion isomorphism and coverage from the
preceding theorem. This implements the common-base and Brauer induction
argument of Henniart (2000), §§3.3–3.7. The quadratic subfield of
Henniart (2001), §5.1, gives the even real degree. The weight gap
gives regular highest weight for the Library's form of the multiplicity
input from §5.5.
