# Global Theorem 1 implies Global Theorem 1′, with the support of products

The theorem `geometricCorollarySupport` proves `GeometricCorollarySupportStatement`
from the module `GeometricCorollarySupport`. It combines the geometric corollary
with the implication from product support to product admissibility.
The mathematical sources are J. Arthur, *A stable trace formula I. General
expansions* (2002), §2, p. 31, and §10, Corollary 10.4, p. 141.

## `DistributionBasis.weylFinite`

Every distribution basis `D` satisfies `DistributionBasis.WeylFinite`. The
semisimple class `D.semisimple e` of a basis element is a member of
`GlobalCentralTorus.Character.semisimpleClasses`, so it is an orbit
`Z.orbit (Z.domain V) j x`. By `GlobalCentralTorus.weylTuple_image_orbit`
(module `Descent.OrbitAdmissibility`), the image of such an orbit under
`GlobalKGroup.weylTuple V` is the singleton of the Weyl tuple of `⟨j, x⟩`,
which is finite. The constancy rests on the invariance of the adjoint
characteristic polynomial under conjugation and central translation.

## `geometricCorollarySupport_of`

Assume `GeometricCorollaryStatement` and `ProductAdmissibilityStatement`. Take
the data of `GeometricCorollarySupportStatement` and inputs
`H : (O i).SupportInputs Vram Vfund`. Apply `ProductAdmissibilityStatement` to
the Levi family `L i` and the enlargements `(O i).X`. The ordinary data supply
the restriction laws `(O i).restriction`. Use `DistributionBasis.weylFinite`
for the basis of the group and for the basis of every proper Levi subgroup.
The field `H.support` supplies the support hypothesis.

The two conclusions have exactly the types of the fields `largeΓ` and `largeΔ`
of `OrdinaryData.ComparisonInputs`. Together with the six common fields of `H`
they form inputs `(O i).ComparisonInputs Vram Vfund`. `GeometricCorollaryStatement`
applied to these inputs gives the five conclusions.
`OrdinaryData.FormulasOnParts` of the assembled inputs reduces by definition to
`H.FormulasOnParts`, since both read only `sM` and `quasi`, which are those of `H`.

## `geometricCorollarySupport`

The final step applies `geometricCorollarySupport_of` to `geometricCorollary`
from `GeometricCorollaryProof` and `productAdmissibility` from
`ProductAdmissibilityProof`. These prove `GeometricCorollaryStatement` and
`ProductAdmissibilityStatement`, respectively.
