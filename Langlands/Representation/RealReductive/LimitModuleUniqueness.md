# Uniqueness of a connected limit module

For a connected real reductive group `hasUniqueLimitModule` proves that
two limits of discrete series with the same Cartan, parameter and positive
system have equivalent Harish-Chandra modules. The parameter may be
singular. The result compares the full modules, including the zero case.
It does not assert uniqueness across different choices of chamber.

`IsLimitTranslationData` records the part of the downward translation
description needed for comparison. It specifies a dominant integral shift
and a finite irreducible factor of the opposite bottom weight. The given
module is the translated block of some regular limit at the shifted
parameter in the same chamber. `exists_translationData` obtains these
data from `isLimitOfDiscreteSeries_iff_downwardTranslation` by viewing
the discrete series there as a regular limit.

Write the two shifts as $\mu$ and $\nu$ and the common parameter as
$\lambda$. The parameter $\lambda+\mu+\nu$ is regular since
$\lambda+\mu$ is strictly dominant and $\nu$ is dominant. Integrality
after subtracting $\rho$ follows by adding both shifts to
$\lambda-\rho$. The discrete series parametrization on the full norm-one
subgroup supplies a common discrete series at this higher parameter.
The compact Cartan ensures the norm-one subgroup is the whole group.

`IsLimitTranslationData.equivalent_tensor_of_higher` first translates
that series by the factor of bottom weight $-\nu$. The translated module
has an admissible Hilbert realization which is a limit at $\lambda+\mu$.
By `hasUniqueLimitModule_of_regular` this is equivalent to the original
regular source. Translating again by the factor of bottom weight $-\mu$
therefore produces the first limit. The central spectrum calculation
`translation_translation_equivalent` permits omission of the intermediate
block projection, so the final module is obtained by translating once
with the tensor product of both factors. The second limit arises with
the two factors in reverse order. The tensor flip intertwines the compact
and Lie algebra actions, hence it gives an equivalence on the final blocks.
