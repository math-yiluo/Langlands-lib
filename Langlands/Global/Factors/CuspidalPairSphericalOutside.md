# Sphericity of all compact slices outside one finite set

`IsSection.exists_isSphericalSectionOutside` shows that every cuspidal pair section is spherical outside some finite set in the sense of `IsSphericalSectionOutside`. This includes the expansion of each normalized compact slice in products of cusp forms for the first realization and the dual of the second, with each factor spherical outside the same set. The result uses the compact finiteness and open stabilizer in `IsSection`.

For a function on the adelic group, `normalizedLeviRestriction` is the linear map sending it to its restriction to the Levi divided by the half modulus. Apply it to the span of all right translates of the section by the standard compact subgroup. The image is finitely generated and lies in `pairSpan` by the defining Levi condition.

The spaces `sphericalPairSpan` increase with the finite exceptional set. Each product generator lies in one of these spaces by `exists_isSphericalOutside` applied to both factors. Their supremum therefore contains the image. Finite generation makes the image a compact element of the lattice of submodules, so one member of this directed family contains the entire image. Finally `exists_localInclusion_mem` supplies a finite set outside which the local integral subgroups lie in the open stabilizer of the section. Taking the union gives both assertions at once.
