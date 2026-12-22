# Flag classification and normalized comparison for types B and C

Fix a p-adic field \(K\) and \(n\ge 0\). The `SplitBC` constructions use
`Family.sp` for \(\mathrm{Sp}_{2n}\) and `Family.oddSO` for
\(\mathrm{SO}_{2n+1}\). `rationalSystem_sp` and `rationalSystem_oddSO`
identify the uniform system with the systems of `SymplecticRationalParabolics`
and `OddOrthogonalParabolics`.

## Which matrix subgroups occur

`parabolic_iff` says that a subgroup is a rational parabolic point image
if and only if it is conjugate in the matrix group to `standardParabolic`
for some collection of cuts. These are the stabilizers of the initial
isotropic coordinate spaces of the specified dimensions. `maximal_iff`
characterizes maximal proper members by the same condition for a single
cut, of dimension \(i+1\) for \(i\in\mathrm{Fin}\,n\). This gives no
maximal proper members when \(n=0\).

For the proof, `Cuts.indices` and `Cuts.ofIndices` pass between positive
cut dimensions and zero-based indices. The bounds on the cuts make the
shift reversible. By `flagStabilizerStatement` and `singleLevi_flag`,
the intersection indexed by the shifted cuts is exactly the stabilizer
of the original flag. Apply the two directions of each classification
in `FlagParabolicClassification`.

## Normalized comparison

`rationalParabolics K b n` supplies the realized system.
`normalizedComparison K b n` applies `ClassicalNormalizedComparison` to it,
giving rational series coverage and the comparison at any maximal proper
member. For a specified cut one can instead use `singleComparison K b n i`
directly. It gives the normalized Jacquet and induction isomorphisms,
modulus identities, positivity and occurrence equivalences for the
coordinates of `singleLevi K b i`. Its input `singleData` is obtained by
applying the dynamic model construction with the identity conjugator to
the face of the given flag. Thus the general linear block is the one of
dimension \(i+1\) and the remaining factor is the same family in rank
\(n-i-1\).
