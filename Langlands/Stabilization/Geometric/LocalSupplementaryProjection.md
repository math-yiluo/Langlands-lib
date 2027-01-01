# The supplementary map on tests of fixed central character

This module specializes the local construction in Arthur, *A stable
trace formula III*, §3, pp. 27–39, equations (3.2′) and (3.9). The domain
`G.zeroTests T` imposes the translated parabolic unipotent restrictions
at each height. It uses all the tests satisfying those restrictions,
without imposing instability.

`AuxiliaryProjection` supplies a transfer of semisimple parameters and
a map from auxiliary heights to source Levi heights compatible with
the norm. It also specifies the correspondence of central points and
the shift law after projecting to the ambient group. The existence of
these comparison data is an input. `ambient` composes the given
projection with `leviHeight`. The matching identity for the norm and the
source height formula show that for matching regular elements this is
the ambient height of the Levi element.

`input` cuts the fixed character test to that ambient height.
`zeroSpace_comap` puts the resulting compact orbital class in the
parabolic kernel. The class agrees with `inputAt` on matching elements.
For a central translate, lift its original ambient height to an actual
point by surjectivity onto the height image. The shift law and the
source slice translation formula identify the pullback of the new
class with the old class multiplied by the inverse source character.
`Covariant` specifies the compact weighted distribution law with the
ratio of the central characters. The source character cancels in
`regular_data`, leaving precisely the inverse auxiliary character.

`SupplementaryDatum.elliptic_map` uses a globally elliptic
nonprincipal datum and a chosen localization in the elliptic comparison
data. On the common matching locus, density gives separation and
`germsOn_of_matching` gives compact germs from paired expansions,
top term conditions, the transfer data and the lower comparison
and germ hypotheses. With the matched equations, descent data,
central and height hypotheses, admissible compact modification,
section bound and character laws in the theorem, `ellipticAt` now
constructs the unique map into the full central orbital space cuspidal
for the specified restrictions. It also gives a linear compact variant
and its evaluation on singular stable distributions.

In the nonelliptic case `nonelliptic_map` applies the descent result
`nonellipticAt` to the same input. The map is zero by the vanishing
condition in `RealizesAt`. In both cases `realizesAt_iff_basis` gives
the equivalent evaluation identity on any full stable geometric basis.

Both `nonelliptic_map` and `elliptic_map` take `H.HeightComparison D`
for the full central target. This comparison bounds the number of full
heights modulo the kernel above each projected height. The input map
uses the separate projection to source heights.
