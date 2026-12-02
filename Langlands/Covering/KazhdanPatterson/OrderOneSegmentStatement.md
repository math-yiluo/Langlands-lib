# Covered and linear segments in degree one

`OrderOneSegmentStatement` compares a genuine segment on a
degree-one cover with the corresponding ordinary segment of
Zelevinsky. It states the unit reducibility step, the
comparison of the ordered members, and the two comparisons of
segment constituents.

## Inputs

The quantifiers use one universe. The field \(F\) has instances
`Field`, `ValuativeRel`, `TopologicalSpace` and
`IsNonarchimedeanLocalField`. The covering degree is \(1\), with
`hn : ((1 : ℕ) : F) ≠ 0` and
`hA : ∀ a : rootsOfUnity 1 F, a ^ (1 : ℕ) = 1`.
Use cocycles `K s` on \(\mathrm{GL}_s(F)\) with coefficients
`rootsOfUnity 1 F`, a pairing `H : Fˣ →* Fˣ →* rootsOfUnity 1 F`,
and `c : ℤ`. Put `G s := (K s).pointwiseMul (determinantTwist H c)`.
The family `D s : LocalSplitData (projection (G s))` supplies
open local splittings and the cover topologies. The
coefficient character is `ε : FaithfulCoefficientCharacter
(rootsOfUnity 1 F)`. The cocycles take values in the one-element
group, so `orderOneToLinear` transports genuine smooth objects
along the inverse of projection.

The input `Δ : KPCuspidalSegment …` has irreducible genuine
base \(\rho\) of positive rank \(k\) with vanishing normalized
Jacquet modules at proper standard parabolics. Its real step
\(s_\rho\) satisfies `IsKPReducibilityExponent`. The endpoints
\(a\le b\) are specified by the integer start and positive
length \(\ell=b-a+1\). Its degree is \(r=k\ell\).
The ordinary field data `T` are `LocalFieldData.ofInstances F`
on `AllFieldBZ.LocalFieldPackage.ofField F`.

## Conclusions

`OrderOneSegmentComparison` first gives \(s_\rho=1\).
It gives an actual ordinary `SupercuspidalRep` \(A\) of
\(\mathrm{GL}_k(F)\) whose underlying representation is
isomorphic to the projection transport of the first factor
`Δ.val.member 0`. The linear segment `S : T.Segment` has
base rank \(k\), base class `A.isoClass`, and length \(\ell\).
For all \(i\) with \(0\le i<\ell\), the actual factor
`T.segmentFactor S A i` is isomorphic as a smooth object to the
transport of `Δ.val.member i`.

For each character \(\omega\) of the centre of the cover in
degree \(r\), take a genuine smooth representation \(X\) at
that degree whose centre acts by \(\omega\). Then
`IsKPSegmentSocle` for \((\Delta,\omega,X)\) is equivalent to
`T.IsSegmentSocle` for `S` and the transport of \(X\).
`IsKPSegmentHead` is equivalent to `T.IsSegmentHead` for the
same data. These are the irreducible socle and cosocle
relations for the two actual increasing-order normalized
inductions, using the metaplectic tensor on the cover and
the external tensor on the linear group. The central action
hypothesis supplies the character needed on the covered side.

The degree-one normalized Jacquet comparison identifies the
quasicuspidal base with an ordinary cuspidal representation.
For the linear group, the product of \(\rho\) and
\(\rho\nu\), with \(\nu=|\det|\), is reducible by Zelevinsky,
§1.11. The corresponding degree-one product satisfies the
covered reducibility criterion at \(1\), hence the positive
step must be \(1\). Projection then identifies
\(\rho\nu^{a+i}\) with the \(i\)-th twist from the ordinary
starting class. The degree-one product comparison identifies
their normalized inductions. Transporting an irreducible
socle or cosocle preserves the embedding or quotient and its
image or kernel condition. In the reverse direction, pull
the ordinary tensor back to the covered Levi. This tensor's
central action agrees with the prescribed one because the
constituent is nonzero and the central action on induction
is inherited from the Levi. The two comparisons thus use
the same scalar on the centre.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087.
See §4.1, pp. 1061–1063 (PDF pp. 21–23), for the degree and
cover, §§5.1–5.2 and 5.4, pp. 1067–1070 (PDF pp. 27–30),
for the parabolic functors, product and cuspidality, and
Proposition 6.10 and §7.1, pp. 1081–1082 (PDF pp. 41–42),
for the exponent and segment representations.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

Zelevinsky, *Induced representations of reductive p-adic
groups II. On irreducible representations of GL(n)*,
Ann. Sci. Éc. Norm. Supér. (4) 13 (1980), 165–210.
The reducibility point is in §1.11, p. 175 (PDF p. 12).
The linear segment and its two constituent representations
are in §3.1, p. 180 (PDF p. 17), and §9.1, p. 197
(PDF p. 34). [doi:10.24033/asens.1379](https://doi.org/10.24033/asens.1379)
