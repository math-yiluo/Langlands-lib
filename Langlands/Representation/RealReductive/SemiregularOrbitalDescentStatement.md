# Simultaneous descent at a semiregular element

`Langlands.RealReductive.SemiregularOrbitalDescentStatement` formulates a
local comparison of **values** of invariant integrals with a rank-one
Lie algebra model. It has the group, Cartan, plane, positive systems,
cover points, Iwasawa coordinates and measure hypotheses of
`InvariantIntegralJumpIdentityStatement`. In particular `s` is the
common projection of `x,x'`, and only `±α` are singular at `s` in the
original Cartan. The normalized plane satisfies `[T,U] = −V`, `[T,V] = U`
and `[U,V] = T`. Put `E = 𝔥 ∩ ⁰𝔤`, `a(Y) = Im α(Y)` and `K(Y) = Y − a(Y)T`.
The map `κ` represents `K` in the second Cartan.

There is a nonzero complex constant `c` such that for each compactly
supported Schwartz function `f` on `⁰G` there is one smooth compactly
supported test `φ` on `E × (ℝ × ℂ)` with the following property. For
`(Y,t)` sufficiently close to zero and `t ≠ 0` the two points

`y = x exp~(K(Y) + tT)` and `y' = x' exp~(κY + tV')`

are regular in their respective covers. With `O(Y,p)` denoting
`rankOneNormalizedOrbitIntegral 1 p (fun z => φ (Y,z))`, one has

`F_f^H(y) = t O(Y,(t,0))`,

`c F_f^{H'}(y') = |t| O(Y,(0,|t|))`.

The neighborhood may depend on `f`. The redundant parameter along `T`
allows the same domain on both sides. A cutoff in `Y` equal to one near
zero is harmless. Only the original Cartan integrals occur, with no
smooth extension or limiting assumption.

## Origin of the comparison

Knapp (1986), §XI.4, printed pp. 402–403, item (3), describes how the
rank-one jump of (11.36), printed p. 398, enters the general Cartan
comparison. Bouaziz (1994), §3.2, printed pp. 579–580, specifies the
semiregular data and the jump for derivatives. The simultaneous test
above is an internal descent formulation motivated by these results.
It uses the following geometric calculation.

The centralizer Lie algebra in `⁰𝔤` splits into the common Cartan
kernel and the span of `T,U,V` by the root-space decomposition. On this
span the quadratic invariant in axial and plane coordinates is
`q(x,z) = x² − |z|²`. The connected adjoint orbits of `tT` and `tV` are
respectively one sheet at `q = t²` and the whole level `q = −t²`.
Descent by conjugation at `s` integrates a localized test over the
transverse variables, leaving the same test on the centralizer for
both calculations. One can descend using the identity component and
include the other components in the transverse integral. Passing from
the identity components of the Cartans to the full Cartans then gives
fixed measure factors.

For the denominator comparison, remove the singular root pair. The
remaining discriminant is nonzero at `s`. Its local square root on the
centralizer supplies a common smooth factor, up to constants from
choices of square root and locally constant signs. The singular factors
are proportional to `sin(t/2)` and `|sinh(t/2)|`, respectively, including
the real-root sign on the split side. After extracting `t` and `|t|` the
remaining factors are the restrictions, up to constants, of the same
power series in `q`, since `sin(t/2)/t` continues to `sinh(t/2)/t` on
replacing `t²` by `−t²`. Such common factors can be included in `φ`.
The rank-one quotient integral uses the fiber measure divided by `|t|`
as in `Langlands.Shimura.PEL.HarrisShelstadRankOneOrbitalLimit`.
The scalar for the first Cartan can be absorbed into the test, leaving
only the relative scalar `c`. The module states the comparison and
does not prove this descent argument.

## References

- A. W. Knapp, *Representation Theory of Semisimple Groups* (1986),
  §XI.3, printed p. 398 and §XI.4, printed pp. 402–403,
  `knapp-1986-representation-theory-semisimple-groups`, SHA-256
  `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
- A. Bouaziz, *Intégrales orbitales sur les groupes de Lie réductifs*
  (1994), §3.2, printed pp. 579–580, `bouaziz-1994-real-group-orbital-integrals`,
  SHA-256 `cfbb91a619bf7ca8de4972e9fa4b533bcaa32e52a52aefede77afa4e9d6ed833`.
