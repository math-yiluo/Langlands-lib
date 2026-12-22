# Normalized charts and the Kaletha–Prasad building of one local field

This module states that a normalized chart of the weighted facet machinery
(`Langlands.Endoscopy.Weighted.FacetChart`) at a position of a transport
determines a point of the reduced Bruhat–Tits building of the chart's group,
in the sense of Kaletha–Prasad: the chart's rational split-bound lattices are
the Moy–Prasad Lie lattices at that point, at every rational depth, and the
chart's full fixer is the bounded stabilizer of that point. It also states four
inputs from which this comparison follows; the module
`Langlands.Endoscopy.Weighted.FacetKPAssembly` proves the comparison from them.
The file states these propositions and proves none of them.

## Setting

`F` is a nonarchimedean local field and `C : Chart R P` a chart over the tame
grading `P`; `C.G` is its connected reductive group over `F` and `C.redG` the
proof that it is connected reductive. For a rational toral point
`v : ToralPoint D ℚ` and `d : ℚ`, `C.splitBound v d` is the set of vectors of
the Lie algebra over the separable closure of `F` whose toral coordinates have
valuation at least `d` and whose root coordinate at `a` has valuation at least
`d - a(v)` (`Chart.splitBound` and `Chart.rootDepth`). `C.Fixes v h`
(`FacetBase`) says that `h ∈ G(F)` has valuation
height zero and that `Ad(h)` preserves every set `C.splitBound v d`; the height
condition is membership in `G(F)^1`, the common kernel of the norms of the
`F`-rational characters (`FixerTopology.valuationHeight_eq_zero_iff`).
`GeometricLie.extend` is the scalar extension of a rational Lie vector.

The building side is a `KPBuildingAssignment` `𝔅`, which assigns a datum
`𝔅.datum F G hG : KPBuildingDatum G` to every connected reductive group over
every local field of the universe. `𝔅.IsValid` says that Bruhat–Tits theory is
available in `𝔅` for every such group, in the sense of the clauses of
Kaletha–Prasad Definition 4.1.26 (`FullValidity.Assignment`), and
`SatisfiesUnramifiedDescent` is the descent from the maximal unramified
extension. The statements quantify over every valid assignment with unramified
descent: they do not refer to a particular construction of the building.

## Definitions

- `kpLieFiltration Bd hP` is the `LieFiltrationData` of the base
  `Bd.base : ParahoricBuildingData G` built by
  `ParahoricBuildingData.lieFiltrationData` from the Library's centralizer
  models (`Langlands.Geometry.Building.centralizerModel`), affine root group
  models (`affineRootGroupModel`) and minimal congruent order
  (`minimalCongruentOrder`). Its lattices `lieFiltrationReal x r` for
  `x` in the apartment and real `r` are the Moy–Prasad lattices
  `𝔤_{x,r} = Lie(𝒢_{x,r})` of KP §13.3.1, described in KP §13.3.3 as the
  `𝒪`-span of `𝔷_r` and of the `𝔲_ψ` with `ψ(x) ≥ r`
  (`KPMoyPrasadLieLattices`, `KPLieFiltrationDual`).
- `Chart.KPLatticeAt C Bd hP v x g` says that for every rational `d` and every
  rational Lie vector `X`, the extension of `X` lies in `C.splitBound v d`
  exactly when `Ad(g⁻¹) X ∈ 𝔤_{x,d}`; that is, the rational split-bound lattice
  of `C` at `v` and depth `d` is `Ad(g) 𝔤_{x,d} = 𝔤_{g·x,d}`.
- `Chart.KPFixerAt C Bd v x g` says that `C.Fixes v h` holds exactly when
  `h ∈ Bd.base.compactStabilizer (g • Bd.base.apartmentMap x)`, the group
  `K_y = G(F)^1 ∩ G(F)_y` of KP Theorem 4.2.15 at the point `y = g · x` of the
  reduced building. This is the full stabilizer in `G(F)^1`, with all its
  components, not the connected parahoric subgroup.
- `Chart.KPPoint C Bd hP v` packages an apartment point `x`, a rational point
  `g` and both properties for the point `g · x`.

## Statements

- `FacetKPPointStatement` (the comparison): for every valid assignment `𝔅` with
  unramified descent, every chart `C` normalized by words `w`
  (`C.NormalizedBy w`), realizing a transport `t` (`C.Realizes t`), and every
  position `v` of `t` (`t.Position v`), under the prime condition
  `WaldspurgerGood N (ringChar k)` and the rank bound `finrank ℤ D.X ≤ N`, the
  type `C.KPPoint (𝔅.datum F C.G C.redG) hP v` is nonempty.
- `FacetKPLatticeStatement`: under the same hypotheses there are `x` and `g`
  with `C.KPLatticeAt (𝔅.datum F C.G C.redG) hP v x g`.
- `KPAdjointCompatibleStatement`: for every datum of a valid assignment with
  unramified descent, `kpLieFiltration` is `IsAdjointCompatible`
  (`KPLieFiltrationOnBuilding`): the normalizer `N(F)` transports the lattices,
  `Ad(n) 𝔤_{x,r} = 𝔤_{n·x,r}`, and the group `G(F)^♯_x` used in the quotient
  construction of the reduced building (KP (7.6.2), Remark 7.6.5) stabilizes
  `𝔤_{x,r}`. These are the facts that make `x ↦ 𝔤_{x,r}` descend to the
  reduced building (KP §13.3.1, §13.3.4); `lieFiltrationOnBuilding` is the
  resulting family, with `𝔤_{g·x,r} = Ad(g) 𝔤_{x,r}`.
- `KPLatticePointStatement`: two points `y, y'` of the reduced building with
  `𝔤_{y,d} = 𝔤_{y',d}` for all rational `d` are equal.
- `FixesRationalStatement`: under the chart hypotheses of the comparison,
  `C.Fixes v h` holds exactly when `h` has valuation height zero and, for all
  rational `d` and rational `X`, the extension of `Ad(h) X` lies in
  `C.splitBound v d` exactly when the extension of `X` does.

## Mathematical content and hypotheses

Over the separable closure, where the chart's torus `T` splits, the sets
`C.splitBound v d` are the Moy–Prasad lattices of the split group at the point
`v` of the apartment of `T`, and the rational lattices of the chart are their
`F`-rational points. By `C.Realizes t` and `t.Position v` these sets are
stable under the Galois group. Under the prime condition every maximal torus
splits over a tamely ramified extension (`WaldspurgerGood N p` contains
`N + 2 ≤ p`, the rank `finrank ℤ D.X` of `T` is at most `N`, and the order of
a finite subgroup of `GL_n(ℤ)` has no prime factor larger than `n + 1`). Tamely ramified descent (KP §12.9,
Proposition 12.9.4, for the Moy–Prasad groups) then places `v` at a point of
the building over `F` whose Moy–Prasad lattices are these rational lattices.
This is the content of `FacetKPLatticeStatement`.
The normalization `C.NormalizedBy w` is part of the hypotheses because the
root coordinates must be the coordinates of a Chevalley-type system:
rescaling the root coordinate at `a` alone by an element of nonzero valuation
gives sets that are not the Moy–Prasad lattices of a point of the apartment of
`T`, since the shifts at `a` and `-a` no longer add up to zero.

The fixer comparison follows from the lattice comparison: an element of
`G(F)^1` fixes the point `g · x` of the reduced building exactly when it
preserves all its lattices (`KPLatticePointStatement` together with the
equivariance `𝔤_{h·y,d} = Ad(h) 𝔤_{y,d}`), and preserving all rational
split-bound lattices is preserving the geometric split-bound sets
(`FixesRationalStatement`). The point is described as `g · x` with `x` in the
apartment, because that is the form in which `lieFiltrationOnBuilding` is
computed.

The statements concern one local field. The comparison of two charts over two
fields, the reduction maps of the full fixer to finite-field groups and integral
models of the fixer are not treated here.

## Sources

- T. Kaletha and G. Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge
  University Press, 2023: Definition 4.1.26 (availability of Bruhat–Tits
  theory); Theorem 4.2.15 (the groups `K_y = G(F)^1 ∩ G(F)_y`);
  (7.6.2) and Remark 7.6.5, printed p. 266 (PDF p. 297), for the quotient
  construction of the building; §13.3.1 and §§13.3.3–13.3.4, printed
  pp. 470–471 (PDF pp. 501–502), for the lattices `𝔤_{x,r}` and their
  behaviour under `G(F)`; §12.9.1 and Proposition 12.9.4, printed
  pp. 463–465 (PDF pp. 494–496), for tamely ramified descent. The authors'
  corrections of 1 November 2024 do not change §13.3.

## Provenance

Derived. The definitions transcribe the Moy–Prasad lattices and bounded
stabilizers of the sources in the Library's vocabulary; the five statements are
the identification of the chart data with these objects and its decomposition
into the lattice identification, the descent of the lattices to the reduced
building, the determination of a point by its lattices, and the reduction of the
full fixer to rational lattices.
