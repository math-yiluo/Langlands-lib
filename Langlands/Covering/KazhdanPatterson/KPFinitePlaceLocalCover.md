# The local factors of the adelic Kazhdan–Patterson cover at finite places

Kazhdan and Patterson form the adelic metaplectic group of
\(\mathrm{GL}_r\) over a global field \(k\) from the local extensions
\(1\to\mu_n(k_v)\to\widetilde G_v\to\mathrm{GL}_r(k_v)\to1\) of their
§0.1, after identifying \(\mu_n(k_v)\) with \(\mu_n(k)\) (§0.2, p. 49).
In the Library both the restricted-product cocycle data
`kpNumberFieldAdelicCocycleData` and the cocycle `steinbergKPCocycle`
of the local theory over a nonarchimedean local field are built from a
supplied homomorphism \(\rho_v\) on the kernel of the Steinberg group,
and at a place \(v\) they present the resulting extension in different
coordinates. The adelic factor at \(v\) is the determinant-twisted
pullback of the Steinberg pushout of \(\rho_v\) after the coboundary
that normalizes it on the chosen level, with values in \(\mu_n(K)\).
The local cocycle is the determinant-twisted pullback of the factor
set of the normalized Bruhat section of the same pushout, with values
in \(\mu_n(K_v)\). This file builds explicit isomorphisms of central
extensions between these two presentations at every finite place
\(v\) of a number field \(K\), for all supplied data. Each lies over
the identity of \(\mathrm{GL}_r(K_v)\) and over the isomorphism
\(\mu_n(K)\to\mu_n(K_v)\) given by the completion embedding. The
specialization to the source cover below uses a placewise condition on
the kernel homomorphism \(\rho_v\) in the convention of Kazhdan and
Patterson, the defect premise described below.

The local cocycle at \(v\) uses the proof that the Steinberg kernel
at \(v\) is central (`hc`) and the kernel homomorphism \(\rho_v\) with
values in \(\mu_n(K)\) (`ρ`), carried to \(\mu_n(K_v)\). The comparison
also uses the adelic levels with the integral levels at the tame
places (`J`, `hJ`) and the splittings of the pushouts over the levels
that lie over the inclusion (`s`, `hs`). These determine its
level-normalized source, the adelic factor at \(v\), and its change of
coordinates. The isomorphisms hold for every such input. They do not
assume that \(\rho_v\) is the Hilbert-symbol pushout, and for an
arbitrary \(\rho_v\) neither cocycle need be the cover of Kazhdan and
Patterson. For trivial \(\rho_v\) the factor set of the Steinberg
pushout is identically \(1\) and the determinant twist is trivial on
\(\mathrm{SL}_r(K_v)\), so both extensions split over
\(\mathrm{SL}_r(K_v)\) and lifts of commuting matrices there commute.
In the source the lifts of \(\mathrm{diag}(a,a^{-1},1)\) and
\(\mathrm{diag}(1,b,b^{-1})\) have commutator the Hilbert symbol
(§0.1, pp. 38–39).

The source cover at \(v\), with its central inclusion of
\(\mu_n(K_v)\), is obtained from the construction in the convention of
Kazhdan and Patterson (namespace `WeilHilbertSymbol`, last section)
when \(\rho_v\) sends each torus defect to the inverse of their
Hilbert symbol at \(v\). This premise at \(v\) is sufficient. It is
not part of the adelic data. The defect lemmas below take it as a
hypothesis `hcoeff` at all places, transport its instance at \(v\) to
the completion, and do not construct kernel homomorphisms satisfying
it. With the arithmetic pairings the same premise gives an
arithmetic-convention variant, which can differ from the source
extension with its prescribed central inclusion; in degree two the two
agree for the same supplied data (last section).

## Change of coefficients

For a central cocycle \(\sigma\) on \(\mathrm{SL}_{r+1}(F)\) with
coefficients in \(A\), a determinant pairing \(H\) and an integer
\(c\), `kpPullbackCocycle σ H c` is
\(\sigma(\iota g,\iota h)\,H(\det g,\det h)^{c+1}\) on
\(\mathrm{GL}_r(F)\), where \(\iota\) is `determinantEmbedding`.
`kpPullbackCocycle_apply_of_map` shows that this value is carried by a
homomorphism \(\varphi:A\to B\) to the value for \(\sigma'\) and
\(H'\) whenever \(\sigma'=\varphi\circ\sigma\) and
\(H'=\varphi\circ H\).

Let `s` be a homomorphic section of the extension of \(\sigma\) over
a subgroup \(J\) of \(\mathrm{SL}_{r+1}(F)\), with
`σ.levelNormalizedCocycle s` the cocycle normalized by the coboundary
of `σ.levelCochain s`. `kpLevelCoefficientMapData` is the morphism
datum from the determinant-twisted pullback of the normalized cocycle
to that of \(\sigma'\), over \(\varphi\) and the identity of
\(\mathrm{GL}_r(F)\). Its cochain is
\(g\mapsto\varphi(\text{levelCochain}(\iota g))\). Its compatibility
is the image under \(\varphi\) of the compatibility of
`kpLevelNormalizationMapData`.

## Level-normalized Steinberg covers

For the Steinberg pushout `steinbergPushoutCocycle hc ρ` with a
coefficient map \(\rho\) into \(A\), and an isomorphism
\(\varphi:A\simeq B\) onto a group \(B\) killed by \(n\), with \(n\)
nonzero in \(F\), `kpSteinbergLevelCoverEquiv` is a group isomorphism
between two extensions. The source is the extension of the
determinant-twisted pullback of the level-normalized pushout, with
pairing \(H\). The target is the extension of
`steinbergKPCocycle hc (φ ∘ ρ) n hn hB H' c`, with \(H'=\varphi\circ H\).
It composes the equivalence of `kpLevelCoefficientMapData` with the
inverse of `steinbergKPCocycle_equiv`, as `kpLevelNormalizedBruhatEquiv`
does without a change of coefficients. The pushout of \(\varphi\circ\rho\)
has the values of the pushout of \(\rho\) carried by \(\varphi\), by
definition. `kpSteinbergLevelCoverEquiv_inl` shows that it sends the
central element \(a\) to \(\varphi(a)\), and
`kpSteinbergLevelCoverEquiv_right` that it lies over the identity of
\(\mathrm{GL}_r(F)\).

`steinbergKernelCharacter_defect_of_map` carries the defect
hypothesis along \(\varphi\). If \(\rho\) sends every Steinberg torus
defect `typeASteinbergDefect α a b` to \(H(a,b)^{-1}\), then
\(\varphi\circ\rho\) sends it to \(H'(a,b)^{-1}\). This is the form
of the hypothesis taken by the local statements on
`steinbergKPCocycle`.

## Finite places of a number field

Let \(K\) be a number field containing a primitive \(n\)-th root of
unity, \(v\) a finite place and \(K_v\) the completion
`(HeightOneSpectrum.adicAbv K v).Completion`, which is
`KTheory.placeCompletion K (.inl v)` by definition. The file makes the
valuation relation `finitePlaceLocalArtinCompletionValuativeRel` and the
certificate `finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField`
local instances on \(K_v\). These are the local-field structures used
by the local Artin map and the Hilbert symbol of \(K_v\).

- `kpFinitePlaceCoefficientEquiv` is the isomorphism
  \(\mu_n(K)\simeq\mu_n(K_v)\) induced by the completion embedding.
  It is `rootsOfUnityEquivOfRingHom`, which uses the primitive root of
  \(K\).
- `kpFinitePlace_natCast_ne_zero` and `kpFinitePlace_rootsOfUnity_pow`
  give the hypotheses of the local cocycle: \(n\neq0\) in \(K_v\), and
  \(\mu_n(K_v)\) is killed by \(n\).
- `kpFinitePlaceArithmeticPairing` is the arithmetic Hilbert
  norm-residue pairing `hilbertNormResiduePairing` of \(K_v\), with
  values in \(\mu_n(K_v)\).
- `kpNumberFieldPlacePairing_finite` shows that
  `kpFinitePlaceCoefficientEquiv` carries the arithmetic place pairing
  `kpNumberFieldPlacePairing` at \(v\) to this pairing.
- `kpFinitePlaceKernelCharacter` is the coefficient map \(\rho_v\) of
  the adelic data at \(v\), followed by `kpFinitePlaceCoefficientEquiv`.
- `kpFinitePlaceLocalCocycle` is `steinbergKPCocycle` over \(K_v\)
  built from the centrality proof at \(v\), this character, the
  arithmetic pairing of \(K_v\) and the same \(c\). Its arguments are
  `hζ`, `v`, `c`, `hc` and `ρ`, and it evaluates `hc` and `ρ` only at
  \(v\).

The comparison `kpFinitePlaceCoverEquiv` takes in addition the levels
with the integral levels at the tame places and the splittings over
the levels with their projection identity (`J`, `hJ`, `s`, `hs`).
Together with `c`, `hc` and `ρ` they form the arguments of
`kpNumberFieldAdelicCocycleData`, whose factor at \(v\) is the source
of the comparison, and the splitting at \(v\) enters its change of
coordinates. Both definitions accept any such inputs.
`kpFinitePlaceCoverEquiv` is
`kpSteinbergLevelCoverEquiv` at the place \(v\). It is an isomorphism
from the extension of the factor
`(kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle (.inl v)`
to the extension of `kpFinitePlaceLocalCocycle`. That factor is, by
definition, the determinant-twisted pullback of the level-normalized
Steinberg pushout at \(v\) with the pairing `kpNumberFieldPlacePairing`.
`kpFinitePlaceCoverEquiv_inl` shows that the isomorphism sends a
central \(\zeta\in\mu_n(K)\) to the central image of \(\zeta\) in
\(\mu_n(K_v)\), and `kpFinitePlaceCoverEquiv_right` that it lies over
the identity of \(\mathrm{GL}_r(K_v)\).
`kpFinitePlaceKernelCharacter_defect` takes as a separate hypothesis
`hcoeff` that every \(\rho_w\) sends each torus defect to the inverse
of `kpNumberFieldPlacePairing` at \(w\), and uses only its instance at
\(w=v\). From that instance the lemma derives the defect hypothesis of
the local theory for `kpFinitePlaceArithmeticPairing`. The adelic data
do not contain this premise, and the lemma does not construct kernel
homomorphisms satisfying it. When \(\rho_v\) satisfies the premise at
\(v\), `kpFinitePlaceLocalCocycle` is the arithmetic-convention
Kazhdan–Patterson construction at \(v\): the cocycle of the local
theory with the arithmetic Hilbert symbol in place of the symbol of
the source, in both the determinant factor and the defect premise.
`kpFinitePlaceCoverEquiv` identifies the factor at \(v\) of the
arithmetic-convention adelic data with it. This variant can differ
from the source extension with its prescribed central inclusion; in
degree two the two agree for the same supplied data (next section).

## The convention of Kazhdan and Patterson

The Hilbert symbol of Kazhdan and Patterson is the inverse of the
arithmetic one; the page of `KPNumberFieldAdelicCover` explains this
from Weil's definition. The namespace `WeilHilbertSymbol` repeats the
construction in that convention:

- `WeilHilbertSymbol.kpFinitePlaceHilbertPairing` is the inverse of
  `kpFinitePlaceArithmeticPairing`.
- `WeilHilbertSymbol.kpNumberFieldPlacePairing_finite` shows that the
  completion embedding carries the source pairing
  `WeilHilbertSymbol.kpNumberFieldPlacePairing` at \(v\) to it.
- `WeilHilbertSymbol.kpFinitePlaceLocalCocycle` is
  `steinbergKPCocycle` over \(K_v\) with this pairing.
- `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` is the isomorphism from
  the factor at \(v\) of
  `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, with the same
  statements `_inl` and `_right`.
- `WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect` derives the
  local defect hypothesis for the inverse pairing from the instance at
  \(v\) of the separate hypothesis `hcoeff` that every \(\rho_w\) sends
  each torus defect to the inverse of the source pairing at \(w\). As
  in the arithmetic convention, `hcoeff` is not part of the adelic
  data, and the constructions accept any kernel homomorphisms.

When \(\rho_v\) sends each torus defect to the inverse of the source
pairing at \(v\), `WeilHilbertSymbol.kpFinitePlaceLocalCocycle` is the
local cover of the source with \(\mu_n(K_v)\) as its central subgroup.
`WeilHilbertSymbol.kpFinitePlaceCoverEquiv` carries \(\mu_n(K)\) to
\(\mu_n(K_v)\) by the completion embedding, so for such data it
realizes at \(v\) the identification of §0.2, p. 49.

In each convention the determinant factor and the defect premise use
the same pairing, on the adelic and on the local side. The
arithmetic-convention construction can differ from the source
extension with its prescribed central inclusion, as the cubic example
below shows. In degree two inversion is the identity on \(\mu_2\), so
the arithmetic symbol and the symbol of the source coincide, as do the
two defect premises, and for the same supplied data the two
constructions are the same extension. In both conventions, under the
respective defect premise,
`steinbergKPCocycle_diagonal` and `torusPairing_apply` (§0.1, p. 39)
give the commutator of lifts of \(\mathrm{diag}(a,a^{-1},1)\) and
\(\mathrm{diag}(1,b,b^{-1})\) in \(\mathrm{GL}_3\) as the value at
\((a,b)\) of the pairing of the construction. For \(n=3\), at the
place of \(\mathbb Q(\zeta_3)\) above \(2\), the arithmetic symbol of
\((2,\zeta_3)\) is \(\zeta_3\), since the arithmetic Frobenius acts on
a ninth root of unity by the fourth power, and the symbol of the
source is \(\zeta_3^{-1}\). So no isomorphism of extensions that is
the identity on \(\mathrm{GL}_3(K_v)\) and on \(\mu_3(K_v)\) relates
the two. Relating the conventions involves inversion on the center
and a corresponding change of the kernel homomorphism; the file
states no such comparison.

The isomorphisms are of abstract groups. The file states nothing
about topologies, and it treats only the finite places.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math.
  IHÉS 59 (1984), §0.1, printed pp. 38–43 (PDF pp. 5–10), for the
  local cover, and §0.2, printed p. 49 (PDF p. 16), for the local
  extensions of the adelic group and the identification of
  \(\mu_n(k_v)\) with \(\mu_n(k)\).
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
- A. Weil, *Basic Number Theory*, 2nd ed., Springer (1973), Chapter
  XIII, §5, Proposition 6, printed p. 260, for the Hilbert symbol
  used by Kazhdan and Patterson.
  [DOI 10.1007/978-3-662-05978-4](https://doi.org/10.1007/978-3-662-05978-4)
