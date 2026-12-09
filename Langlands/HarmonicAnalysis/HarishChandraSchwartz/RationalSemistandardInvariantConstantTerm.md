# Weyl comparison terms of an invariant family as orbit Levi coefficients

In the proof of Proposition VII.2.1 of Waldspurger, *La formule de Plancherel
pour les groupes p-adiques (d'après Harish-Chandra)*, DOI
10.1017/S1474748003000082 (printed pp. 317–318), the constant term of the wave
packet of a family `f` is computed by VI.4.1(ii) (printed p. 306). The result
is a sum over Weyl elements `w`, each term an integral over the orbit `O` of
the index `t` of the comparison coefficients `c(w, ω)` of `f(ω)`. When `f`
satisfies the invariance condition of VI.3, the comparison of `f(ω)` along `w`
is the value `f(w ω)` at the conjugate orbit point. A change of variables
`ω ↦ w ω` then turns each term into an integral, over the conjugate orbit
`w O`, of ordinary Levi coefficients of `f`. This module proves that step for
the actual semistandard families of the Library. Registered source:
`waldspurger-2003-plancherel`, SHA256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

## The orbit Levi coefficient of an index

For a full index `t` (a semistandard spectral index together with a unitary
discrete-series orbit of its Levi), a smooth section `v` of
`rationalSemistandardThetaComponentSpace` at `t` and an orbit point `ω`,
`orbitLeviCoefficient a ha mu d t v ω g m` is the Levi coefficient
`unitaryOrbitLeviCoefficient` of the module `ProductInducedOrbitLeviCoefficient`
of the section `v.val`. It is read at the base representative of `t` and the
split centre of the chosen Levi model, at `g ∈ G(F) × G(F)` and `m ∈ M(F)`.

`orbitLeviCoefficient_representative`: at the orbit point of an actual
representative `A`, the orbit Levi coefficient is the ordinary Levi
coefficient `leviCoefficientAt A (v A) g m`. This is
`unitaryOrbitLeviCoefficient_representative`, applied to the coherence of the
smooth section `v`.

## Comparison terms of related sections

Fix the comparison data `C` (`WeylSectionComparisonData`), a compact Weyl lift
`n : C.Lift t q` from `t` to a parabolic index `q`, and the target index `t_n`
(`C.target t q n`). Let `v` be a smooth section at `t` and `w` a smooth section
at `t_n` such that

`w(C.representative t q n A) = C.fiberComparison t q n A (v A)`

for every representative `A` of `t`.

`constantTermWeylOrbit_eq_orbitLeviCoefficient`: for every orbit point `ω` of
`t`, the comparison term `constantTermWeylOrbit C n v ω g m` of the module
`RationalSemistandardWavePacketConstantTerm` equals
`orbitLeviCoefficient` of `w` at `t_n` and the transported point
`orbitPointComparison t C q n ω`. Write `ω` as the orbit point of a
representative `A`. Then the left side is `constantTermWeylFiber C n v A g m`
(`constantTermWeylOrbit_representative`), and the transported point is the
orbit point of `C.representative t q n A`
(`orbitPointComparison_representative`). The comparison term is the Levi
coefficient of the comparison of `v A` at the conjugate representative. By the
hypothesis on `w`, that is the Levi coefficient of
`w(C.representative t q n A)`. By `orbitLeviCoefficient_representative`, this
is the right side.

`constantTermWeylOrbit_component_of_isWeylInvariant`: if a smooth family `f`
satisfies `IsWeylInvariant C`, the hypothesis holds for `v` the component of
`f` at `t` and `w` the component of `f` at `t_n`. So the comparison terms of
`f` at `t` are the orbit Levi coefficients of `f` at `t_n`, read at the
transported points.

## Change of variables

`integral_constantTermWeylOrbit_eq`. Assume the hypothesis on `v` and `w`
above, and the finite-index hypothesis `hindex` that defines the orbit measures
`componentOrbitMeasure`. Then, for all `g` and `m`:

- `ω ↦ constantTermWeylOrbit C n v ω g m` is integrable for the orbit measure
  of `t` if and only if `ω' ↦ orbitLeviCoefficient a ha mu d t_n w ω' g m` is
  integrable for the orbit measure of `t_n`;
- the two integrals are equal.

The orbit map `orbitPointComparison t C q n` is a homeomorphism, hence a
measurable embedding. It carries the orbit measure of `t` to that of `t_n`
(`orbitPointComparison_measurePreserving`). By the previous identity, the
first function is the second composed with the orbit map. Both claims are
`MeasurePreserving.integrable_comp_emb` and `MeasurePreserving.integral_comp`.

## Scope

The module proves the identification of the comparison terms and the change
of variables on one orbit for one compact Weyl lift. It does not prove the
constant-term formula VI.4.1(ii), the Fourier inversion over the split centre,
or the Fourier transform of a wave packet.
