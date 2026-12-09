# Parameter smoothness of the Levi coefficients of an orbit section

For a product-induced coefficient section `v` of `Ind_{P×P}^{G×G}(σ ⊗ σ̌)`
(normalized induction, `P = M U`), the value `v(g)` at a point `g` of `G × G`
is a tensor in `σ ⊗ σ̌`, and its matrix coefficient on the Levi `M` is the
function `m ↦ ⟨σ(m) v(g)⟩`. These Levi coefficients are the functions on the
Levi that appear in the constant terms of wave packets in Waldspurger,
*La formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*,
DOI 10.1017/S1474748003000082, VI.4.1 (printed p. 306), VII.1.2 (printed
p. 315) and VII.2.1 (printed pp. 317–318). Registered source: `waldspurger-2003-plancherel`,
SHA256 `4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

The module proves that, for a smooth orbit section in the sense of VI.1
(printed pp. 295–296) and fixed `g` and `m`, this Levi coefficient is a smooth
function of the finite-torus parameter of the unramified orbit, and that it is
continuous on the actual discrete-series orbit. This is the Levi-coefficient
analogue of the parameter smoothness of Lemma VI.2.1(i) (printed p. 296), which
`ProductInducedOrbitCoefficientSmoothness` proves for the induced coefficient
itself. The proof is internal: it reduces the Levi coefficient to a fixed
linear functional of a translated compact restriction, as described below.

## Setting

The group and subgroup premises are those of
`ProductInducedOrbitCoefficientSmoothness`: a locally compact, nonarchimedean,
second countable `G`; an actual semidirect decomposition `P = M U` with
closed `U`; for the compact picture a compact open subgroup `K`, closed `P`,
continuity of the norm characters and of the Levi projection and the
factorization `G = P K`. The inducing object is an irreducible admissible
complex representation of `M`, with no topology on its carrier. Group,
character-index, carrier and finite parameter-index universes are
independent. The orbit statements use a central subgroup `C` of `M`, a Haar
measure on `M ⧸ C` and square-integrability of the inducing object modulo `C`;
the finite-torus coordinates `e` satisfy `HasLaurentUnitaryCoordinates`, and
the continuity theorem also assumes that `e` is continuous.

## Contractions

`coefficientTensorMap_one` states that the coefficient of a tensor
`t ∈ σ ⊗ σ̌` at the identity is its contraction `c(t)`, the linear map induced
by the pairing of `σ` with its smooth dual. `coefficientTensorMap_eq_contraction`
then reads the coefficient at `g` as the contraction of the tensor translated
by `(g, 1)`.

## Levi coefficients as translated contractions

`productInducedLeviCoefficient h hU A v g m` is the coefficient on `M`, at `m`,
of the tensor `v(g)`. `contraction_eval_levi_mul` proves
`c(v((m, 1) g)) = δ_P^{1/2}(m) ⟨σ(m) v(g)⟩`: the section is left
`(P × P)`-equivariant, and the Library lemma
`CompactInduction.contraction_inducing` computes the contraction of the
inducing action of `(m, 1)`, with the half modulus `δ_P^{1/2}` given by
`HaarModulus.closedHalfCharacter`. `productInducedLeviCoefficient_eq` is the
inverted form `⟨σ(m) v(g)⟩ = δ_P^{-1/2}(m) c(v((m, 1) g))`.

## A fixed functional on the compact picture

`productInducedCompactContraction h K A` is the linear functional
`F ↦ c(F(1, 1))` on the compact picture of the untwisted induced space.
`productInducedCompactContraction_twist` shows that, for an unramified twist
`σ_χ` and a section `F` of the twisted induced space, this functional applied
to the compact restriction `productInducedCompactEquiv … χ A F` equals the
contraction for `σ_χ` of `F(1, 1)`. The proof evaluates the compact
restriction at the identity (`productInducedCompactEquiv_eval`) and uses the
pairing identity `productCompactTwistTensorEquiv_pairing`, which says that
removing the vector and smooth-dual twists preserves the contraction.

## Smoothness in the torus parameter

`productInducedLeviCoefficient_parameter_eq` combines the two previous steps.
At a torus parameter `z`, the Levi coefficient of a smooth orbit section `q`
at `(g, m)` equals `δ_P^{-1/2}(m)` times the fixed functional
`productInducedCompactContraction` applied, at the parameter `z`, to the
family restriction of the section translated by `(m, 1) g` under the
representation `productInducedSmoothOrbitRepresentation`.

The translated section is again a smooth orbit section, so its family
restriction is a finite scalar-smooth family, and a fixed linear map preserves
this (`mem_finiteSmoothFamilies_linearMap`). A private lemma turns a
complex-valued finite scalar-smooth family into a smooth torus function by its
finite expansion. Multiplying by the constant `δ_P^{-1/2}(m)` gives
`isSmoothFiniteTorusFunction_productInducedLeviCoefficient`.

## The orbit Levi coefficient

`productInducedLeviCoefficient_transport` shows that the Levi coefficient is
unchanged when a section is transported along an equivalence of inducing
objects.

`unitaryOrbitLeviCoefficient` is the Levi coefficient of an orbit section at a
point of the actual discrete-series orbit, read at a representative chosen by
`unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective`. For a coherent
section, `unitaryOrbitLeviCoefficient_representative` proves that it equals
the Levi coefficient at any representative of the orbit point: two
representatives of one orbit point are isomorphic, coherence identifies the
two section values along the isomorphism, and the transport lemma applies.
So the choice of representative does not matter.

`isSmoothFiniteTorusFunction_unitaryOrbitLeviCoefficient` pulls the orbit Levi
coefficient back to the torus coordinates and identifies it with the
parameter Levi coefficient, which is smooth.
`continuous_unitaryOrbitLeviCoefficient` proves continuity on the orbit:
the torus pullback is continuous, composing with the continuous coordinate
map `e` gives continuity on the unitary unramified characters, and
`discreteSeriesOrbitMap` is an open quotient map, so continuity descends to
the orbit.

## Scope

The module proves parameter smoothness and orbit continuity of the Levi
coefficients at fixed `g` and `m`. It proves no integrability over the
centre, constant-term formula, Fourier transform or inversion.
