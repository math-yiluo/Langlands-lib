# Equivariant transports of fixed cosets and their orbit mass sums

An `ActionTransport P X Q Y` consists of a bijection `e : X ≃ Y` and a group
isomorphism `f : P ≃* Q` such that `e (p • x) = f p • e x`. Transports compose
(`trans`) and invert (`symm`). `hom` is the underlying function of `f`, whose
instance arguments are found by unification. `ActionTransport.orbitMassSum_eq`
restates `orbitMassSum_congr`: orbit mass sums agree along a transport whose
group isomorphism carries one measure to the other. The orbital integrals of the
elementary functions are compared through a composite of such transports.

The module builds the following transports of saturated or fixed cosets.

- `saturatedConjTransport`: left translation by `g` carries the saturated
  cosets of the twisted conjugate `g⁻¹ δ θ(g)` to those of `δ`. On the twisted
  centralizers it acts by conjugation by `g` (`twistedCentralizerConj`).
- `fixedCosetsMulEquivTransport`: a group isomorphism `φ` intertwining the twists
  `θ` and `θ'`, carrying `δ` to `δ'` and the subgroup `K` onto `K'`, maps the
  twisted centralizers (`twistedCentralizerMulEquiv`), the left coset spaces
  (`quotientMulEquiv`) and hence the fixed cosets.
- `leviTransport`: Labesse's descent. It packages `leviCentralizerEquiv` and
  `leviCosetEquiv` of `SaturatedOrbitMass` as a transport from the twisted fixed
  cosets of `m₀` in the Levi `M` to the saturated cosets of `m₀ t` for the
  elementary set.
- `KottwitzLevel.exists_actionTransport`: Kottwitz's fixed-point correspondence
  `fixedPointTransport_of_corresponds` gives, for elements `γ` and `δ` that
  correspond through a witness `c`, a transport from the fixed cosets of the
  ordinary centralizer of `γ` to the twisted cosets of `δ`. On centralizers it
  is conjugation by `c` in the ambient group.

R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio
Math. **60** (1986), §1, printed p. 241, the action on the coset set and the
isomorphism of centralizers. `kottwitz-1986-base-change-unit-elements`, SHA-256
`c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`.
J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement
de base stable*, Duke Math. J. **61** (1990), §2, printed pp. 521–522, proof of
Proposition 3. `labesse-1990-fonctions-elementaires`, SHA-256
`ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
