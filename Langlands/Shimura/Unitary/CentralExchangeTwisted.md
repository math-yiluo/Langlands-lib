# Twisted centralizers through a central exchange splitting

This module provides the algebra needed to treat twisted centralizers, such as the Frobenius
twisted centralizers of base change, as unit groups of algebras. It complements
`CentralExchangeCayley`, which does this for ordinary centralizers.

## Twisted centralizer subalgebras

Let `C` be an algebra over a commutative ring `R`, `Φ : C ≃ₐ[R] C` an algebra automorphism and
`u ∈ C`.

- `twistedCentralizerSubalgebra Φ u` is the subalgebra `{v | u Φ(v) = v u}`
  (`mem_twistedCentralizerSubalgebra`). It is closed under products because
  `u Φ(ab) = (u Φ a) Φ b = a u Φ b = a b u`, and it contains the scalars because `Φ` fixes them.
- `twistedCentralizerUnitsEquiv Φ u`: for a unit `u`, the units of this subalgebra are the
  twisted centralizer `twistedCentralizer (Units.map Φ) u = {g | g⁻¹ u Φ(g) = u}` of `u` in the
  unit group (in `TwistedOrbital`). The inverse of an element of the twisted centralizer lies
  in the subalgebra: from `u Φ g = g u`, one gets
  `u Φ(g⁻¹) = g⁻¹ (g u) Φ(g⁻¹) = g⁻¹ u Φ(g) Φ(g⁻¹) = g⁻¹ u`.
  `twistedCentralizerUnitsEquiv_val` gives its values.
- `twistedCentralizerMulEquiv Ψ θG θH hθ δ`: a group isomorphism `Ψ` with
  `Ψ ∘ θG = θH ∘ Ψ` maps `twistedCentralizer θG δ` onto `twistedCentralizer θH (Ψ δ)`.

## Twisted commutation through a splitting

Let `P : CentralExchangeSplitting τ Q` be a central exchange splitting of an involution `τ` of an
algebra `B` over a field `S` (in `CentralExchangeSplitting`). Let `π` be its projection, and
assume that `π` maps scalars to scalars (`hπ`).

`twistedCommute_iff_projection`: let `ψB : B ≃+* B` and `ψQ : Q ≃+* Q` be ring automorphisms
with `π ∘ ψB = ψQ ∘ π` and `τ ∘ ψB = ψB ∘ τ`. Let `x` be a similitude and `(Z, t)` a tangent
vector (`Z + τ Z = t`) with `ψQ t = t`. Then `x ψB(Z) = Z x` holds exactly when
`π x ψQ(π Z) = π Z π x`.

The forward direction applies `π`. For the converse, compare both sides under `π` and under
`π ∘ τ` (`eq_of_projection_eq`). Under `π ∘ τ` the two sides become `ψQ(t - π Z) π(τ x)` and
`π(τ x)(t - π Z)`. Here `π(τ Z) = t - π Z` (`projection_involution_of_tangent`) and
`π(τ x) = ν (π x)⁻¹`, where `ν` is the multiplier. The hypothesis gives
`ψQ(π Z) (π x)⁻¹ = (π x)⁻¹ π Z`, and `t` is central and fixed by `ψQ`.

This is the twisted analogue of `commute_iff_projection`, the case `ψB = id`, `ψQ = id`.

## Origin

In unramified base change, the twisted centralizer of `δ ∈ G(L)` for the Frobenius `φ` is
`{g | g⁻¹ δ φ(g) = δ}`. Over a split prime, `G(L)` splits as `GL(Q) × GL_1` and the Frobenius
acts on the coefficients. The module makes the resulting description of the twisted
centralizer as the unit group of `{v | δ̂ Φ(v) = v δ̂}` available. It is used to compare centralizer
Haar measures normalized by one tangent volume, for the singular orbital identity at the split
unramified charts (Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter 1).
