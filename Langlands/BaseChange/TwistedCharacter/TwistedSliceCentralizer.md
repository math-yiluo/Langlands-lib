# Twisted centralizers at points of a semisimple slice

Let `E / K` be a finite extension with an automorphism `σ`, `δ ∈ GL_n(E)`, and let the twisted
adjoint `α(X) = δ σ(X) δ⁻¹` of `M_n(E)` be semisimple, with fixed algebra `S`. For units `u ∈ Sˣ`
near `1`, the twisted centralizer of `u δ` (the `g` with `g⁻¹ u δ σ(g) = u δ`) is controlled by the
ordinary centralizer of `u - 1` in `Sˣ`.

## Main theorems

- `mem_adjointFixedAlgebra_iff`: a unit lies in the fixed algebra exactly when `α` fixes it.
- `twistedCentralizer_slice_eq_map`: the twisted centralizer of `u δ` is the image of the
  centralizer of `u - 1` in `Sˣ`, provided every intertwiner of `u` with itself through `α` is
  fixed by `α`.
- `exists_twistedSliceCentralizer` (**slice centralizers**): there is an open neighbourhood `V` of
  `0` in `S` such that for every `u ∈ Sˣ` with `u - 1 ∈ V`, the twisted centralizer of `u δ` is the
  image of the centralizer of `u - 1` in `Sˣ`.
- `exists_twistedSliceCommutant` (**slice commutants**): there is an open neighbourhood `V` of `0`
  in `S` such that for every `u ∈ Sˣ` with `u - 1 ∈ V`, every matrix `r` with
  `r (u δ) = (u δ) σ(r)` lies in `S` and commutes with `u`.

## Proofs

`g` lies in the twisted centralizer of `u δ` if and only if `g⁻¹ u α(g) = u`. If such `g` is fixed
by `α`, this says that `g` commutes with `u`, hence with `u - 1`. The Library's semisimple slice
neighbourhood (`exists_twistedSliceNeighborhood`, module `TwistedSliceNeighborhood`) gives an open
`V ∋ 0` on which every intertwiner of `u` with itself through `α` is fixed by `α`, which proves
both existence statements.

## Origin

Harish-Chandra's semisimple descent, in the twisted form used in base change: near a semisimple
element, the twisted centralizers of points of the slice lie in the centralizer of the element
(J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter 1, §§1–3).
