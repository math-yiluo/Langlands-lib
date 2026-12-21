# Weyl lifts of `SO_{2m+2}` inside `O_{2m+2}` and of its matrix model

Module: `Langlands.Endoscopy.Classical.TitsEvenLiftRoundTrip`. The general declarations are in
the namespace `Langlands.Endoscopy.GenericIntertwining.Lift`, the orthogonal ones in
`Langlands.Endoscopy.ClassicalTits.Even`.

## Setting

A Weyl lift `w : Lift D E` of decompositions `D`, `E` of a group `G` is a representative
`w.rep : G` with `g ∈ D.M ↔ w.rep * g * w.rep⁻¹ ∈ E.M`; its Levi isomorphism `w.levi` is
conjugation by `w.rep`. For an isomorphism `e : H ≃ₜ* G` and transports `t : D'.Transport e D`,
`s : E'.Transport e E`, the module `GenericIntertwining.ParabolicTransport` defines the lift
`w.transport t s : Lift D' E'` with representative `e.symm w.rep`, and the module
`TitsEvenSpecialPullback` defines the reverse transports `t.symm`, `s.symm` along `e.symm`.

As in the module `TitsEvenSpecialGeneric`: `special m d` is the identity component
`SO_{2m+2}(F)` of `O_{2m+2}(F)`, `points m d` is the matrix model of quasi-split `SO_{2m+2}`, and
`specialEquiv F m d : special m d ≃ₜ* points m d` is the identity on matrices. For a flag `s`,
`specialTransport_full s` carries `specialParabolic fullParabolicStatement s` onto the standard
parabolic `standardParabolic F (stableFlag s)` of the matrix model along `specialEquiv F m d`,
and `specialTransport_symm s` is its reverse, along `(specialEquiv F m d).symm`.

## Declarations

General declarations, for topological groups `G` and `H` in one universe:

- `Lift.ext_rep`: two Weyl lifts with the same representative are equal.
- `Lift.transport_transport_symm w t s`: `(w.transport t s).transport t.symm s.symm = w`.
- `Lift.transport_symm_transport w t s`, for `w : Lift D' E'`:
  `(w.transport t.symm s.symm).transport t s = w`.
- `Lift.transportEquiv t s : Lift D E ≃ Lift D' E'`, the bijection `w ↦ w.transport t s` with
  inverse `w ↦ w.transport t.symm s.symm`; `transportEquiv_apply` and
  `transportEquiv_symm_apply` record both maps.
- `Lift.transport_eq_iff w w' t s`: `w.transport t s = w' ↔ w = w'.transport t.symm s.symm`.

For nonarchimedean `G` and `H`:

- `Lift.levi_transport w t s`: `(w.transport t s).levi` is the composite of `t.leviEquiv`,
  `w.levi` and `s.leviEquiv.symm`.
- `Lift.levi_transport_iterate w t z x`, for `w : Lift D D`: `t.leviEquiv` carries the `z`-th
  iterate of `(w.transport t t).levi` at `x` to the `z`-th iterate of `w.levi` at
  `t.leviEquiv x`.
- `Lift.levi_transport_periodic_iff w t z`: the `z`-th iterate of `(w.transport t t).levi` is
  the identity if and only if the `z`-th iterate of `w.levi` is.
- `Lift.coordinates_transport w t α θ h x i`: let `α : D.M ≃ₜ* (∀ i, Q i)` be Levi coordinates
  and `θ i` automorphisms of the factors with `α (w.levi x) i = θ i (α x i)` for all `x`, `i`.
  Then in the coordinates `t.leviEquiv.trans α` of the Levi of `D'`, the lift
  `w.transport t t` acts in the same way:
  `(t.leviEquiv.trans α) ((w.transport t t).levi x) i = θ i ((t.leviEquiv.trans α) x i)`.

The last two are the forms of the hypotheses on the lift in
`EvenOrthogonal.MatrixModel.GenericActionStatement`: coordinatewise action on the Levi
coordinates, and a period of the Levi isomorphism.

Orthogonal declarations, for a flag `s`:

- `specialLiftEquiv s`: the bijection `Lift.transportEquiv (specialTransport_full s)
  (specialTransport_full s)` from the Weyl lifts of `standardParabolic F (stableFlag s)` to
  itself to those of `specialParabolic fullParabolicStatement s` to itself.
  `specialLiftEquiv_apply` and `specialLiftEquiv_symm_apply` identify the two maps with
  transport along `specialTransport_full s` and along `specialTransport_symm s`.
- `transport_symm_rep s u`: the representative of
  `u.transport (specialTransport_symm s) (specialTransport_symm s)` is
  `specialEquiv F m d u.rep`, the same matrix as `u.rep`.
- `transport_full_transport_symm s w`: a matrix-model lift moved to `special m d` along
  `specialTransport_full s` and back along `specialTransport_symm s` is `w`.
- `transport_symm_transport_full s u`: a lift on `special m d` moved to the matrix model and back
  is `u`.
- `transport_symm_eq_iff s u w`: `u.transport (specialTransport_symm s) (specialTransport_symm s)
  = w` if and only if `w.transport (specialTransport_full s) (specialTransport_full s) = u`.

## Mathematical content

The theorem `specialFixesGeneric_of_special` of `TitsEvenSpecialPullback` reduces the
generic-action property for data given on `special m d` with a Weyl lift `u` to the same
property on the matrix model for the moved lift
`u.transport (specialTransport_symm s) (specialTransport_symm s)`. This module identifies that
lift. It is the matrix-model lift with the same representative matrix, and it is the unique
matrix-model lift whose transport to `special m d` is `u`. In particular, if `u` is itself the
transport of a matrix-model lift `w`, the moved lift is `w`. Its Levi isomorphism is that of `u`
conjugated by the Levi isomorphism of the transport, so coordinatewise action on Levi
coordinates and periodicity pass from `u` to the moved lift.

The proofs compare representatives: a Weyl lift is determined by its representative, and the
representatives of the two composite transports are `e (e.symm w.rep)` and
`e.symm (e w.rep)`. The Levi statements follow from `Lift.transport_levi` of
`GenericIntertwining.ParabolicTransport`, by induction on `z` for the iterates.

## Provenance

Derived. The source context is AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups* (arXiv 2410.13504v3), Appendix D.2 and Remark D.2.2, which pass between
`O_{2m+2}` and its identity component `SO_{2m+2}`. The module builds on
`GenericIntertwining.ParabolicTransport`, `TitsEvenSpecialTransport` and
`TitsEvenSpecialPullback`.
