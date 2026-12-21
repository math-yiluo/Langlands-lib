# Self-maps on `SO_{2m+2}` inside `O_{2m+2}`, moved to the matrix model

Module: `Langlands.Endoscopy.Classical.TitsEvenSpecialPullback`. The general declarations are in
the namespace `Langlands.Endoscopy.GenericIntertwining`, the orthogonal ones in
`Langlands.Endoscopy.ClassicalTits.Even`.

## Setting

As in the module `TitsEvenSpecialGeneric`: `special m d` is the identity component
`SO_{2m+2}(F)` of `O_{2m+2}(F)`, `points m d` is the matrix model of quasi-split `SO_{2m+2}`, and
`specialEquiv F m d : special m d ≃ₜ* points m d` is the identity on matrices. For a flag `s`,
`specialTransport_full s` carries `specialParabolic fullParabolicStatement s` onto the standard
parabolic `standardParabolic F (stableFlag s)` of the matrix model.

The theorem `specialFixesGeneric` of `TitsEvenSpecialGeneric` takes a Weyl lift, intertwining
operators and extensions on the matrix model, and concludes for the data transported to
`special m d`. This module goes the other way. It takes these data on `special m d`, moves them
to the matrix model along `(specialEquiv F m d).symm`, and concludes for the original data.

## Declarations

General declarations, for topological groups `G` and `H` in one universe:

- `Parabolic.Transport.symm t`: a transport `t` of `D'` onto `D` along `e : H ≃ₜ* G` gives a
  transport of `D` onto `D'` along `e.symm`.
- `cancelEquiv e ρ`: the identity of the underlying space, as an equivalence of
  `(ρ ∘ e.symm) ∘ e` with `ρ`. `cancelEquiv_apply` records that it is the identity.
- `pullbackEquiv_symm_apply`: the inverse of `pullbackEquiv f A` acts as the inverse of `A`.
- `Lift.selfMap_transport_symm w t π R A z`, for nonarchimedean locally compact `G` and `H`:
  `w.selfMap π R A ((t.ind π).symm z)` equals `(t.ind π).symm` applied to the self-map of `z`
  formed with `w.transport t t`, `w.transportOperator t t π R` and `w.transportExtension t π A`.
  It is `Lift.selfMap_transport` applied to `(t.ind π).symm z`.
- `Parabolic.Transport.pullback t π`, for `e : G ≃ₜ* H` and a transport `t` of `D'` onto `D`
  along `e.symm`: the equivalence of `(D'.ind (π ∘ t.leviEquiv)) ∘ e` with `D.ind π`. It is the
  inverse of `pullbackEquiv e (t.ind π)` followed by `cancelEquiv e`. By `pullback_apply` it
  acts as `(t.ind π).symm`.
- `Lift.fixesGeneric_of_transport_symm t w σ T B U χ Δ h`, with `e`, `t` as for `pullback`. The
  data are:
  - a Weyl lift `w` of `D` to itself;
  - representations `σ a` of the Levi of `D`, intertwining operators
    `T a : Ind (σ a) → Ind (w.act (σ a))` and extensions `B a : w.act (σ a) ≅ σ a`;
  - a subgroup `U` of `H` with a character `χ`;
  - splittings `Δ a` of `D.ind (σ a)`.

  Suppose the self-maps formed with `w.transport t t`, `w.transportOperator t t (σ a) (T a)`
  and `w.transportExtension t (σ a) (B a)` fix every `(U, χ)`-generic summand of the
  splittings `(Δ a).transfer e (t.pullback (σ a))`. Then the self-maps
  `w.selfMap (σ a) (T a) (B a)` fix every generic summand of `Δ a` for `U.comap e` and
  `Tempered.comapCharacter e U χ`. The proof is `Tempered.fixesGeneric_of_transfer e` with
  `Φ a = t.pullback (σ a)`. The compatibility of the operators is
  `Lift.selfMap_transport_symm`.

Orthogonal declarations:

- `specialTransport_symm s`: `(specialTransport_full s).symm`, the transport of
  `standardParabolic F (stableFlag s)` onto `specialParabolic fullParabolicStatement s` along
  `(specialEquiv F m d).symm`.
- `specialFixesGeneric_of_special s u σ T B U χ Δ h`: the instance of
  `Lift.fixesGeneric_of_transport_symm` with `e = specialEquiv F m d` and
  `t = specialTransport_symm s`. Here `u` is a Weyl lift of
  `specialParabolic fullParabolicStatement s` to itself, `σ a`, `T a`, `B a` are given on
  `special m d`, `U` is a subgroup of `points m d` and `Δ a` are splittings of the
  representations of `special m d` induced from `σ a`. The hypothesis concerns the self-maps
  of the transported data on the matrix model, and the splittings transferred along
  `(specialTransport_symm s).pullback (σ a)`. The conclusion is that the self-maps
  `u.selfMap (σ a) (T a) (B a)` fix every generic summand of `Δ a` for
  `U.comap (specialEquiv F m d)` and `Tempered.comapCharacter (specialEquiv F m d) U χ`.

The orthogonal theorem is deduced from the general one and is not proved on the concrete groups
directly. A direct proof on `special m d` and `points m d` exceeds Lean's default heartbeat
limit during elaboration, and the instance of the general theorem elaborates quickly.

## Mathematical content

The generic-action premise of AGIKMS Appendix D.2 asks that the operator paired with a Weyl
element act by one on the generic constituent of the induced representation. For `SO_{2m+2}` the
Library states it for the matrix model, as a `Tempered.FixesGeneric` statement. Remark D.2.2
passes between `O_{2m+2}` and its identity component `SO_{2m+2}`. Data obtained there, for
example by restricting to `SO_{2m+2}` representations induced from parabolics of `O_{2m+2}`, are
given on `special m d`, not on the matrix model. `specialFixesGeneric_of_special` reduces the
generic-action property for such data to the same property for their transports to the matrix
model, where the matrix-model statement applies. The restriction from `O_{2m+2}` to `SO_{2m+2}`
(Mackey theory) itself is not part of this module.

## Provenance

Derived. The source context is AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups* (arXiv 2410.13504v3), Appendix D.2 and Remark D.2.2. The module combines
`GenericIntertwining.ParabolicTransport`, `Tempered.FixesGenericTransport`,
`TitsEvenSpecialTransport` and `TitsEvenSpecialGeneric`.
