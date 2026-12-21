# Generic summands of induced representations of `SO_{2m+2}` inside `O_{2m+2}`

Module: `Langlands.Endoscopy.Classical.TitsEvenSpecialGeneric`, namespace
`Langlands.Endoscopy.ClassicalTits.Even`.

## Setting

As in the module `TitsEvenSpecialTransport`: `special m d` is the identity component
`SO_{2m+2}(F)` of `O_{2m+2}(F)`, and `points m d` is the matrix model of quasi-split
`SO_{2m+2}`. `specialEquiv F m d : special m d ≃ₜ* points m d` is the identity on matrices.
For a flag `s`, `specialTransport_full s` matches `specialParabolic fullParabolicStatement s`
with the standard parabolic `standardParabolic F (stableFlag s)` of the matrix model, and
`specialInd s π` identifies the corresponding normalized inductions. The module
`GenericIntertwining.ParabolicTransport` carries a Weyl lift `w` to `w.transport t t`, an
intertwining operator `R` to `w.transportOperator t t π R` and an extension `A` to
`w.transportExtension t π A`. Its theorem `Lift.selfMap_transport` says that `t.ind π`
carries `w.selfMap π R A` to the self-map formed with these transported data.

## Declarations

- `exists_transport_eq s w'`: every Weyl lift `w'` of
  `specialParabolic fullParabolicStatement s` to itself is `w.transport t t` for the lift `w`
  of the matrix-model parabolic with representative `specialEquiv F m d w'.rep`. The
  condition on `w` follows from the condition on `w'` and the Levi clause of
  `specialTransport_full s`.
- `specialFixesGeneric s w π R A U χ Δ h`. The data are:
  - a Weyl lift `w` of `standardParabolic F (stableFlag s)` to itself;
  - representations `π a` of its Levi, intertwining operators
    `R a : Ind (π a) → Ind (w.act (π a))` and extensions `A a : w.act (π a) ≅ π a`;
  - a subgroup `U` of `points m d` with a character `χ`;
  - splittings `Δ a` of the representations of `special m d` induced from
    `specialParabolic fullParabolicStatement s` of `(π a) ∘ leviEquiv`.

  Suppose the self-maps `w.selfMap (π a) (R a) (A a)` fix every `(U, χ)`-generic summand of
  the splittings `(Δ a).transfer (specialEquiv F m d) (specialInd s (π a))` of the matrix
  model. Then the transported self-maps fix every generic summand of `Δ a` for
  `U.comap (specialEquiv F m d)` and `Tempered.comapCharacter (specialEquiv F m d) U χ`.
  The proof is `Tempered.fixesGeneric_of_transfer` with `Φ a = specialInd s (π a)`. The
  compatibility of the operators is `Lift.selfMap_transport`.

## Mathematical content

The generic-action premise of AGIKMS Appendix D.2 says that the operator paired with `u` acts
by one on the generic constituent of the induced representation. For `SO_{2m+2}` the Library
states it for the matrix model: the conclusion of
`EvenOrthogonal.MatrixModel.GenericActionStatement` is a `Tempered.FixesGeneric` statement for
every splitting, with the Whittaker datum `(unipotent rank disc, whittaker rank disc ψW.complex)`.
Taking `U` and `χ` to be that datum, `specialFixesGeneric` gives the same property for
induction from the parabolic `specialParabolic fullParabolicStatement s` of
`SO_{2m+2} ⊂ O_{2m+2}`. The Whittaker datum there is pulled back along `specialEquiv`, and the
lift, operator and extension are the transported ones. The hypotheses of the matrix-model
statement (multiplicity one of Whittaker functionals, the Jacquet values on `jacquetCell` and
the Whittaker equation of `R`) stay on the matrix model, so no transport of Jacquet cells is
needed. By `exists_transport_eq`, every Weyl lift of `specialParabolic fullParabolicStatement s`
arises this way. The restriction to
`SO_{2m+2}` of representations induced from parabolics of `O_{2m+2}` (Mackey theory) is not
part of this module.

## Provenance

Derived. The source context is AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv 2410.13504v3), Appendix D.2 and Remark D.2.2. The module
combines `TitsEvenSpecialTransport`, `GenericIntertwining.ParabolicTransport` and
`Tempered.FixesGenericTransport`.
