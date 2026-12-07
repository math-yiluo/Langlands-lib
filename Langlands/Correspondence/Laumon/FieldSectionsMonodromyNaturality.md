# Naturality of the condensed section attached to sections over a separable closure

Let \(K\) be a field with separable closure \(\Omega\), \(q:\operatorname{Spec}\Omega\to
\operatorname{Spec}K\) the induced morphism (`specFieldMap K Ω`), and \(\Lambda\) the condensed
coefficient ring of \(\bar{\mathbb Q}_\ell\) (`Profinite.padicAlgClRingObj ℓ`). For a complex
\(C\) on \(\operatorname{Spec}K\), a lisse sheaf \(G\) on \(\operatorname{Spec}K\) and an
identification \(\varphi:H^{n}(C)\cong G\) of condensed models,
`fieldSectionsMonodromyHom ℓ K Ω C G n φ` of `FieldSectionsMonodromyHom` sends a morphism
\(u:L\pi^{*}(\Lambda[-n])\to Lq^{*}C\) on \(\operatorname{Spec}\Omega\) to an element of the
stalk of \(G\) at the geometric point. That map is natural in the pair \((C,G)\): this is
`fieldSectionsMonodromyHom_comp_map` of the module
`Langlands.Correspondence.Laumon.FieldSectionsMonodromyNatural`, which also proves the naturality
of the steps `schemeSectionsTransport`, `sepClosedSectionsHomology` and
`adicSectionOfCondensedSection` of the construction. This module states the naturality of the
remaining step, `fieldSectionsCondensedSection`.

## Result

- `fieldSectionsCondensedSection_comp_map c f n φ φ' hc u`: let \(c:C\to C'\) be a morphism of
  complexes and \(f:G\to G'\) a morphism of lisse sheaves, with identifications \(\varphi\) and
  \(\varphi'\) such that \(\varphi\circ f=H^{n}(c)\circ\varphi'\) (`hc`, composition written in
  diagrammatic order, as in Lean). Then `fieldSectionsCondensedSection` carries postcomposition
  with \(Lq^{*}(c)\) to postcomposition with the pullback of the condensed module of \(f\).

## Proof

Unfold `fieldSectionsCondensedSection`. The lemmas `schemeSectionsTransport_comp_map` and
`sepClosedSectionsHomology_comp_map` of `FieldSectionsMonodromyNatural` move \(Lq^{*}(c)\)
through the transport and through `sepClosedSectionsHomology`, where it becomes
\(x^{*}H^{n}(c)\). The hypothesis `hc` then replaces \(H^{n}(c)\circ\varphi'\) by
\(\varphi\circ f\).
