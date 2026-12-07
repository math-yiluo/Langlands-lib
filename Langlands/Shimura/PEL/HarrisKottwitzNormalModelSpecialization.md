# Specialization of the trace of a normal inclusion

The Lefschetz number in Kottwitz (1992), §5, pp. 661–662, is computed using
the correspondence on the special fibre. This module treats the trace of a
normal level inclusion, one part of the correspondence. It specializes the
stage trace using the reverse coefficient map already constructed on a
smooth proper model.

Work in the Harris CM tower for the usual PEL data and signature charts.
The assumptions on the tower are the tensor comparison and its unit,
associativity and symmetry compatibilities, the Picard-zero and
polarization base-change statements, duality naturality, finite Weil
transition compatibility, the rational profinite integer adele comparison,
finite étaleness of torsion, and CM level representability. The algebra is
finite over \(\mathbf Q\). The coefficients are those of a finite-dimensional
algebraic representation over a number field \(K\), formed at a finite
coefficient place \(\ell\) of \(\mathbf Q\). The coefficient system uses
existence and geometry of the relative dual scheme and geometric coarse
rigidity at each small level.

Fix a finite place \(v\) of the CM field, an inclusion \(V \le U\) with \(V\)
normal in \(U\), and coefficient models \(M_U\) and \(M_V\) over the trait at
\(v\). Let \(\Psi \colon M_V \to M_U\) be a morphism over the trait which
extends the inclusion of the generic fibres. For each \(\gamma \in U/V\),
suppose \(\phi_\gamma\) extends the deck transformation indexed by
\(\gamma\). The generic compatibility is expressed on representatives in
\(U\) using `smallCMNormalInverseArrow`.

## Deck transformations over the inclusion

`cmHarrisModelNormal_deck_over` proves \(\Psi \circ \phi_\gamma = \Psi\)
when \(\phi_\gamma\) lies over the trait. The generic fibre is dense in the
smooth reduced model \(M_V\), and \(M_U\) is separated over the trait. On
the generic fibre the equality is the equation expressing that a deck
transformation lies over the inclusion. The proof uses
`cmHarrisModelNormal_deck_generic` followed by
`ext_of_isDominant_of_isSeparated`.

## Special-fibre trace and comparison

Assume now that \(\Psi\) is finite étale, that the quotient \(U/V\) is
equipped with a finite enumeration, and that each \(\phi_\gamma\) lies
over \(\Psi\). Fix a scale \(e\) satisfying `CMHarrisLatticeScaled` for
the level inclusion, a torsion stage \(k\), and a cohomological degree
\(d\). `cmHarrisSpecialNormalModelStageTrace` is the trace from the
degree-\(d\) cohomology of the geometric special fibre of \(M_V\) to that
of \(M_U\), using the inverse images of their stage-\(k\) coefficient
sheaves. It applies `cmHarrisSpecialNormalStageTrace` to
`cmHarrisModelReverseMap` at stage \(k\), the lift of the generic reverse
coefficient map.

With the derived categories for the geometric generic coefficient
sheaves and coefficient modules, specialization identifies the generic
and special stage cohomology. The theorem
`cmHarrisNormalModelStageTrace_specialization` proves that these
isomorphisms intertwine the generic and special stage traces after both
maps are multiplied by \(|U/V|\). The proof applies
`cmHarrisNormalStageTrace_specialization` and supplies its required
generic-fibre compatibility using `cmHarrisModelReverseMap_geometric`.

Robert E. Kottwitz, *On the \(\lambda\)-adic representations associated
to some simple Shimura varieties*, Invent. Math. 108 (1992), §5,
pp. 661–662.
