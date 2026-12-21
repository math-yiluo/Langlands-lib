# Restricted symmetric tests on the automorphic quotient

Arthur, *The Endoscopic Classification of Representations*, §1.5, pp. 45–46,
Theorem 1.5.2 and (1.5.3)–(1.5.5), uses the restricted Hecke action with
the prescribed local symmetries. For the unitary case see Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary Groups*,
arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2 and (2.5.1)–(2.5.8).
`AllowedTest` is a derived choice of a common family for this action and
the estimates for the discrete trace. The definition makes no identification
of this family with an entire Hecke algebra.

Let \(G\) be affine and locally of finite type over the number field \(F\),
with a smooth structure of relative dimension \(d\). Fix Hecke data \(D\),
placewise symmetries \(\sigma\), open finite-place subgroups \(L_p\), and
a finite set \(V\) of finite places. An `AllowedTest` belongs to both
`D.atLevel L V` and `D.symmetric σ`. Thus it satisfies the smoothness,
support modulo the central subgroup, central character and bound conditions
of `D.space`, left and twisted right invariance outside \(V\), and invariance
under each individual prescribed symmetry. For the ordinary action one
uses the identity twist. A trivial symmetry at a place imposes no further
condition there.

In addition the function must be a finite complex linear combination of
members of `tensors`. Each is Haar integrable on \(G(\mathbb A_F)\) and has
the form

\[
b(g_\infty)\prod_{p\in V} a_p(g_p)
\,\mathbf 1_{\{\forall p\notin V,\ g_p\in L_p\}}.
\]

Here \(b\) is smooth with compact support and each \(a_p\) is a
Schwartz–Bruhat function. The indicator is unscaled. The Hecke conditions
and symmetries apply to the combination and need not hold term by term.
Full Haar integrability is explicit, so application to a group with a split
centre needs appropriate central data. No identification of this integral
with a height-zero slice integral is implicit.

`AllowedTest.integrable` and `AllowedTest.unitOff` follow by induction on
the span. The latter factors out the single outside indicator in
`Spectral.IsUnitOff`, using the finite product indexed by the subtype of
places in \(V\). If the \(L_p\) are compact, `AllowedTest.enlarge` allows
replacement of \(V\) by any larger finite set. The outside subgroup shrinks
and `restrictedAdelicTest_enlarge` inserts the compact open indicators at
the new places.

For connected reductive \(G\), `AllowedTest.traceClass` applies to the
compression of `canonicalIntegratedAction` on the canonical quotient
\(L^2\) to `SelectedTrace.space (levelSelectedParts …)` for any given
infinitesimal character and outside label. The selection ranges over
discrete isotypic parts without a cuspidality restriction. For each tensor,
`levelSelectedTranslateEstimate` supplies the estimate for
`levelSelected_ordinary`. Linearity of the integrated action and of
compression then lets the trace-class ideal properties handle the span.
This gives trace class separately for each selection. Summability over
labels, separation of a spectral slice and detection by the family require
additional arguments.
