# Proof of the character evaluation of the inverse diagram map

The theorem `diagramCartan` in this module proves
[`DiagramCartanStatement`](DiagramCartan.md). The auxiliary lemmas live in
the namespace `Langlands.Endoscopy.Weighted.DiagramCartanProof`.

Notation follows the statement page and [`DiagramCenters`](DiagramCenters.md):
\(\pi, f, e_1, e_2\) are the maps of `DiagramTorusMaps`, \(g, e, h\) those of
`DiagramAmbient`, \(Z_C\) is `CentralProjection.centralLattice C`, all tensor
products are over \(\mathbb Z\), \(K\) is a field of characteristic zero and
\(\langle \chi, y\rangle\) is the perfect pairing of a based root datum. For a
root index \(i\) of \(A\) write \(m_i\) for `P.multiplier i` and \(i'\) for
`P.matchRoot i`. For an isogeny \(\psi\) write \(T_\psi\) for
`toralTransport ψ K _`.

Of the hypotheses, the proof uses `DiagramSemisimple A` (the coroots of
\(A\) span) and the fields `push` and `pull` of `IsDiagramIsogeny P ψ`. It
does not use `DiagramSemisimple B` or the field `project`.

Library results used besides the statement module:

- from `Langlands.Endoscopy.Weighted.DiagramCentersProof`:
  `DiagramCentersProof.baseChange_injective` (scalar extension to a field of
  characteristic zero keeps integral maps injective),
  `DiagramCentersProof.mem_span_coroots` (for a semisimple datum the vectors
  \(1 \otimes \alpha^\vee\) span the scalar extension of the cocharacters),
  `DiagramCentersProof.multiplier_pos`, `DiagramCentersProof.coroot_image`
  (\(\pi f e_2(\beta^\vee_{i'}) = m_i\, e_1(\alpha^\vee_i)\)) and
  `DiagramCentersProof.one_tmul_nsmul`;
- from `Langlands.Endoscopy.Weighted.DiagramIsogenyProof`:
  `DiagramIsogeny.second_injective` (\(\pi f e_2\) is injective) and
  `DiagramIsogeny.pairing_ratMap` (the rational pairing extends the integral
  one);
- from `Langlands.Endoscopy.Weighted.PairedToralLabelProof`:
  `toralTransport_eval`, `toralTransport_comp` and `exists_matching_lines`;
- `Langlands.Ngo.Nonstandard.clearedCharacterMaps` and
  `Langlands.Ngo.Nonstandard.reflectionComparison`;
- `toralOrbit_eq_iff` from `Langlands.Endoscopy.Weighted.ToralOrbit`;
- Mathlib, in particular `AddSubgroup.isFiniteRelIndex_map_nsmulAddMonoidHom_of_fg`.

## Evaluation on pure tensors

`toralPoint_tmul` and `centerPoint_tmul` compute the two evaluation maps on
pure tensors: `diagramToralPoint D K (r ⊗ y)` sends \(\chi\) to
\(r \langle \chi, y\rangle\), and `diagramCenterPoint G K (r ⊗ b)` sends
\(\xi\) to \(r\, \xi(b)\). Every later identity between \(K\)-linear maps out
of a scalar extension is checked on pure tensors by
`TensorProduct.inductionOn`.

## Existence and uniqueness of the transpose

The perfect pairing of \(H\) is the linear equivalence
`charEquiv H : H.X ≃ₗ[ℤ] Module.Dual ℤ H.Y`. Put
`barredMap C` \(: a \mapsto \pi(f(h a))\) from \(Y_H\) and
`centralMap C` \(: b \mapsto \pi(g b)\) from \(Z_G\), both to \(Y_{D'}\). The
additive map `transpose C` sends a character \(\chi\) of \(D'\) to the pair
consisting of the character of \(H\) corresponding to
\(\langle \chi, \text{barredMap}(-)\rangle\) and the integral form
\(\langle \chi, \text{centralMap}(-)\rangle\) on \(Z_G\). It satisfies
`IsDiagramTranspose` by additivity of the pairing (`transpose_spec`).
Two transposes agree (`transpose_unique`): putting \(b = 0\) in the defining
identity determines the pairing of the first component with every \(a\),
hence the first component by injectivity of the perfect pairing, and putting
\(a = 0\) determines the second component. Together these give
`existsUnique_transpose`.

## The character form of the diagram identity

`second_eq` rewrites the left side of the splitting identity: for
\(x \in K \otimes Y_B\) and \((u, v)\) in the two central summands,
\[
 \pi_K\, g_K\bigl(\text{second coordinates of } (x, (u, v))\bigr)
 = (\text{barredMap})_K\bigl(\text{barred coordinates of } (x, u)\bigr)
 + (\text{centralMap})_K(v).
\]
On pure tensors this is the field `lift` of `DiagramAmbient`,
\(g(e(w)) = f(w)\), together with \(h\, h^{-1} = 1\).

`eval_barred` and `eval_central` evaluate the two terms on a character
\(\chi\): evaluating \((\text{barredMap})_K(a)\) at \(\chi\) is evaluating
\(a\) at the first component of \(\varphi(\chi)\), and evaluating
\((\text{centralMap})_K(v)\) is evaluating \(v\) at the second component. On
pure tensors these are the transpose identity with \(b = 0\) and with
\(a = 0\). In `character_eq` the splitting identity `hs x y` replaces the
first coordinates of \((x, y)\) by \(\pi_K g_K\) of the second coordinates of
\((s x, z y)\); `second_eq`, `eval_barred` and `eval_central` then give the
second conjunct of the statement.

## The character indices

`firstIndex ψ` is the index of \(L_1 \cap L_2\) in \(L_1\) and
`secondIndex ψ` that of \(L_1 \cap L_2\) in \(L_2\), where \(L_1\) is the image
of \(X_A\) in \(\mathbb Q \otimes X_A\) and \(L_2\) the image of \(X_B\) under
the rational pullback. Every vector of a rationalized group has a nonzero
integral multiple in the image of the group (`exists_den`). Taking the
product of these multiples over a finite generating set, a
\(\mathbb Q\)-linear map \(\mathbb Q \otimes M \to \mathbb Q \otimes N\) with
\(M\) finitely generated maps \(n\) times the image of \(M\) into the image of
\(N\) for some \(n \neq 0\) (`exists_multiple`). If a finitely generated
subgroup \(L\) satisfies \(nL \subseteq L'\) with \(n \neq 0\), then \(L'\) has
finite index relative to \(L\), because \(nL\) has finite index in \(L\)
(`relIndex_ne_zero_of_nsmul`, from the Mathlib lemma above). Applied to the
inverse pullback and to the pullback, with `range_fg` for finite generation
of the images, this gives `firstIndex_ne_zero` and `secondIndex_ne_zero`.
In characteristic zero both indices and \(2\) are units, which is
`toralUnits`.

## The semisimple block

`split_zero`: putting \(y = 0\) in the splitting identity and using
`lift` gives \((\pi f e_2)_K(s x) = (e_1)_K(x)\).

`s_coroot`: \(s(1 \otimes \alpha^\vee_i) = m_i^{-1} (1 \otimes \beta^\vee_{i'})\).
The map \((\pi f e_2)_K\) is injective, by `DiagramIsogeny.second_injective`
and `DiagramCentersProof.baseChange_injective`. By `split_zero` it sends the
left side to \(1 \otimes e_1(\alpha^\vee_i)\), and by
`DiagramCentersProof.coroot_image` it sends the right side to the same vector;
\(m_i > 0\) by `DiagramCentersProof.multiplier_pos`.

`pairing_coroot`: if an integral map \(F : X_B \to X_A\) satisfies
\(1 \otimes F(\chi) = n\, \psi^*(1 \otimes \chi)\) for all \(\chi\), then
\(\langle F\chi, \alpha^\vee_i\rangle = n\, m_i^{-1} \langle \chi,
\beta^\vee_{i'}\rangle\) in \(K\). The identity is proved in \(\mathbb Q\)
with `DiagramIsogeny.pairing_ratMap`, the adjunction `ψ.transpose` between
pullback and pushforward, and the field `push`, and then cast to \(K\).

`toralPoint_s`: `diagramToralPoint B K (s x)` equals
\(T_\psi\)`(diagramToralPoint A K x)`. Both sides are \(K\)-linear in \(x\),
and by `DiagramCentersProof.mem_span_coroots` applied to the semisimple
datum \(A\) the vectors \(1 \otimes \alpha^\vee_i\) span \(K \otimes Y_A\), so
it suffices to take \(x = 1 \otimes \alpha^\vee_i\). Let \(F\) be the cleared
character map of `clearedCharacterMaps` for
\(n = \text{firstIndex} \cdot \text{secondIndex}\). By `toralTransport_eval`,
\(n\, T_\psi(X)(\chi) = X(F\chi)\) for \(X\) the evaluation of
\(1 \otimes \alpha^\vee_i\), and by `pairing_coroot` this is
\(n\, m_i^{-1} \langle \chi, \beta^\vee_{i'}\rangle\). By `s_coroot` the left
side evaluates at \(\chi\) to \(m_i^{-1} \langle \chi, \beta^\vee_{i'}\rangle\),
and \(n\) is invertible in \(K\).

## Weyl orbits

`Intertwines ψ a b` says that automorphisms \(a\) of \(X_A\) and \(b\) of
\(X_B\) satisfy \(a_{\mathbb Q} \circ \psi^* = \psi^* \circ b_{\mathbb Q}\).
The relation holds for the identities and is closed under products and
inverses (`intertwines_one`, `Intertwines.mul`, `Intertwines.inv`).
`partner_closure` transfers such a relation from generating sets to the
generated subgroups; it repeats a private lemma of the same name in
`Langlands.Endoscopy.Weighted.ToralCentralizersProof`, which this module does
not import. Let \(\sigma : I_B \simeq I_A\) be a bijection matching root lines,
as given by `exists_matching_lines`. By `reflectionComparison` the
reflections of \(\alpha_{\sigma j}\) and \(\beta_j\) are intertwined, so every
element of the full Weyl group `leviWeyl A Set.univ` is intertwined with an
element of `leviWeyl B Set.univ` and conversely (`partner_first`,
`partner_second`). For intertwined \(a, b\), `toralTransport_comp` applied
to \(a^{-1}, b^{-1}\) gives
\(T_\psi(\text{weylPoint}\ a\ X) = \text{weylPoint}\ b\ (T_\psi X)\)
(`transport_weylPoint`). With `toralOrbit_eq_iff` and injectivity of
\(T_\psi\), two points of \(A\) lie in one full Weyl orbit if and only if
their transports do (`transport_orbit_iff`).

## The theorem

`diagramCartan` assembles the parts. The transpose and the character
identity are `existsUnique_transpose` and `character_eq`; `ToralUnits ψ K`
is `toralUnits`, and the transport identity is `toralPoint_s` for every
proof of `ToralUnits ψ K`. For the root formula, the field `pull` gives
\(\psi^*(1 \otimes m_i \beta_{i'}) = 1 \otimes \alpha_i\), so by
`toralTransport_eval` \(m_i\, T_\psi(X)(\beta_{i'}) = X(\alpha_i)\); with
`toralPoint_s`, divide by \(m_i \neq 0\). Since `P.matchRoot` is a bijection
\(I_A \simeq I_B\) and \(m_i^{-1} \neq 0\), the root formula shows that
`ToralRegular` holds for the point of \(A\) if and only if it holds for the
point of \(B\). The orbit equivalence is `transport_orbit_iff` for the
bijection of `exists_matching_lines`, after rewriting both sides by
`toralPoint_s`.
