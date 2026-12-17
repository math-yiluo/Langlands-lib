# Compactification and the model Frobenius

Let \(k\) be finite of order \(q\), let \(X/k\) be separated of finite type,
and take \(\ell\) prime to the characteristic. Write \(\bar X=X_{\bar k}\)
and let \(\Phi_X\) be the base change of the \(q\)-power Frobenius of \(X\).
Write \(B_X\) for `weilGeometricBaseChange` with exponent one and the identity
automorphism of \(X\). For a complex with identity Weil structure, this
functor equips its pullback to \(\bar X\) with a structure for \(\Phi_X\).

`modelComparison` constructs an isomorphism of Weil objects on the geometric
point. On one side is compact cohomology of the unit with the model action.
On the other is the stalk at `pointLift k` of
\(B_{\operatorname{Spec} k}\) applied to \(R a_!\mathbf 1_X\) with identity
structure, where \(a\) is the structure map of \(X\). The result is stated
as nonemptiness of the isomorphism type. The construction uses the base
change and open piece identities of `WeilConjectures.TraceFormula`.

## Pullback of the unit

The isomorphism from pullback by absolute Frobenius to the identity has
the monoidal unit comparison as its component on the unit. `absolute_unit`
checks this on the map defining extension of scalars. `model_unit` transports
the identity along the equality describing the model's Frobenius iterate
and passes to derived pullback. Applying the composition and identity laws
for pullback of the unit gives a commuting square for the projection
\(\bar X\to X\). Thus `modelUnit` identifies the base change of the unit
with identity structure with the unit for \(\Phi_X\).

## Proper pushforward and the geometric point

`pointLift k` is the point of the base change of \(\operatorname{Spec} k\)
induced by \(\operatorname{Spec}\bar k\to\operatorname{Spec}k\). The
pullback property implies uniqueness of maps into this base change in the
over category. Consequently the lift is an isomorphism fixed by the model
Frobenius. Pullback along it gives the fibre square used in `proper_fibre`.

For a proper structure map, `proper_K` combines the comparison of geometric
base change with Weil lower shriek and the fibre formula for lower shriek
with relative Frobenius. `proper_case` applies this comparison to a complex
with identity structure, using the identification of its Weil direct image
with the identity structure on its ordinary lower shriek.

## Extension by zero

Choose a compactification \(X\xrightarrow{j}Y\to\operatorname{Spec}k\).
Use \(j_!\mathbf 1_X\) on \(Y\) in the proper comparison. Its geometric
pullback \(K\) vanishes on the base changed closed complement. Indeed,
restriction to the complement commutes with pullback, and extension by zero
vanishes there before pullback. The two base changed ranges are complementary
because they are preimages of the original ranges.

`base_counit` proves that \(\bar j_!\bar j^*K\to K\) is invertible.
Restriction to the open gives an isomorphism by full faithfulness of extension
by zero. Restriction to the closed complement gives a map between zero objects.
Joint conservativity of the two restrictions concludes the argument.

`pull_model` uses the pullback coherence cube to commute restriction with
\(B\) as functors on Weil objects. Restricting to the open therefore gives
the model unit by `modelUnit`. The open piece formula for compact Frobenius
says that the counit, after the composition isomorphism for lower shriek,
intertwines the compact operators. This proves `model_open`. Composing with
the proper comparison for \(Y\) and the finite-field composition isomorphism
\(R a_{Y!} j_!\mathbf 1_X\simeq R a_!\mathbf 1_X\) gives `modelComparison`.
