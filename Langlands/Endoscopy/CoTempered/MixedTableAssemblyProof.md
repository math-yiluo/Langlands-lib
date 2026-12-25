# Assembling the two mixed table comparisons

The theorem `mixedTableAssembly` proves `MixedTableAssemblyStatement`, the assembly step in the mixed case of AGIKMS §7.6, pp. 132–137. The proof does not use the paper's argument directly. It combines the conditional statements assumed in `MixedTableAssemblyStatement` with the data in `MixedTableAssembly.Rows`.

## Two lemmas on families of indices

`upFamily` holds by cases on the three indices: if `G` and `H` are both in the family of `J`, then `G` and `H` are in the same family.

`upPresentation` applies to a presentation `p` of a key `x` and an index `G` with `Within G p.residual.G`, that is, the same family and the same degree parity. It concludes `Within G x.G`. The family is preserved by the field `p.same` together with `upFamily`. By the field `p.balance`, the degree of `x.G` is the residual degree plus twice the total GL degree, so `omega` shows that the parity is unchanged.

## Surjectivity of the duality

Let `M` be a group and `π` a class on it. Take a preimage `⟨H,τ⟩` of `⟨M,π⟩` under the inverse permutation `U.symm`. By `JacquetHead.Action`, `U.symm ⟨H,τ⟩ = ⟨H, Jd.dual H τ⟩`. Equality of dependent pairs gives `H = M` and `Jd.dual M τ = π`, so `τ` is the required preimage.

## The table comparison

The second conjunct of `MixedSelectionTableStatement` is applied once, together with the bounded and projection statements and the `System`. Applied to the diagrams `D`, case (4c) and the original segment, it gives a single `MixedSelectionTable.Result` `Z`. The proof then shows that `MixedTableModel.Data` holds on the input `Z.input` for every selection on it. The fields of `MixedTableModel.Data` are obtained as follows.

- `residual`. By `Z.inverse` and `rows.residual`, applying `D.run.U.symm` to the right-hand side returns `⟨(B.P p.residual).group, v⟩`. Then `Equiv.eq_symm_apply` gives the forward relation.
- `ambient`. First, `D.run.U.symm ⟨(B.P y).group, π⟩ = ⟨(B.P x).group, P.dual π⟩`. After rewriting with `D.source` (a `JacquetHead.Action`), the group coordinates agree because the index map of the table is injective (`B.unique`) and `y.G = x.G` (`rows.same`, with `B.group_eq`). The class coordinates agree by `rows.duality`. With `rows.ambient`, `Equiv.eq_symm_apply` again gives the forward relation.
- `duality`, `amb`, `inputs`, `ext`, `one`, `single`, `good`, `old`, `new`, `move`, `erase`, `keep` and `added` are the fields of `Rows` with the same names.
- `reads` is `Reads` from the `System`, transported along `Z.sameScope`.
- `standard₀`, the inducing character, is `Z.standard` after rewriting with the hypothesis `A.F = D.F`.
- `standard`, the ambient character. The ambient fiber `rows.ext` lies over the key `z` of the presentation `h`. Its residual key satisfies `Within G` (the field `D.base`), so `upPresentation h` gives `Within G z.G`. By `System.family`, `Z.sameScope` and `Z.mem`, every column of the fiber is kept by `keep G`. On such columns the projection law `(Z.laws C.d).inside` identifies `cut (keep G) I` with `I`, and `rows.standard` gives the agreement.
- `support` is `Z.support`.
- `enlarged`. Off the line, or below the initial length, `rows.enlarged` gives a segment for the enlarged chain. The ambient occurrence `rows.amb.dual c.y.2` lies over the key `c.key` of the case presentation `c.pres`, and it is in the scope. The field `D.start` gives `Within G` for the residual key of `c.pres`, `upPresentation c.pres` lifts this to `c.key`, and `System.family` converts this into membership. `JacquetAmbientStatement` gives the parameter of this occurrence: the original parameter `c.X.φ₀` with two added copies of `(c.X.block, c.X.D.b)`. The first conjunct of `MixedSelectionTableStatement` then gives the tail data.
- `positive`. At a mark on the line at or above the upper length, `rows.positive` gives a `MixedTableAssembly.Line` over the scope `Ω`. Separation and this line are transported to `Z.tail.scope` along `Z.sameScope`. The line becomes a `MixedPositive.Line` for `Z.input`. Its `positive` field is the identity `I = Y.L` with `cut (keep G)` applied on both sides. Its `innerGroup` field is `D.base`. Its other fields are those of the given line. `MixedPositiveStatement` is applied to these data, with the replacement and endpoint-row statements, the selection, `rows.ext`, case (4c), the self-duality of the original labels, `Z.mem`, `Z.laws`, separation, the previous-length law, `Z.outside`, `reads` and the ambient agreement `standard`.
