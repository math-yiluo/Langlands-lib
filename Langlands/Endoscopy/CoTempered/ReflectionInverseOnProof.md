# The inverse law for the maximal reflection on `P(M)`

Module `Langlands.Endoscopy.CoTempered.ReflectionInverseOnProof`, namespace
`Langlands.Endoscopy.CoTempered.ReflectionInverseOn`.

## What the module proves

`reflectionInverseOn` proves `ReflectionInverseOnStatement.{u, v}` from
`Langlands.Endoscopy.CoTempered.ReflectionInverseOn`. Under its same-Levi
relations, cocycle laws and identifications of the operators, `e(s) R(s)` and
`R'(s)` are mutual inverses on a punctured neighbourhood of zero. This gives
the inverse hypothesis of `MaximalReflectionStatement` and
`MaximalReflectionGeneralStatement`.

The reduction `of_normalizedInverseOn` takes a proof of
`NormalizedInverseOnStatement.{u, v}` as its argument `hinv`.
`reflectionInverseOn` supplies `Langlands.Endoscopy.GenericIntertwining.normalizedInverseOn`
from `Langlands.Endoscopy.GenericIntertwining.NormalizedInverseOnProof` for
this argument. The reduction uses three auxiliary lemmas.

* `sections_ext` identifies two sections of an induced representation with the
  same values at every point of `G`.
* `eval_cast` shows that transporting a section along an equality of
  representations preserves its values.
* `act_of_rep_eq_one` gives `w.act σ = σ` if a lift `w : Lift D D` has
  representative `1`.

## The proof

Write `ã` for the Tits lift `titsLift D ls ε hw` and `b̃` for the representative
of `b`. Fix `s` in the punctured neighbourhood where the hypotheses hold.
In the normalized operators, abbreviate `F_s(D, ã⁻¹Dã)`, `F'_s(D, b̃⁻¹Db̃)`
and `F''_s(D, ã⁻¹Dã)` by `F_s`, `F'_s` and `F''_s` respectively.
Hypothesis numbers refer to the [statement](ReflectionInverseOn.md).

1. **Two instances of the restricted inverse specialization.**
   `NormalizedInverseOnStatement` for `p : LiftProduct ã b w` on `π_s`, with
   families `F_s`, `F'_s` and scalars `κ₁(s), κ₂(s)`, takes the product relation
   and the identity `F_s(D, D) = 1` of hypothesis 1. Its conjugation hypothesis
   `L(ã) ∘ F_s(ã⁻¹Dã, w⁻¹Dw) = F'_s(D, b̃⁻¹Db̃) ∘ L(ã)` is the instance of
   `SameLeviFamily.Conjugates ã F_s F'_s` at the transports
   `ã.transports_pullback` and `p.transports_pullback`. The conclusion is that
   `κ₂ L(b̃) ∘ F'_s` applied after `κ₁ L(ã) ∘ F_s` has the same values as the
   identity. For `p' : LiftProduct b ã w'` on `ãπ_s`, with `F'_s`, `F''_s`,
   `κ₂(s), κ₃(s)`, hypothesis 2 and the instance of
   `SameLeviFamily.Conjugates b F'_s F''_s` at `b.transports_pullback` and
   `p'.transports_pullback` give that `κ₃ L(ã) ∘ F''_s` applied after
   `κ₂ L(b̃) ∘ F'_s` has the same values as the identity. Both applications
   use the corresponding left cocycle from hypothesis 4 and the trivial
   representative of the product lift.
2. **Left inverse.** For a section `f` of `I_P(π_s)`, the values of
   `R'(s)(e(s) R(s) f)` are, by the identification of `R'(s)` and then that of
   `e(s) R(s)`, those of `(κ₂ L(b̃) ∘ F'_s) ((κ₁ L(ã) ∘ F_s) f)`. By the first instance
   these are the values of `f`, so `R'(s)(e(s) R(s) f) = f` by `sections_ext`.
3. **The identification of `π_s` with `b̃ãπ_s`.** `LiftProduct.act` gives
   `w.act π_s = b.act (ã.act π_s)`, and `act_of_rep_eq_one` gives `w.act π_s = π_s`.
   Transport along the resulting equality `π_s = b̃ãπ_s` sends a section `h` of
   `I_P(π_s)` to a section of `I_P(b̃ãπ_s)` with the same values (`eval_cast`).
4. **A left inverse of `R'(s)`.** Let `Φ(h)` be the values of `κ₃ L(ã) ∘ F''_s`
   applied to the transport of `h`. For a section `g` of `I_P(ãπ_s)`, the
   transport of `R'(s) g` equals `(κ₂ L(b̃) ∘ F'_s) g` because both have the same
   values by `eval_cast` and the identification of `R'(s)`. So `Φ(R'(s) g)` is the value
   function of `g`, by the second instance.
5. **Right inverse.** For every section `f` of `I_P(π_s)`, step 2 gives
   `Φ(f) = Φ(R'(s)(e(s) R(s) f))`, and step 4 shows that this is the value
   function of `e(s) R(s) f`. Taking `f = R'(s) g`, the values of
   `e(s) R(s) (R'(s) g)` are `Φ(R'(s) g)`, which are the values of `g`. Hence
   `e(s) R(s) (R'(s) g) = g`.

The calculation holds at each `s` where the hypotheses hold. `filter_upwards`
therefore gives the conclusion on the same punctured neighbourhood, without
assuming regularity at zero.

## Mathematical origin

The two applications of the inverse law specialize the product calculation
in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Proposition 1.7.2 and §A.6, to inverse Weyl
elements in the two possible orders. The same-Levi relations and the
left-translation cocycles enter as hypotheses. The reflection in Steps 3–4
of the proof of Theorem 6.5.1 motivates the application. Its specialization at zero is
separate from this calculation. See `agikms-2410-13504-v3`, `2410.13504.tex`,
lines 1797–1808, 11212–11270 and 8523–8585
(SHA-256 `079265be1b1cce78d8e80a00ea4e9fd1647486b80f26bd938d09a6b9bf850a6b`).
