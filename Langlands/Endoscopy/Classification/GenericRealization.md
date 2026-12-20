# Normalized operators of `Operators` realized in the generic intertwining model

Module `Langlands.Endoscopy.Classification.GenericRealization`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local intertwining relations and
co-tempered A-packets of classical groups* (arXiv:2410.13504v3, literature
`agikms-2410-13504-v3-pdf`):

- §1.10, printed pp. 30–32, the reduction of (LIR) to (A-LIR): the map
  `u ↦ ⟨ũ, π̃_M⟩ R_P(w_u, π̃_M, ψ_M)` is multiplicative "by Proposition 1.7.2 and
  [KMSW, Lemma 2.5.3]";
- §1.7, Proposition 1.7.2 (label `multiplicative`), printed p. 25: the product formula
  `R_P(w'w, π_λ) = R_{P'}(w', wπ_λ) ∘ R_P(w, π_λ)` for the normalized intertwining
  operators;
- Appendix A.6 (the proof of Proposition 1.7.2), Lemma A.6.1 (label `cocycle`): the
  normalized left translations satisfy `ℓ(w₂w₁, π_λ) = ℓ(w₂, w₁π_λ) ∘ ℓ(w₁, π_λ)`.

Kaletha, Mínguez, Shin, White, *Endoscopic classification of representations: inner
forms of unitary groups* (arXiv:1409.3731, literature `kmsw-1409-3731`), §2.5, Lemma 2.5.3
(label `lem:iopm` in `chap2.tex`): the paired normalized self-intertwiners compose like
the elements of the normalizer.

## Role

`PacketTable.Transfers.Operators` carries the normalized operators
`R.normalized p w c : I_P(π_c) → I_P(wπ_c)` as data. The theorem `multiplicativeAction`
(module `Langlands.Endoscopy.Classification.MultiplicativeActionProof`) proves
`MultiplicativeActionStatement` (module
`Langlands.Endoscopy.Classification.MultiplicativeActionStatement`): from
`R.NormalizedUnit p c`, a family of operators on the Weyl translates
(`R.Translates p c`) that is `Natural` and `Composes`, and
`R.ExtensionMultiplicative p c`, the paired self-intertwiners `R.selfMap p u c` are the
values of a homomorphism `p.Normalizer →* Module.End ℂ (R.Space p c)` along `p.word`.

The modules under `Langlands.Endoscopy.GenericIntertwining` describe normalized
operators explicitly: for a parabolic decomposition `D` of `G`, a Weyl lift `x̃` of `D`,
a family `R_{Q'|Q}` of intertwining maps between parabolics with the same Levi factor and
a scalar `κ`, the operator `x.normalizedOperator π R κ` is `κ L(x̃) ∘ R_{x̃⁻¹Dx̃|D}(π)`.
`NormalizedIdentityStatement` states that this operator is the identity in the identity
case, and `NormalizedProductStatement` states the product formula of Proposition 1.7.2
in this model.

This module states when the operators `R.normalized p w c` are of this explicit form,
and derives the three analytic inputs of `multiplicativeAction` from the two generic
statements.

## Definitions

- `ParabolicModel.recast hP h`: smooth induction from two subgroups `P`, `P'` of `G` with
  the same elements, for representations that agree on common elements. It is the
  identity on functions and is an intertwining map.
- `ParabolicModel.GenericModel A`, for `A : ParabolicModel G M`: a parabolic
  decomposition `D : GenericIntertwining.Parabolic G` with a Levi isomorphism
  `levi : M ≃* D.M`, such that `A.P` and `D.P` have the same elements (`mem`), the
  section of `A` is `levi` (`lift_eq`), the projections agree (`project_eq`) and the
  normalizing characters agree (`half_eq`).
- `GenericModel.toD h` and `GenericModel.fromD h`, for representations `σ` of `M` and
  `τ` of `D.M` on the same space with `τ (levi m) = σ m`: the intertwining maps
  `A.ind σ → D.ind τ` and back. Both preserve the values of sections (`toD_eval`,
  `fromD_apply`).
- `GenericModel.rep π`: the representation `π ∘ levi⁻¹` of `D.M`.
- `ParabolicModel.GenericRealization π lifts N`: for lifts `lifts : Ω → A.Lift` and
  operators `N w : A.ind π → A.ind (π ∘ (lifts w).act⁻¹)`, the data of
  - a generic model `model`;
  - Weyl lifts `lift w : GenericIntertwining.Lift D D` with the same representatives as
    `lifts w` (`rep_eq`);
  - one same-Levi family `family σ` for every representation `σ` of `D.M` on the
    carrier of `π`;
  - scalars `scalar w`;
  - the identity `normalized_eq`: `(N w f)(g)` is the value at `g` of
    `κ_w L(w̃) ∘ R_{w̃⁻¹Dw̃|D}(rep π)` applied to `toD f`.
- `GenericRealization.translateOp w w'`: the operator
  `A.ind (w'π) → A.ind (w(w'π))` defined in the same way from the family at `w'π`
  and the scalar `κ_w`, transported by `toD` and `fromD`.
- `GenericRealization.FamilyNatural`: every `R_{Q'|Q}` of the family commutes, on values,
  with every isomorphism `σ' ≅ σ` of representations of `D.M` applied to sections.
- `PacketTable.Transfers.Operators.GenericRealization R p c`: a realization of the
  operators `R.normalized p w c`, `w : p.Weyl`, for the inducing representation
  `R.linear.inducing p c` and the lifts `R.lift p`.
- `Operators.GenericRealization.translates Z : R.Translates p c`: the operators
  `translateOp`.

## Results

For `Z : ParabolicModel.GenericRealization π lifts N`:

- `levi_apply`, `lift_levi`: conjugation by the representative of `lift w` on `D.M`
  corresponds under `levi` to `(lifts w).act` on `M`.
- `act_levi`: if `τ (levi m) = σ m`, then the conjugate of `τ` by `lift w` and
  `σ ∘ (lifts w).act⁻¹` also correspond under `levi`.
- `normalizedOperator_eval`, `translateOp_apply`: the values of the generic normalized
  operator and of `translateOp`.
- `unit`: `(N 1 f)(g) = f(g)`, assuming `NormalizedIdentityStatement`, that the
  representative of `lift 1` is `1`, that `κ_1 = 1` and that `R_{Q|Q}` is the identity
  for every `Q`.
- `composes`: `(N (w w') f)(g) = (translateOp w w' (N w' f))(g)`, assuming
  `NormalizedProductStatement` and, for all `w, w'`: a factorization
  `GenericIntertwining.LiftProduct (lift w') (lift w) (lift (w w'))` (the representative
  of `w w'` is that of `w` times that of `w'` times a central element of `D.M`),
  multiplicativity of the family at `rep π` (Arthur, (2.3.9)), compatibility of the
  families at `rep π` and at its conjugate by `lift w'` with conjugation by `lift w'`,
  and the cocycle relation `LeftCocycle` of Lemma A.6.1 for the scalars
  `κ_{w'}, κ_w, κ_{ww'}`.
- `natural`: under `FamilyNatural`, for every isomorphism `e : w'π ≅ π`,
  `(N w (𝓘(e) f))(g) = e ((translateOp w w' f)(g))`.

For `Z : R.GenericRealization p c`:

- `normalizedUnit`: `R.NormalizedUnit p c`, from `unit`.
- `translates_composes`: `Z.translates.Composes`, from `composes`.
- `translates_natural`: `Z.translates.Natural`, from `natural`.
- `exists_action`: under the hypotheses of the three results above and
  `R.ExtensionMultiplicative p c`, there is a homomorphism
  `ρ : p.Normalizer →* Module.End ℂ (R.Space p c)` with
  `(R.selfMap p u c).toLinearMap = ρ (p.word u)` for every `u : p.Word`. This is KMSW
  Lemma 2.5.3 for `R` at `p, c`, obtained from `multiplicativeAction`.

## Hypotheses and scope

- `NormalizedIdentityStatement` and `NormalizedProductStatement` are hypotheses of
  `unit`, `composes`, `normalizedUnit`, `translates_composes` and `exists_action`. This
  file does not prove them.
- `FamilyNatural` is a hypothesis added to the source. In the source, `R_{Q'|Q}(σ)` is
  given by one integral formula for all `σ`, so it commutes with isomorphisms of the
  inducing representations; here the family is data and this property is assumed.
- The family is indexed by all representations of `D.M` on the carrier of `π`, because
  `translateOp` uses it at the conjugates of `rep π`.
- `R.ExtensionMultiplicative p c`, the multiplicativity of the paired extensions, is
  passed to `multiplicativeAction` unchanged.
- The Operators part has the instance hypothesis `NonarchimedeanGroup (B.group x).X`
  on the group of the key, which the generic model requires.

## Proofs

`recast` keeps the function and the compact open subgroup of smoothness and rewrites
the covariance condition by `h`. `toD` and `fromD` are `recast`, with the covariance
identity obtained from `half_eq`, `project_eq` and `τ ∘ levi = σ`.

`lift_levi` compares values in `G` by `levi_apply`, `lift_eq`, the conjugation property
`(lifts w).acts` and `rep_eq`. `act_levi` identifies `(lift w).levi⁻¹ (levi m)` with
`levi ((lifts w).act⁻¹ m)` by injectivity of `(lift w).levi` and `lift_levi`.

`unit` rewrites `normalized_eq` at `1` with `κ_1 = 1`, applies
`NormalizedIdentityStatement` to `toD f` and finishes with `toD_eval`.

`composes` applies `NormalizedProductStatement` with `a = lift w'`, `b = lift w`, which
gives an equality of generic operators on `D.ind (rep π)`. Since `toD (N w' f)` and
`normalizedOperator … (toD f)` have the same values (`normalized_eq`), they are equal
(`sections_ext`), and `translateOp_apply` gives the right side.

`natural` builds from `e` an isomorphism `eD` of representations of `D.M`, using
`act_levi`. The sections `toD (𝓘(e) f)` and `map eD (toD f)` agree by `sections_ext`.
`FamilyNatural` at the parabolic `D.toLevi` and the pullback of `lift w` moves `eD`
outside the family, and the scalar `κ_w` passes through `e` by linearity.

`exists_action` applies `multiplicativeAction` to `normalizedUnit` and to
`translates` with `translates_natural` and `translates_composes`.
