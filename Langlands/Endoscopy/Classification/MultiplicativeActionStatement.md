# The finite group action by paired normalized self-intertwiners

`MultiplicativeActionStatement` states that, on each actual induced space of a packet
table, the paired normalized self-intertwining operators of the words factor through a
group homomorphism from the finite group `Presentation.Normalizer` of
`NormalizerGroup`. The statement derives this action from four pointwise identities on
induced sections. Three of them concern the unpaired normalized operators and one
concerns the extensions on the inducing space. It assumes no multiplicativity of the
paired operators themselves and no local intertwining relation.

## Sources

- AGIKMS (arXiv:2410.13504v3):
  - §1.7, Proposition 1.7.2 (printed p. 25): the multiplicativity
    `R_P(w'w, π_λ) = R_{P'}(w', wπ_λ) ∘ R_P(w, π_λ)` of the normalized intertwining
    operators.
  - §1.10, printed pp. 30–32: the group `𝒩_ψ`, the maps `u ↦ w_u` and `u ↦ s_u`, the
    isomorphism `⟨ũ, π̃_M⟩ π̃_M(w_u)` of `π_M`, and, in the proof of the reduction of
    (LIR) to (A-LIR), the sentence "`u ↦ ⟨ũ, π̃_M⟩ R_P(w_u, π̃_M, ψ_M)` is
    multiplicative by Proposition 1.7.2 and [KMSW, Lemma 2.5.3]".
  - §6.2, Lemma 6.2.1 and its proof (printed p. 104): the same sentence, used to reduce
    to the generators `s_0 ∈ 𝒜_{ψ_0}`, `u_i` and `σ`.
- KMSW (Kaletha, Mínguez, Shin, White, arXiv:1409.3731), `chap2.tex`, Lemma 2.5.3
  (label `lem:iopm`). Its proof chooses the extension `π(u^♮)_{ξ,z}` so that it is
  multiplicative by construction. The claim then follows from the multiplicativity of
  the normalized operator and the compatibility lemmas between the operator and the
  extension.
- Arthur, *The endoscopic classification of representations*: (2.3.28), printed p. 95,
  the cocycle relation `R_P(w'w, π, ψ) = R_P(w', wπ, wψ) R_P(w, π, ψ)`. Printed p. 96,
  the paragraph containing (2.4.2): if the operators `π̃(w)` are multiplicative in `w`,
  then (2.3.28) makes `w ↦ R_P(w, π̃, ψ)` a homomorphism.

## The exact model

All objects come from `R : D.Operators` (`LocalIntertwining`), a presentation `p` and a
class `c : p.Class` of the residual packet. They are as follows.

- **Inducing representation.** `R.linear.inducing p c` is the external tensor product
  of the fixed general linear representations with the model of `c`. It is a
  representation of the Levi coordinates `R.linear.Levi p` on one fixed space `V`.
- **Induced space.** `R.ind p c` is the normalized smooth induction along the
  parabolic model `R.model p`. Its space is `R.Space p c`, the smooth `P`-covariant
  functions `G → V` with the normalizing character `half`.
- **Weyl translate.** For `w : p.Weyl`, `R.lift p w` is the fixed representative,
  with `act` the conjugation `Ad(w̃)` on Levi coordinates. `translate w c` is the
  translate `wπ = π ∘ Ad(w̃)⁻¹`, realized on the same space `V`.
- **Normalized operator.** `R.normalized p w c : I_P(π) → I_P(wπ)` is the normalized
  operator `R_P(w, π, ψ)` at `λ = 0`.
- **Extension.** `R.extension p w a c : wπ ≅ π`, for `a` in the residual quotient
  `Full`, is the paired extension `⟨ũ, π̃⟩ π̃(w_u)` for the element `u = (a, w)`.
- **Self-intertwiner.** `R.selfMap p u c` is the induced extension composed with the
  normalized operator (`ParabolicModel.Operator.selfMap`).

`ParabolicModel.inflate e` is the map induced by a Levi intertwining map `e`, applied
to the values of sections. In particular `Operator.selfMap T` is
`inflate T.extension ∘ T.normalized`.

## The inputs

All four inputs are equalities of values of sections at points `g ∈ G`.

1. `R.NormalizedUnit p c`: the normalized operator of `1 : p.Weyl` is the identity.
2. `Translates`: for all `w, w'`, an operator `op w w'` from `I_P(w'π)` to
   `I_P(w(w'π))`. This is the normalized operator `R_P(w, w'π)` on the induction of
   the translate, realized on the same space. It has two properties.
   - `Translates.Natural`: for an isomorphism `e : w'π ≅ π`,
     `R_P(w, π) ∘ inflate e = inflate e ∘ R_P(w, w'π)`. The normalized operator is
     natural in the inducing representation. The unnormalized operator is an integral
     of values of sections, and the normalizing factor depends only on the parameter.
     In KMSW this is part of the compatibility between the operator and the extension.
   - `Translates.Composes`: `R_P(ww', π) = R_P(w, w'π) ∘ R_P(w', π)`. This is Arthur
     (2.3.28) and AGIKMS Proposition 1.7.2, written with `w₁ = w`, `w₂ = w'`.
3. `R.ExtensionMultiplicative p c`: `E(ww', a + a') = E(w, a) ∘ E(w', a')` on `V`. This
   is the multiplicativity of the extension by construction in the proof of KMSW
   Lemma 2.5.3, and the hypothesis of the paragraph of Arthur containing (2.4.2). The
   residual component enters only through the extension. The law is a direct product
   because `𝒜_{ψ_0}` commutes with the `u_i` and the `σ̇` (see `NormalizerGroup`). The
   extension of the unit, `E(1, 0) = id`, follows from this input and the injectivity
   of `E(1, 0)`, so it is not assumed separately.

The conclusion gives `ρ : p.Normalizer →* Module.End ℂ (R.Space p c)` with
`(R.selfMap p u c).toLinearMap = ρ (p.word u)` for every word `u`. Since
`Presentation.word_surjective` holds, `ρ` is unique. Its values on the three kinds of
generators of `Presentation.closure_generators` determine it. Composed with
`Presentation.componentHom`, a word goes to the class of `Presentation.component u` in
the ambient quotient `𝒜_ψ` (`Presentation.componentHom_word`). This is the element
paired with packet members in the local intertwining relation of `LocalIntertwining`.

## Representatives, residual action and quotients

- **Weyl representatives.** `R.lift p w` is one fixed representative `w̃` for each
  signed permutation `w`. The normalized operators and the extensions are taken for
  these representatives, and the inputs are the source identities for them: (2.3.28)
  for Arthur's representatives, and the extensions `⟨ũ, π̃_M⟩ π̃_M(w_u)` of AGIKMS
  §1.10, which are defined through the Tits lifting of `u`. The isomorphism class of
  the translate does not depend on the representative. Changing the representatives
  changes `R.normalized` and `R.extension` together. The statement concerns one fixed
  family and needs the inputs only for that family.
- **Residual action.** Elements `(a, 1)` act by `inflate (E(1, a)) ∘ R_P(1, π)`, which is
  the induced extension `E(1, a)`. This matches the third item of the lemma preceding
  KMSW Lemma 2.5.3: replacing `u^♮` by `y u^♮` for `y ∈ S_ψ^{♮♮}(M)` multiplies the
  operator by `⟨π, y⟩^{-1}`.
- **Quotients.** `R.extension` depends on the residual component only through its
  class in `Full = A_{ψ_0} / (A⁰_{ψ_0} + ⟨z_{ψ_0}⟩)`. The finite group is the product
  of this quotient with the signed permutations. Its image in the ambient quotient is
  `componentHom`.
- **Disconnected orthogonal groups.** For `G = O_{2n}(F)`, `(B.group x).X` is the full
  disconnected group and the representatives `w̃` lie in it. Sign changes of odd blocks
  then have determinant `-1`. The statement treats them like the other sign changes.
  Arthur and Mok prove the composition formula for classical groups other than
  `O_{2n}(F)`. AGIKMS proves Proposition 1.7.2 for classical groups in general,
  including `O_{2n}(F)`, in its subsection "Proof of Proposition 1.7.2".

## Regularity and bijectivity

The operators of `R` are at `λ = 0`. By Arthur, Proposition 2.3.1 (and Mok,
Proposition 3.3.1), `R_P(w, π_λ, ψ_λ)` is regular at `λ = 0`, as recalled in AGIKMS
§1.7 before Proposition 1.7.2. The identities `Natural` and `Composes` at `λ = 0`
follow from the identities for imaginary `λ` by analytic continuation wherever the
operators are regular. AGIKMS uses this argument for the diagrams of §6.5.

Bijectivity is a consequence, not an input. A homomorphism from a group sends `h` to
an operator with inverse `ρ(h⁻¹)`. So every `R.selfMap p u c` is a linear bijection of
`I_P(π)`. The normalized operator `R_P(w, π)` is then bijective, because the induced
extension is bijective. Since the group is finite, `ρ(h)^{|h|} = 1`. So each
self-intertwiner has a positive power equal to the identity, and its eigenvalues are
roots of unity. This is the finiteness used in AGIKMS §1.10 (printed p. 32): the
scalars `c_{[π]}` are roots of unity.

## Applications in the source

- **Tempered parameters.** For tempered `π_M` with `ψ_M = φ_M`, Proposition 1.7.2
  applies as stated to the tempered `π`. The inputs are the source identities.
- **Co-tempered parameters.** For `ψ_M = φ̂_M` co-tempered, which is the setting of
  §6.2, the operators are the normalized operators at `λ = 0` of the regularity
  paragraph above. Lemma 6.2.1 uses the action to reduce (LIR) to the three kinds of
  generators. Generation is `Presentation.closure_generators`, and the components of
  the generators are `componentHom_residual`, `componentHom_perm`,
  `componentHom_refl_good` and `componentHom_refl_bad`.
- **Smaller groups and mixed Levi data.** Under the hypothesis of AGIKMS §6.1, the
  packets of proper Levi subgroups and of smaller classical groups are available. The
  statement is uniform over all keys and presentations of a packet table, so it
  applies to each of them once its inputs hold.

The statement concerns one presentation and one class. Its conclusion has the form of
the hypothesis "a finite group acts on each induction" used to obtain a positive
power equal to the identity for each word.
