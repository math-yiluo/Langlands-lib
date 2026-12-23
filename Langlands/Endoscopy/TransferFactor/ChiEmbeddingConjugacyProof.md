# Proof of the conjugacy of χ-data embeddings for different choices

`chiEmbeddingConjugacy : ChiEmbeddingConjugacyStatement` proves the statement of
`Langlands.Endoscopy.TransferFactor.ChiEmbeddingConjugacy`: under `ChiChoiceChangeStatement`
(LS §2.5), for fixed χ-data and a fixed Γ-splitting with rigid dual Tits representatives, the
matrix parts of any two χ-data embeddings are conjugate by an element $j(h)$ of the dual torus
(R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, §2.6). The proof uses
no continuity and no topology on $W$.

## Lemmas

Throughout, `hS : IsDualSplitting grp P b j x s₀`.

- `IsDualSplitting.section_one`: $s_0(1) = 1$, from `section_mul 1 1`,
  $s_0(1) = s_0(1)\, s_0(1)$.
- `IsDualSplitting.section_inv`: $s_0(w^{-1}) = s_0(w)^{-1}$, from `section_mul w w⁻¹` and
  `section_one`.
- `IsDualSplitting.exists_section_conj`: every $j(t)$ equals $s_0(w)\, j(t')\, s_0(w)^{-1}$
  for some $t'$. The field `section_torus` at $w^{-1}$ gives
  $s_0(w^{-1})\, j(t)\, s_0(w^{-1})^{-1} = j(t')$; rewrite with `section_inv` and solve for
  $j(t)$.
- `IsDualTitsRigid.twist_unique`: if `IsDualTitsRigid grp P b j x`, two witnesses $m, m'$
  of `IsGaloisWeylTwist grp P b ρY q j x s₀ w` (for Weyl elements $\omega, \omega'$) at the same
  $w$ are equal. The first components are dual Tits elements; for the action on $j(t)$, write
  $j(t) = s_0(w)\, j(t')\, s_0(w)^{-1}$ by `exists_section_conj`, and the second components of
  both witnesses give
  $m\, s_0(w)\, j(t')\, s_0(w)^{-1} m^{-1} = j(\sigma_w t') = m'\, s_0(w)\, j(t')\, s_0(w)^{-1} m'^{-1}$.
- `IsGaloisWeylTwist.mul_inv_torus`: for a witness $m$ at $w$ and $h \in \hat T$,
  $m\, s_0(w)\, j(h)^{-1} = j(\mathtt{dualAct}\ q\ \rho_Y\ w\ h)^{-1}\, m\, s_0(w)$. Rewrite
  $j(\mathtt{dualAct}\ q\ \rho_Y\ w\ h)$ by the second component of `IsGaloisWeylTwist` as
  $m\, s_0(w)\, j(h)\, s_0(w)^{-1} m^{-1}$ and simplify in the group (`group`).

## Main theorems

- `IsChiEmbedding.conj_of_twist_unique`: the conclusion of the statement under
  `ChiChoiceChangeStatement.{u, y, v, w, x}`, `IsGaloisRootPairing ρX ρY P` and the hypothesis
  that two `IsGaloisWeylTwist` witnesses at the same $w$ are equal (in place of
  `IsDualSplitting` and `IsDualTitsRigid`). Unpack `IsChiEmbedding` for $c$ and $c'$ into the
  χ-datum condition `IsWeilChiDatum`, two systems of choices $(\Lambda, S, v_0, v_1)$ and
  $(\Lambda', S', v_0', v_1')$ with `IsChiChoice`, and the formulas for $c(w)$ and $c'(w)$.
  `ChiChoiceChangeStatement` gives $h$ with $r'_p(w) = h\, r_p(w)\, (\mathtt{dualAct}\ q\ \rho_Y\ w\ h)^{-1}$.
  At each $w$ the Tits witnesses of $c$ and $c'$ coincide; then
  $c'(w) = j(h)\, j(r_p(w))\, j(\mathtt{dualAct}\ q\ \rho_Y\ w\ h)^{-1} m\, s_0(w)
  = j(h)\, j(r_p(w))\, m\, s_0(w)\, j(h)^{-1} = j(h)\, c(w)\, j(h)^{-1}$
  by `IsGaloisWeylTwist.mul_inv_torus`.
- `chiEmbeddingConjugacy`: `IsChiEmbedding.conj_of_twist_unique`, with the uniqueness of
  witnesses supplied by `IsDualTitsRigid.twist_unique`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
