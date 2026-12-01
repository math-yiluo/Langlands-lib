# Maximal isotropic subgroups of the diagonal group

This module formalizes Proposition 0.3.1 of Kazhdan and Patterson (see
Sources), which constructs maximal isotropic subgroups of the diagonal
group \(U^r\) for the commutator pairing of the torus cover. The
statements are purely group-theoretic: \(U\) and \(A\) are commutative
groups without topology.

Let \(H\colon U\times U\to A\) be a bimultiplicative pairing
(`H : U →* U →* A`), \(c\) an integer and \(r\) a natural number. The
pairing on \(U^r\) (`Fin r → U`) is
\[
(g,g')=\prod_{i<j}H(g_i,g'_j)\cdot H\Bigl(\prod_k g_k,\prod_l g'_l\Bigr)^{c}
\]
(`torusPairing H c`, module `Langlands.Covering.KazhdanPatterson.Torus`)
and its commutator pairing is
\(\{g,g'\}=(g,g')(g',g)^{-1}\) (`torusCommutatorPairing H c`, module
`Langlands.Covering.KazhdanPatterson.TorusCover`). A subgroup
\(T\le U^r\) is isotropic (`IsTorusIsotropic H c T`, module
`Langlands.Covering.KazhdanPatterson.TorusRadical`) if \(\{t,s\}=1\)
for all \(t,s\in T\), and maximal isotropic if
`Maximal (IsTorusIsotropic H c) T`.

Write \(m=r-1+2rc\), an integer (`(r : ℤ) - 1 + 2 * r * c` in Lean). The
hypotheses, in the names of the Lean binders:

- `hskew : ∀ a b, H b a = (H a b)⁻¹`: \(H\) is skew-symmetric;
- `h₁ : ∀ γ, γ ∈ Γ₁ ↔ ∀ x ∈ Γ₁, H γ x = 1`: the subgroup
  \(\Gamma_1\le U\) equals \(\{\gamma\in U : H(\gamma,\Gamma_1)=1\}\);
- `h₂ : ∀ γ, γ ∈ Γ₂ ↔ (∀ x ∈ Γ₁, H γ x ^ m = 1) ∧ ∀ x ∈ Γ₂, H γ x ^ (r * m) = 1`:
  the subgroup \(\Gamma_2\le U\) equals
  \(\{\gamma : H(\gamma,\Gamma_1)^{m}=1\}\cap\{\gamma : H(\gamma,\Gamma_2)^{rm}=1\}\).

Each declaration below lists the hypotheses it uses.

## The subgroup

- `scalarPiSubgroup Γ₁ Γ₂` (no hypothesis): for subgroups
  \(\Gamma_1,\Gamma_2\le U\), the subgroup of \(U^r\) of the tuples
  \((\delta t_j)_j\) with \(\delta\in\Gamma_2\) and every
  \(t_j\in\Gamma_1\). Its carrier is
  \(\{g : \exists\,\delta\in\Gamma_2,\ \forall j,\ g_j/\delta\in\Gamma_1\}\)
  (`mem_scalarPiSubgroup`).
- `pi_mem_scalarPiSubgroup`: a tuple with all coordinates in
  \(\Gamma_1\) lies in it (take \(\delta=1\)).
- `const_mem_scalarPiSubgroup`: a constant tuple
  \((\delta,\dots,\delta)\) with \(\delta\in\Gamma_2\) lies in it.

## Commutators with constant tuples

- `diagonalDeterminant_const`: the product of the coordinates of
  \((\delta,\dots,\delta)\) is \(\delta^r\).
- `torusCommutatorPairing_const_right` (`hskew`):
  \(\{g,(\delta,\dots,\delta)\}=H(\prod_k g_k,\delta)^{m}\);
  `torusCommutatorPairing_const_left` (`hskew`):
  \(\{(\delta,\dots,\delta),g\}=H(\delta,\prod_k g_k)^{m}\). Both follow
  from the Library's commutator formula
  \(\{g,g'\}=\prod_iH(g_i,g'_i)^{-1}\,H(\prod_kg_k,\prod_kg'_k)^{1+2c}\)
  (`torusCommutatorPairing_eq`), since \(r(1+2c)-1=m\).
- `torusCommutatorPairing_eq_one_of_forall_mem` (`hskew`; a subgroup
  \(\Gamma_1\) with `h₁ : ∀ x ∈ Γ₁, ∀ y ∈ Γ₁, H x y = 1`): if all
  coordinates of \(t\) and \(t'\) lie in \(\Gamma_1\) then
  \(\{t,t'\}=1\).

## Proposition 0.3.1

- `isTorusIsotropic_scalarPiSubgroup` (`hskew`; `h₁ : ∀ x ∈ Γ₁, ∀ y ∈ Γ₁, H x y = 1`,
  `h₂₁ : ∀ δ ∈ Γ₂, ∀ x ∈ Γ₁, H δ x ^ m = 1`,
  `h₂₂ : ∀ δ ∈ Γ₂, ∀ x ∈ Γ₂, H δ x ^ (r * m) = 1`): the subgroup
  `scalarPiSubgroup Γ₁ Γ₂` is isotropic. These are the inclusions
  "\(\subseteq\)" of the two equalities of the proposition. Writing
  \(g=(\delta,\dots,\delta)\cdot t\) and \(g'=(\delta',\dots,\delta')\cdot t'\),
  bimultiplicativity splits \(\{g,g'\}\) into four factors:
  \(\{t,t'\}=1\), \(\{t,(\delta',\dots)\}=H(\prod t_k,\delta')^{m}=1\),
  \(\{(\delta,\dots),t'\}=H(\delta,\prod t'_k)^{m}=1\) and
  \(\{(\delta,\dots),(\delta',\dots)\}=H(\delta,\delta')^{rm}=1\).
- `mem_scalarPiSubgroup_of_forall` (`hskew`, `h₁`, `h₂`): a tuple
  \(g\) with \(\{g,h\}=1\) for every \(h\) in `scalarPiSubgroup Γ₁ Γ₂`
  lies in it. Let \(\Delta=(\prod_kg_k)^{2c+1}\). Testing against
  \((1,\dots,t,\dots,1)\) with \(t\in\Gamma_1\) in the \(j\)-th place
  gives \(H(\Delta/g_j,t)=1\) (the Library's
  `torusCommutatorPairing_mulSingle`), so \(g_j/\Delta\in\Gamma_1\) by
  `h₁`. With \(P=\prod_j g_j/\Delta\in\Gamma_1\) one has
  \(\prod_kg_k=P\Delta^r\), hence \(\Delta=P^{2c+1}\Delta^{r(2c+1)}\)
  and \(\Delta^{m}=P^{-(2c+1)}\in\Gamma_1\); by `h₁`,
  \(H(\Delta,\Gamma_1)^{m}=1\). Testing against
  \((\delta,\dots,\delta)\) with \(\delta\in\Gamma_2\) gives
  \(1=H(P\Delta^r,\delta)^{m}=H(\Delta,\delta)^{rm}\), using
  \(H(P,\delta)^{m}=1\) (from `h₂` and `hskew`). So
  \(\Delta\in\Gamma_2\) by `h₂`, and \(g\) lies in the subgroup with
  \(\delta=\Delta\).
- `mem_scalarPiSubgroup_iff_forall` (`hskew`, `h₁`, `h₂`): the two
  previous results together: \(g\) lies in `scalarPiSubgroup Γ₁ Γ₂` if
  and only if \(\{g,h\}=1\) for all \(h\) in it.
- `maximal_isTorusIsotropic_scalarPiSubgroup` (`hskew`, `h₁`, `h₂`):
  **Proposition 0.3.1.** `scalarPiSubgroup Γ₁ Γ₂` is a maximal
  isotropic subgroup of \(U^r\): it is isotropic, and an isotropic
  subgroup containing it consists of elements whose pairing with all
  of it is trivial, hence lies in it.

## Sources

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142, §0.3. Literature ID
`kazhdan-patterson-1984-metaplectic-forms`, SHA-256
`0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
[DOI](https://doi.org/10.1007/BF02698770)

- Printed p. 55 (PDF p. 22): "Let \(\Gamma\) be any abelian group and
  \((\,,\,)\colon\Gamma\times\Gamma\to\mathbb C^\times\) any
  skew-symmetric bicharacter. Let \(G=\Gamma^r\) and, for
  \(c\in\mathbf Z\), define \((\,,\,)\) on \(G\) by
  \((g,g')=\prod_{i<j}(g_i,g'_j)\cdot(\prod_kg_k,\prod_lg'_l)^c\)",
  followed by the formula
  \(\{g,g'\}=\prod_i(g_i,g'_i)^{-1}(\prod g_k,\prod g'_k)^{1+2c}\).
  "Proposition 0.3.1. — Let notations be as above and suppose there
  are subgroups \(\Gamma_1\subset\Gamma_2\subset\Gamma\) such that
  \(\Gamma_1=\{\gamma\in\Gamma:(\gamma,\Gamma_1)=\{1\}\}\) and
  \(\Gamma_2=\{\gamma\in\Gamma:(\gamma,\Gamma_1)^{r-1+2rc}=\{1\}\}\cap
  \{\gamma\in\Gamma:(\gamma,\Gamma_2)^{r(r-1+2rc)}=\{1\}\}\)."
- Printed p. 56 (PDF p. 23): "Then
  \(H=\{(\delta t_j):t_j\in\Gamma_1,\delta\in\Gamma_2\}\) is a maximal
  isotropic subgroup of \(G\)", with the proof: isotropy by the three
  computations \(\{t,t'\}=1\), \(\{t,\delta\}=(\prod_kt_k,\delta)^{r-1+2rc}=1\),
  \(\{\delta,\delta'\}=(\delta,\delta')^{r(r-1+2rc)}=1\), and the
  converse by testing against \((1,\dots,t,\dots,1)\), \(t\in\Gamma_1\),
  and against \((\delta,\delta,\dots)\), \(\delta\in\Gamma_2\).

Correspondence and differences:

- Kazhdan and Patterson's \(\Gamma\) is \(U\), their bicharacter
  \((\,,\,)\) on \(\Gamma\) is \(H\), their subgroup \(H\) of \(G\) is
  `scalarPiSubgroup Γ₁ Γ₂` (the letter \(H\) names the pairing here),
  their pairing on \(G\) is `torusPairing H c` and their \(\{\,,\,\}\)
  is `torusCommutatorPairing H c`.
- The bicharacter takes values in an arbitrary commutative group \(A\)
  rather than \(\mathbb C^\times\). Skew-symmetry is the condition
  \(H(b,a)=H(a,b)^{-1}\) (`hskew`).
- The inclusion \(\Gamma_1\subset\Gamma_2\) in the statement of the
  proposition is not used by the proof and is not a hypothesis of the
  Lean statements.
- The isotropy statement `isTorusIsotropic_scalarPiSubgroup` assumes
  only the inclusions "\(\subseteq\)" of the two equalities, and the
  characterization `mem_scalarPiSubgroup_iff_forall` (the subgroup is
  its own orthogonal for \(\{\,,\,\}\)) is the form in which the proof
  establishes maximality; neither is stated separately in the source.
- The Lean proof follows the source's proof. The source writes
  \(g_j=T_j\Delta\) with \(T_j\in\Gamma_1\) and
  \(\Delta^{r-1+2rc}\in\Gamma_1\) without naming \(\Delta\); the Lean
  proof takes \(\Delta=(\prod_kg_k)^{2c+1}\), which the first test
  provides.
