# Component groups in the three remaining cases of Mok §7.4

Module: `Langlands.Endoscopy.Tempered.MokComponents`.

## Source

Mok, *Endoscopic classification of representations of quasi-split unitary groups*
(arXiv:1206.0882v5), §7.4: the three cases (7.4.1)–(7.4.3) of a bounded generic
parameter `φ` for which the descent argument does not yet give the local
intertwining relation, Proposition 7.4.1 (the global identities (7.4.5), (7.4.6)),
and Remark 7.4.2.

In the three cases the centralizer `S_φ` is

- case (1), (7.4.1): `φ^N = 2φ_1 ⊕ ⋯ ⊕ 2φ_q ⊕ φ_{q+1} ⊕ ⋯ ⊕ φ_r`, `q ≥ 1`,
  `S_φ = O(2, ℂ)^q × O(1, ℂ)^{r-q}`;
- case (2), (7.4.2): `φ^N = 2φ_1 ⊕ φ_2 ⊕ ⋯ ⊕ φ_r`, `S_φ = Sp(2, ℂ) × O(1, ℂ)^{r-1}`;
- case (3), (7.4.3): `φ^N = 3φ_1 ⊕ φ_2 ⊕ ⋯ ⊕ φ_r`, `S_φ = O(3, ℂ) × O(1, ℂ)^{r-1}`.

Remark 7.4.2 compares the summation ranges of (7.4.5) and (7.4.6): in case (1) the
elliptic set `𝒮_{φ,ell}` is a torsor under the subgroup `𝒮_{φ_M}` of `𝒮_φ`; in
cases (2) and (3), `𝒮_{φ_M} = 𝒮_φ`. Here `M` is the proper Levi subgroup of `G`
with `φ_M ∈ Φ_2(M)` mapping to `φ`.

## The model

By (3.4.15) of Mok, `𝒮_φ = π₀(S_φ / Z(Ĝ)^Γ)`. The component group of `O(l, ℂ)` is
`{±1}` through the determinant, and `Sp(2, ℂ)` is connected, so `π₀(S_φ)` is the
group `Σ = (ℤˣ)^ι` of sign vectors on the orthogonal factors. The centre
`Z(Ĝ)^Γ = {±1}` maps to the element `σ` of `Σ` that is `-1` exactly on the
orthogonal factors of odd size (the determinant of `-1` on `O(l, ℂ)` is `(-1)^l`).
Accordingly:

- `centralSign odd` is `σ`, where `odd i` records whether the `i`-th orthogonal factor
  has odd size, and `Components odd = Σ ⧸ ⟨σ⟩` is `𝒮_φ`.
- `oddSupported odd` is the subgroup `Σ¹` of sign vectors that are `1` on every factor
  of even size, and `levi odd` is its image in `𝒮_φ`. This is `𝒮_{φ_M}`: the Levi
  subgroup `M` replaces each factor `O(2, ℂ)` by `GL(1, ℂ)` (case (1)), `Sp(2, ℂ)` by
  `GL(1, ℂ)` (case (2)), or `O(3, ℂ)` by `GL(1, ℂ) × O(1, ℂ)` embedded as the
  elements `diag(t, ε, t⁻¹)` of determinant `ε` (case (3)); the factors `GL(1, ℂ)` lie
  in identity components, so the image of `S_{φ_M}` in `𝒮_φ` consists of the classes
  of sign vectors supported on the factors of odd size. Since `σ ∈ Σ¹`, `levi odd` is
  `Σ¹ / ⟨σ⟩`.
- Case (1): `odd1 q r` marks the factors `i < q` (the `O(2, ℂ)`) as even and the
  factors `q ≤ i < r` (the `O(1, ℂ)`) as odd; `Case1 q r` is `𝒮_φ`. Its order is
  `2^{r-t}` with `t = tIndex q r` equal to `0` if `r = q` and `1` if `r > q`
  (`card_case1`), as in Mok (6.2.1): `σ` is trivial exactly when there is no odd
  factor.
- `ell1 q r` is `𝒮_{φ,ell}` in case (1): the classes of the sign vectors `ellSigns q r`
  that are `-1` on every factor `O(2, ℂ)`. A semisimple element `s = (s_i)` of `S_φ`
  has finite centralizer in `S_φ^0 = SO(2, ℂ)^q` exactly when every `s_i` with `i < q`
  lies outside `SO(2, ℂ)` (such an `s_i` acts on `SO(2, ℂ)` by inversion);
  equivalently, its component contains a regular Weyl element, which is the
  description of Mok §6.2. Since `σ` is `1` on the factors `O(2, ℂ)`, the condition is
  well defined on `𝒮_φ`.
- Case (2): the orthogonal factors are the `r - 1` factors `O(1, ℂ)`, indexed by
  `{i : Fin r // i ≠ 0}` (index `0` is the connected factor `Sp(2, ℂ)`); `odd2 r`
  marks all of them odd, and `Case2 r` is `𝒮_φ`.
- Case (3): the orthogonal factors are `O(3, ℂ)` (index `0`) and the `r - 1` factors
  `O(1, ℂ)`, all odd (`odd3 r`); `Case3 r` is `𝒮_φ`.

## Remark 7.4.2

`IsTorsor H T` says that the finite set `T` of a group `S` is a torsor under the
subgroup `H` acting by multiplication: `T` is nonempty, and for any base point
`x₀ ∈ T`, an element `x` lies in `T` exactly when `x * x₀⁻¹ ∈ H`.

- `isTorsor_ell1 q r`: in case (1), `𝒮_{φ,ell}` is a torsor under `𝒮_{φ_M}`.
- `levi_case2 r`, `levi_case3 r`: in cases (2) and (3), `𝒮_{φ_M} = 𝒮_φ`, because every
  orthogonal factor has odd size (`levi_eq_top_of_forall_odd`); hence
  `isTorsor_case2 r` and `isTorsor_case3 r`: the whole of `𝒮_φ` is a torsor under
  `𝒮_{φ_M}` (`isTorsor_univ`).

Thus the summation range of Proposition 7.4.1 is a torsor under `𝒮_{φ_M}` in each
case: the elliptic set in case (1), a proper subset since `q ≥ 1`, and all of `𝒮_φ`
in cases (2) and (3).

Remark 7.4.2 also says that `𝒮_{φ,ell}` is empty in cases (2) and (3). This module
does not define an elliptic set in those cases. With the definition by finiteness of
the centre of the centralizer in `S_φ^0`, or by regular Weyl elements as in Mok
(5.7.12)–(5.7.14), where `W_{ψ,reg}` is the single nontrivial Weyl element of
`Sp(2, ℂ)` for every component, every component would count as elliptic; the
assertion of the remark holds for the condition that the centralizer in `S_φ` itself
be finite. In either reading the identity (7.4.6) of cases (2) and (3) is a sum over
all of `𝒮_φ`, which is what the remark's comparison concerns.

All lemmas of the module are proved.
