# Contraction of tensor powers by maps to the structure sheaf

For a module sheaf `P` on a scheme `X`, write `Pⁿ` for the right-associated tensor power
`tensorPow P n` (`P⁰ = 𝒪_X`, `P^(n+1) = P ⊗ Pⁿ`). A morphism `g : Pᵃ ⟶ 𝒪_X` contracts
`P^(a+k)` to `Pᵏ`. When `P = L⁻¹` is the inverse of a line bundle `L`, such a `g` is the
same as a global section of `Lᵃ`, and contraction by `g` is multiplication by that section
`L⁻⁽ᵃ⁺ᵏ⁾ → L⁻ᵏ`. These maps are the multiplication maps of the Library's proof of
Enriques–Severi–Zariski vanishing (`H¹(X, L⁻ᵐ) = 0` for `m ≫ 0`; Stacks Project,
Lemma 33.48.2, tag 0FD8). The construction is internal to the Library: it is not taken
from a published source.

All identities are proved on local frames, so no monoidal coherence (associators,
symmetry) is needed.

## Definitions

- `powSection e n`: for a section `e` of `P` over `W`, its tensor powers
  `e⁰ = 1 ∈ Γ(W, 𝒪_X)` and `e^(n+1) = e ⊗ eⁿ` (`tsec`), a section of `Pⁿ` over `W`.
- `contract g k : P^(a+k) ⟶ Pᵏ` for `g : Pᵃ ⟶ 𝒪_X`: `contract g 0 = g` and
  `contract g (k+1) = 𝟙_P ⊗ contract g k` (`tensorMap`). It applies `g` to the innermost `a`
  factors.
- `coeff g e = g(eᵃ)`, a section of `𝒪_X` over `W`.
- `contractTo g n m h : Pⁿ ⟶ Pᵐ` for a proof `h : n = a + m`: the transport
  `eqToHom` along `h` followed by `contract g m`. Carrying the equation of exponents as an
  argument lets contractions of different degrees be composed and compared without
  relying on definitional equalities of natural-number sums.

## Results

- `powSection_restrict`: `(eⁿ)|_{W'} = (e|_{W'})ⁿ`; `powSection_smul`:
  `(c • e)ⁿ = cⁿ • eⁿ`.
- `isFrameOn_one`, `isFrameOn_powSection`: `1` is a frame of `P⁰ = 𝒪_X`, and if `e` is a
  frame of `P` on `W` (`Scheme.Modules.IsFrameOn`), then so is `eⁿ` of `Pⁿ` (by
  `isFrameOn_tsec`).
- `eqToHom_app_powSection`: transport along `n = m` sends `eⁿ` to `eᵐ`.
- `contract_app_powSection`: `contract g k (e^(a+k)) = g(eᵃ) • eᵏ`, by induction on `k`
  using `tensorMap_pureSection` and `tsec_smul_right`; `contractTo_app_powSection` is the
  same for `contractTo`.
- `hom_ext_of_isFrameOn`: two morphisms `φ, ψ : M ⟶ N` of module sheaves agree if every
  point has a neighbourhood `W` with a frame `e` of `M` on `W` and `φ(e) = ψ(e)`. Proof:
  a section `m` over `V` restricts on `V ∩ W` to `c • e|_{V ∩ W}`; both morphisms are
  linear and natural, so they agree on it, and the sheaf condition for `N`
  (`TopCat.Sheaf.eq_of_locally_eq'`) gives `φ(m) = ψ(m)`.
- `contractTo_comm`: if `P` has a frame around every point (for example a line bundle),
  contractions by `g : Pᵃ ⟶ 𝒪_X` and `g' : Pᵇ ⟶ 𝒪_X` commute: for `n = a + m`,
  `m = b + p`, `n = b + m'`, `m' = a + p`,
  `contractTo g n m ≫ contractTo g' m p = contractTo g' n m' ≫ contractTo g m' p`. Both
  sides send the frame `eⁿ` to `g(eᵃ) g'(eᵇ) • eᵖ`.
- `contractTo_sub_smul`: under the same hypothesis on `P`, contraction is linear in the
  contracting map: for a global function `r`,
  `contractTo (g - r • g') = contractTo g - r • contractTo g'`, where `r •` is
  `scalarHom r`. Both sides send `eⁿ` to `(g(eᵃ) - r g'(eᵃ)) • eᵐ`.
