# Reduction of the unramified Levi identity (8.2) to one place

Module `Langlands.Stabilization.Geometric.UnramifiedLeviSplitting`. It states the local part of
the proof of Proposition 8.1 in J. Arthur, *A stable trace formula I. General expansions*,
Doc. Math. 7 (2002), §8, pp. 105–107. That part shows that the identity (8.2) between the function
`r^G_M(ℓ)` of (8.1) and its endoscopic expression reduces to one place. At one place it follows
from the generalized fundamental lemma or, for ramified data, from Kottwitz's vanishing argument.
This file states these reductions and does not prove them.

## The data

`UnramifiedLeviSplitting` fixes a Levi subgroup `M` and an elliptic endoscopic datum `M'` of
`M`, and abstracts the objects attached to a finite set `F` of places, those of `S ∖ V` in
Arthur's application:

- `classes F` is the set `K(M_F)` of bounded classes, and `endoClasses F` is the set `L((M')_F)`
  of bounded elements of the endoscopic datum.
- `mul` and `endoMul` are the products `k₁k₂` and `ℓ'₁ℓ'₂` for disjoint `F₁`, `F₂` with union `F`.
  Products of classes are bijective onto `K(M_F)` (`mul_bijective`), and every element of
  `L((M')_F)` is a product (`endoMul_surjective`). Arthur, p. 106: "`L((M')^V_S)` is a Cartesian
  product of sets attached to the places in `S − V`".
- `transferFactor F ℓ' k` is the normalized transfer factor `Δ_{K∩M}(ℓ, k)` at the image `ℓ` of
  `ℓ'`. For fixed `ℓ'` it is finitely supported in `k`, and it is the product of the local factors
  (`transferFactor_mul`; Arthur, p. 104, `Δ_{K^V_S, M}(ℓ, k) = Π_v Δ_{K_v ∩ M_v}(ℓ_v, k_v)`).
- `Levi` is the finite set `𝓛(M)` of Levi subgroups `L ⊇ M`, the ambient group `G` among them.
  For each `L`, `weighted L F k` is the weighted orbital integral `r^L_M(k) = J_M(k, u)` of the
  unit. `endoscopic L F ℓ'` is the endoscopic expression
  `r^{L,E}_M(ℓ') = Σ_{L' ∈ 𝓔_{M'}(L)} ι_{M'}(L, L') s^{L̃'}_{M̃'}(ℓ')`, here an input.
- `splitting L L₁ L₂` is the coefficient `d^L_M(L₁, L₂)`.

`transferred L F ℓ'` is the function `r^L_M(ℓ) = Σ_k Δ_{K∩M}(ℓ, k) r^L_M(k)` of (8.1), written as a
`finsum`. `Identity L F` is the identity (8.2) `r^L_M(ℓ) = r^{L,E}_M(ℓ')` for all `ℓ'` on `F`.

## The inputs

- `WeightedSplits` is the splitting formula `r^L_M(k₁k₂) = Σ_{L₁,L₂} d^L_M(L₁,L₂) r^{L₁}_M(k₁) r^{L₂}_M(k₂)`
  for weighted orbital integrals of the unit. Arthur derives the corresponding formula for
  `r^G_M(ℓ)` from [A7] (J. Arthur, *The invariant trace formula I. Local theory*, J. Amer. Math.
  Soc. 1 (1988)), Corollary 7.4.
- `EndoscopicSplits` is the splitting formula with the same coefficients for the endoscopic
  expressions. Arthur, p. 106, obtains it "by a simple variant of [A13, Theorem 6.1]" (J. Arthur,
  *On the transfer of distributions: weighted orbital integrals*, Duke Math. J. 99 (1999)).
- `SingleInputs L p` collects the local inputs at one place `p` for the ambient group `L`
  (Arthur, p. 107, and §5, pp. 68–69):
  - `regular` is the set of strongly `G`-regular elements to which the germ expansions and
    descent formulas of [A14] (J. Arthur, *On the transfer of distributions: singular orbital
    integrals*) reduce the identity. `germ` is that reduction: (8.2) at `p` holds if it holds on
    `regular`.
  - `ramified` says that `M'` ramifies at `p`.
  - `fundamental` covers the unramified case: there the identity on `regular` is the generalized
    fundamental lemma, Conjecture 5.1 (the equality of (5.1) and (5.2)).
  - `endoscopic_eq_zero` covers the ramified case. Every `s^{L̃'}_{M̃'}` vanishes, so the
    endoscopic expression vanishes.
  - `twist`, `weighted_twist` and `factor_twist` give Kottwitz's argument in the ramified case
    (R. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), p. 389,
    as extended in STF I, p. 107). `twist` is the action `k ↦ k^θ` of `θ = Int(g₁)` on classes,
    where `g₁` normalizes `M_p` and `K_p`. `weighted_twist` is the symmetry
    `r^L_M(k^θ) = r^L_M(k)` ([A11, Lemma 3.3]; J. Arthur, *Canonical normalization of weighted
    characters and a transfer conjecture*, C. R. Math. Acad. Sci. Soc. R. Can. 20 (1998)). `factor_twist` says that at each element of
    `regular` the transfer factor changes under `θ` by a constant `λ(c) ≠ 1`.

## The statements

- `UnramifiedLeviSingleStatement`: under `SingleInputs L p`, (8.2) holds at the single place `p`.
- `UnramifiedLeviSplittingStatement` has two parts. First, `WeightedSplits` implies the splitting
  formula `r^L_M(ℓ₁ℓ₂) = Σ_{L₁,L₂} d^L_M(L₁,L₂) r^{L₁}_M(ℓ₁) r^{L₂}_M(ℓ₂)` for the functions (8.1).
  This is the displayed formula on p. 106. Second, if both splitting formulas hold and (8.2) holds
  for every `L` at every single place, then (8.2) holds for every `L` on every nonempty finite set
  of places. This is Arthur's remark that the two formulas "reduce the problem to the case that
  `S − V` contains one element".
- `UnramifiedLeviReductionStatement` is the conjunction of the two.

The construction of the functions `s^G_M` and the identification of `endoscopic` with the sum
over `𝓔_{M'}(G)` are not part of this file.
