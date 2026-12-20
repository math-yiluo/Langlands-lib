# The inverse law for the maximal reflection from the same-Levi relations

The module `Langlands.Endoscopy.CoTempered.ReflectionInverse` states
`ReflectionInverseStatement`. Its conclusion is hypothesis (a) of
`MaximalReflectionStatement` (module
`Langlands.Endoscopy.CoTempered.MaximalReflection`) and of
`MaximalReflectionGeneralStatement`: Arthur's normalization `e(s) R(s)` of the
maximal reflection and the reverse operator `R'(s)` are inverse to each other on a
punctured neighbourhood of `s = 0`. The hypotheses are about the normalized
operators `κ L(x̃) ∘ R_{x̃⁻¹Px̃|P}` of the module
`Langlands.Endoscopy.GenericIntertwining.SameLeviFamily`
(`Lift.normalizedOperator`), built from same-Levi families that satisfy Arthur's
relations. The statement connects the operators `R(s)`, `R'(s)` of
`MaximalReflectionStatement` with the hypotheses of
`NormalizedInverseStatement` (module
`Langlands.Endoscopy.GenericIntertwining.NormalizedInverseStatement`).

## Data

- `G` is a locally compact nonarchimedean group with a parabolic decomposition
  `D = (P, M, N)`, and `V` is a complex vector space.
- `ã = titsLift D ls ε hw` is the Tits lift `w̃ = ls·ε` of the reflection (as in
  `MaximalReflectionStatement`), a lift from `D` to itself.
- `π_s` (`π : ℂ → Representation ℂ D.M V`) is a family of representations of `M`,
  `e : ℂ → ℂ` a scalar function, `R(s) : I_P(π_s) → I_P(ãπ_s)` and
  `R'(s) : I_P(ãπ_s) → I_P(π_s)` families of intertwining maps.
- `b : Lift D D` is a second lift, the inverse lift. The data
  `p : LiftProduct ã b w` and `p' : LiftProduct b ã w'` give
  `w̃ = b̃ ã z` and `w̃' = ã b̃ z'` with `z, z'` central in `M`.
- `F_s`, `F'_s` and `F''_s` are same-Levi families (`SameLeviFamily`) for
  `π_s`, `ãπ_s` and `b̃ãπ_s`: one operator `F_s(Q, Q') : I_Q(π_s) → I_{Q'}(π_s)`
  for each ordered pair of parabolic decompositions with Levi factor `M`. In the
  intended application `F_s(Q, Q') = R_{Q'|Q}(π_s, ψ_s)` is Arthur's normalized
  same-Levi operator `r_{Q'|Q}(ψ_s)^{-1} J_{Q'|Q}(π_s)`.
- `κ₁, κ₂, κ₃ : ℂ → ℂ` are scalar functions.

## The statement

Assume `w̃ = 1` and `w̃' = 1`, and that for every `s` in a punctured
neighbourhood of `0`:

1. `F_s` and `F'_s` are multiplicative (`SameLeviFamily.Multiplicative`, Arthur
   (2.3.9)) and `F_s(Q, Q)` and `F'_s(Q, Q)` are the identity;
2. `F'_s` is the conjugate of `F_s` by `ã`, and `F''_s` is the conjugate of `F'_s`
   by `b̃` (`SameLeviFamily.Conjugates`);
3. the left-translation cocycle relations `LiftProduct.LeftCocycle` hold for `p`
   on `π_s` with the scalars `κ₁(s), κ₂(s)`, and for `p'` on `ãπ_s` with
   `κ₂(s), κ₃(s)`, in both cases with the scalar `1` for the product lift. Since
   `w̃ = 1`, the relation for `p` says that `κ₂ L(b̃) ∘ κ₁ L(ã)` is the left
   translation by `1`, up to the identification `p.cast` of `b̃ãπ_s` with
   `w̃π_s`; likewise for `p'`;
4. `e(s) R(s) f = κ₁(s) L(ã) ∘ F_s(D, ã⁻¹Dã) f` for every section `f`, that is,
   `e(s) R(s)` is `ã.normalizedOperator (π s) (F s) (κ₁ s)`;
5. `R'(s) g` and `κ₂(s) L(b̃) ∘ F'_s(D, b̃⁻¹Db̃) g`
   (`b.normalizedOperator (ã.act (π s)) (F' s) (κ₂ s)`) are the same function on
   `G` for every section `g`. They are compared as functions because the second
   lies in the induction of `b̃ãπ_s`, which equals `π_s` only up to an
   identification of representations.

Then, on a punctured neighbourhood of `0`, `R'(s) (e(s) R(s) f) = f` for every
section `f` of `I_P(π_s)` and `e(s) R(s) (R'(s) g) = g` for every section `g` of
`I_P(ãπ_s)`.

## Why the conclusion should hold

Under hypotheses 1–3, `NormalizedInverseStatement` applies twice. For `ã`
followed by `b̃` on `π_s` it gives that `κ₂ L(b̃) ∘ F'_s` undoes
`κ₁ L(ã) ∘ F_s`. With hypotheses 4 and 5 this is the identity
`R'(s) ∘ e(s) R(s) = 1`. For `b̃` followed by `ã` on `ãπ_s` it gives a left
inverse `T` of `R'(s)`: `T` applies `κ₃ L(ã) ∘ F''_s` after the identification
of `I_P(π_s)` with `I_P(b̃ãπ_s)`. Then `T = T ∘ R'(s) ∘ e(s) R(s) = e(s) R(s)`,
so `e(s) R(s) ∘ R'(s) = T ∘ R'(s) = 1`.

## Sources

- J. Arthur, *The endoscopic classification of representations: orthogonal and
  symplectic groups*, AMS Colloquium Publications 61, 2013. Proposition 2.3.1,
  printed p. 83, (2.3.9): multiplicativity of the normalized same-Levi
  operators, whose case `Q'' = Q` gives `R_{Q|Q'} R_{Q'|Q} = 1`.
- C. P. Mok, *Endoscopic classification of representations of quasi-split
  unitary groups*, arXiv:1206.0882v5. Proposition 3.3.1, printed p. 54, (3.3.7).
- H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin, *Local
  intertwining relations and co-tempered A-packets of classical groups*,
  arXiv:2410.13504v3 (AGIKMS). §1.7, printed pp. 23–24: the normalized operator
  `R_P(w, π_λ, ψ_λ) = r_P(w, ψ_λ)^{-1} J_P(w, π_λ)`. Proof of Theorem 6.5.1,
  Steps 3–4, printed pp. 115–117: the operator for the reflection `w_u` and the
  twist `π_GL|·|^s ⊠ π_0`.

## What remains external

The statement is a reduction. It assumes Arthur's relations for the same-Levi
families (hypotheses 1–3) at the parameters `s` near `0`. It also assumes the two
identifications 4 and 5 of the given operators with the normalized operators of
the lifts. In the intended application hypothesis 4 is the comparison of
normalizations: if `R(s) = r(s)^{-1} J_P(w, π_s)` and
`F_s(D, ã⁻¹Dã) = r_A(s)^{-1} J_{ã⁻¹Dã|D}(π_s)` with Arthur's normalizing factor
`r_A`, the decomposition `J_P(w, π) = L(w̃) ∘ J_{w^{-1}P|P}(π)` of
`WeylDecompositionStatement` (module
`Langlands.Endoscopy.GenericIntertwining.WeylDecompositionStatement`) gives
hypothesis 4 with `e(s) = κ₁(s) r(s) / r_A(s)` on the region of convergence, and
meromorphic continuation carries it to a punctured neighbourhood of `0`. This
file does not state that derivation.
