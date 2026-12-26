# Arthur's projections of adjacent chambers agree on the common wall

This module is a lemma file. It is used by the proof of
`Langlands.Stabilization.Local.Archimedean.ArthurConstantIndependenceStatement` in
`ArthurCoefficientIndependence.lean`. Its main result is
`RealLeviDatum.homogeneousEvaluation_eq_of_adjacent`. Let `S` and `S'` be chambers of `𝔞_M` that
are adjacent along `v` (`Langlands.GMFamily.IsAdjacentAlong`), and let
`ν : A → ℂ` be linear with `ν(ι v) = 0`. Then for every degree `d` and every `Y ∈ U(𝔤)`,
$$\langle \mu_{S,d}(Y),\nu\rangle = \langle \mu_{S',d}(Y),\nu\rangle ,$$
where `μ_S(Y) = arthurProjection (D.P₁ S) D.A (D.V S) Y`. This is the compatibility condition for
the functions $\Lambda\mapsto\langle\mu_{P,d}(Y), i\Lambda\rangle$ to form a $(G,M)$-family.
`ArthurCoefficientIndependence.lean` uses this condition to prove the independence assertion of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.1.6,
printed p. 993. The hypothesis `hdec : ArthurDecompositionStatement` supplies a decomposition
for each $Y$ and asserts uniqueness of its $\mathrm{Sym}(\mathfrak a)$-component alone.

## Auxiliary facts

* Weights: `lie_mem_weightSup` says that brackets add weights. `lie_mem_orthCentralizer` and
  `orthCentralizer_anti` are basic facts about `orthCentralizer`. `weightSup_le_of_basis` says
  that `weightSup P ≤ M` once every weight basis vector `b i` with `P (χ i)` lies in `M`.
  `orthCentralizer_le_weightSup` says that the orthogonal centralizer of `A'` lies in the sum of
  the weight spaces vanishing at a point `t₀ ∈ A'`.
* `cartanSubspace`, `wallParabolic` and `negWeightSubalgebra` turn a subspace of `𝔥`, the space
  `𝔪₁(A') ⊕ 𝔲` and the space `𝔲̄` (defined in `ArthurCoefficientChambers.lean`) into Lie
  subalgebras.
* `homogeneousEvaluation_lift` uses the projection $\pi\colon\mathfrak a\to\mathfrak a'$
  along $v_A$ in $\mathfrak a=\mathfrak a'\oplus\mathbb C v_A$. If $\nu(v_A)=0$, then
  $\nu(a)=\nu(\pi a)$ for every generator $a$. The two algebra maps
  $\mathrm{Sym}(\mathfrak a)\to\mathbb C[X]$ given by $s\mapsto s(X\nu)$ and
  $s\mapsto(\mathrm{Sym}(\pi)s)(X\nu|_{\mathfrak a'})$ thus agree on generators and hence
  on all of $\mathrm{Sym}(\mathfrak a)$. Taking the coefficient of $X^d$ on both sides gives
  equality of the scalar homogeneous evaluations in degree $d$.
* `adjacent_root_cases`: across the common wall of adjacent chambers `S = posSet R p` and
  `S' = posSet R p'`, a root `ρ ∈ R` either agrees on `𝔞_M` with a multiple `τ v`, or has the same
  nonzero sign at `p` and at `p'`.

## The wall triple

For `v ≠ 0` in `𝔞_M` and a point `t` of the hyperplane `v^⊥`:

* `wallA hC v` is `A_Q`, the complex span of `ι(v^⊥)`, as a Lie subalgebra of `A`
  (`wallA_le`);
* `wallP₁ hC v t` is the orthogonal centralizer of `A_Q` plus the weight spaces with
  `Re ψ(ι t) > 0`;
* `wallV v t` is the sum of the weight spaces with `Re ψ(ι t) < 0`.

`wallCoeff v` and `wallProjection hC hv` split `A = A_Q ⊕ ℂ ι v`. The coefficient of `ι v` is
`B(z, ι v)/⟪v, v⟫`, and `wallProjection_spec` records the splitting.

`isArthurDecomposition_wall` takes a chamber `S = posSet R h` and a point `t ∈ v^⊥` satisfying:

* (positivity) every root positive at `h` is nonnegative at `t`;
* (wall regularity) every root vanishing at `t` vanishes on `v^⊥`.

Under these conditions, the Arthur decomposition of `Y` for `S` (from `hdec` and
`isCompl_chamber`) projects to an Arthur decomposition along
`(wallP₁ hC v t, wallA hC v, wallV v t)` with component `Sym(wallProjection) μ_S(Y)`. This is
`isArthurDecomposition_transfer` with `N = 𝔪₁(A_Q)`, the orthogonal centralizer of `A_Q`. Its
hypotheses are checked on the weight basis as follows.

* `D.P₁ S ⊆ wallP₁`. First, $\mathfrak m_1(A)\subseteq\mathfrak m_1(A_Q)$. Next, take a weight
  vector whose weight is a root `ρ` positive at `h`. If `ρ` is positive at `t`, the vector lies
  in `𝔲_Q`. If `ρ` vanishes at `t`, then by wall regularity it vanishes on `v^⊥`, so the vector
  commutes with `A_Q`; it is also `B`-orthogonal to `𝔥`. So it lies in $\mathfrak m_1(A_Q)$.
* `D.V S ⊆ 𝔪₁(A_Q) + wallV`, by the same argument applied to `-ρ`.
* `[wallV, 𝔪₁(A_Q)] ⊆ wallV`, because `𝔪₁(A_Q)` lies in the sum of the weight spaces that vanish
  at `ι t`.
* `ι v ∈ 𝔪₁(A_Q)`, because `𝔥` is abelian and `B(ι v, ι x) = ⟪v, x⟫ = 0` for `x ∈ v^⊥`.

## The comparison

Write `p` and `p'` for regular points of `S` and `S'`. Adjacency gives roots `α ∈ S` and
`β ∈ S'` restricting to `v` and `-v`. Hence `P₀ = ⟪v, p⟫ > 0` and `Q₀ = -⟪v, p'⟫ > 0`. Put
`t = Q₀ p + P₀ p'`, which lies in `v^⊥`. By `adjacent_root_cases`, `t` satisfies wall regularity,
and also positivity for both chambers. Therefore `isArthurDecomposition_wall` applies to `S` and
to `S'`. It gives two Arthur decompositions of `Y` along the same wall triple, with components
`Sym(wallProjection) μ_S(Y)` and `Sym(wallProjection) μ_{S'}(Y)`. The wall triple satisfies the
hypotheses of `ArthurDecompositionStatement` (`isCompl_spanOf`, `inf_weightSup_neg_eq_bot`), so
`hdec` makes the component unique and the two components are equal. `homogeneousEvaluation_lift`
then turns this equality into the equality of the values at `ν`.
