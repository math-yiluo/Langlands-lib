# Induction in stages for normalized parabolic induction

`InductionInStagesStatement` says: for every linear real reductive group
`R : RealReductiveGroup 𝔸 G`, every parabolic pair `P` of `R` with Langlands
decomposition `M_P A_P N_P`, and every parabolic pair `Q` of the zero Levi
`P.zeroLevi` (a real reductive group with Langlands decomposition `M_Q A_Q N_Q`
inside `M_P`), the proposition `HasParabolicInductionInStages P Q` holds.

`HasParabolicInductionInStages P Q` (module
`Langlands.Representation.RealReductive.InductionBasicStatement`) asks for a
parabolic pair `P'` of `R` with:

- a linear isomorphism `eA : 𝔞_Q × 𝔞_P ≃ 𝔞'` with `eA (X, Y) = X + Y` in `𝔸`, and a
  group isomorphism `eM : M_Q ≃ M'` that is the identity in `G`;
- split subgroup `A' = A_Q A_P` and nilradical subgroup `N' = N_Q N_P` in `G`
  (subgroups of `M_P` seen in `G` through the inclusion);
- half-sum of positive roots `ρ'` restricting to `ρ_Q` on `𝔞_Q` and to `ρ_P` on
  `𝔞_P`;
- for every unitary Hilbert representation `σ` of `M_Q` and exponents
  `νQ ∈ 𝔞_Q*_ℂ`, `νP ∈ 𝔞_P*_ℂ`: a representation `σ'` of `M'` with a unitary
  isomorphism `U : σ ≅ σ'` intertwining along `eM`, an exponent `ν'` with
  `ν'(eA (X, Y)) = νQ(X) + νP(Y)`, and an isometric isomorphism
  ```
  e : Ind_P(Ind_Q(σ ⊗ e^{νQ}) ⊗ e^{νP}) ≅ Ind_{P'}(σ' ⊗ e^{ν'})
  ```
  of Hilbert spaces that intertwines the actions of `G`. For every smooth vector `f` of
  the right side there is a smooth vector `F` of the left side with `e F = f`, and
  for every `g ∈ G` the vector `F(g)` is (the class of) a smooth vector `F_g` of
  `Ind_Q(σ ⊗ e^{νQ})` with `U (F_g(m)) = f(g m)` for `m ∈ M_P`.

The statement is clause (b) of `InductionBasicStatement` without its hypothesis
that `R` is of inner type, so it implies that clause.

## Source

Knapp, *Representation Theory of Semisimple Groups: An Overview Based on
Examples* (1986), Chapter VII, §2, printed p. 171, formula (7.5): for parabolic
subgroups `MAN` of `G` and `M_* A_* N_*` of `M`, there is a canonical
norm-preserving equivalence
```
ind_{MAN}^G(ind_{M_*A_*N_*}^M(σ ⊗ exp ν_* ⊗ 1) ⊗ exp ν ⊗ 1)
  ≅ ind_{M_*(A_*A)(N_*N)}^G(σ ⊗ exp(ν_* + ν) ⊗ 1),
```
valid also when the inner induced representation is not irreducible unitary. In
Knapp's remark the equivalence carries `F(g, m)` to `F(g, 1)`, which is the
relation `U (F_g(m)) = f(g m)` above. Knapp works with a linear connected reductive
group. The statement here is made for every `RealReductiveGroup`, without an
inner-type or connectedness hypothesis.
