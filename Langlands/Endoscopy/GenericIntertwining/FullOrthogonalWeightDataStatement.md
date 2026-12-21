# The weight data of the full even orthogonal group

`FullOrthogonalWeightDataStatement` is the analogue for the full orthogonal group `O_{2m+2}` of
the even orthogonal clause of [ClassicalWeightDataStatement](ClassicalWeightDataStatement.md).
It states the two properties that make the frame weight data of
[ClassicalWeightData](ClassicalWeightData.md) compute Arthur's normalizing factors on the
standard Levi subgroups of `O_{2m+2}`. The normalizing factor is that of J. Arthur, *The
endoscopic classification of representations: orthogonal and symplectic groups*, AMS
Colloquium Publications 61 (2013), §2.3, (2.3.2) and (2.3.3), p. 80, in the form that Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, §1.7, pp. 24–25, give it for the full orthogonal
groups. This file states the theorem and does not prove it.

## Setting

Let `F` be a p-adic field with residue cardinality `q_F`, `d` a unit of `F`, and `K ⊇ F` a
field of characteristic zero containing a square root `ρ` of `d`. The group is
`ClassicalTits.Even.fullPoints m d`. Its standard parabolic subgroups are
`fullParabolic hf F t` for the standard flags `t`, where
`hf : ClassicalTits.Even.FullParabolicStatement` provides their semidirect decompositions. The
group is read through the frame `Even.fullFrame m d ρ hρ`, which reads both components; its
connected component is `SO_{2m+2}`.

For a standard flag `s`, write `M = fullM s` and `M°` for its identity component. The Levi datum
is the published `Even.fullLevel s ρ`. It is the Levi datum `Even.level s ρ` of `M°`, with the
flag `extended` recording whether `M` contains the reflection `ε`. Its split centre is the
split centre `A_{M°}` of `M°`. The block valuation is `fullOrthogonalBlockValuation hf F s`
(module [FullOrthogonalBlockValuation](FullOrthogonalBlockValuation.md)).

## The two clauses

1. **Exponents.** For every uniformizer `ϖ` of `F` there are block characters `wt` with
   `ExponentsMatch (fullFrame m d ρ hρ) (Even.fullLevel s ρ)
   (fullOrthogonalBlockValuation hf F s) q_F q_F ϖ wt`, where `ϖ` enters through its image in
   `K`. Then the twist `π ⊗ q_F^{-∑_i s_i H(m)_i}` of the block valuation is `π_{λ_s}` with
   `λ_s = ∑_i s_i wt_i`, and `blockExponent wt β s` is `⟨λ_s, β⟩`.
2. **Partition.** `WeightPartition` holds for `M` among the parabolic subgroups of `O_{2m+2}`
   with Levi factor `M`, for the family `fun t => fullParabolic hf F t`.

With both clauses, `normalizingFactor_frameWeightData` gives Arthur's (2.3.3) for `O_{2m+2}`.
The normalizing factor `r_{Q'|Q}(φ_λ)` of the frame weight data is then the product of the
rank-one factors over the weights of `ρ^∨_{Q'|Q}`.

## How the full group enters

The weights are the restrictions of the coroots to `A_{M°}`. This follows AGIKMS §1.7, p. 25,
where `ρ_{w^{-1}P'|P}` is the adjoint representation of `ᴸM°` (not of `ᴸM`) on
`Ad(w̃)^{-1} n̂' / (Ad(w̃)^{-1} n̂' ∩ n̂)`. The parameter is still `λ ∈ a*_{M,ℂ}`, and `ψ_λ` is
the twist of `ψ` by a cocycle with values in `Z(M̂°)` that corresponds to the character
`m ↦ e^{⟨H_M(m), λ⟩}` of `M°`.

The full group enters through the frame, which reads `ε`. In the split coordinates, `ε` is the
exchange of the two middle axes (`EpsilonStatement`). It lies in `M` exactly when
`(Even.fullLevel s ρ).extended` holds, that is, when `s` has no wing or its last cut is `m`.
Let `H` be a subgroup containing `ε`, and let `y` be a cocharacter whose last coordinate is
`a`, so that its exponents at the two middle axes are `a` and `-a`. If `NonnegativeOn` holds for
`y` on `H`, the two nonzero middle entries of `ε` give `-a ≤ a` and `a ≤ -a`, so `a = 0`. If
`CentralIn` holds for `y` on `H`, the torus of `y` commutes with `ε`, which again forces
`a = 0`. Hence, when `M` contains `ε`:

- positivity on a parabolic subgroup `Q ∈ P(M)` is tested only by cocharacters of
  `A_M = (A_{M°})^ε`. So the two coroots `e_I ± e_last` are positive on `Q` together;
- a root Levi subgroup `L ⊇ M` also contains `ε`, so the orthogonality condition of
  `leviWeights` is tested only by cocharacters of `A_M` central in `L`;
- the set `P(M)` and the separating root Levi subgroups are those of `O_{2m+2}`. They are
  computed in the group and do not depend on the frame.

The case where `A_M ≠ A_{M°}` arises when `d` is a square, `s` has no wing and its last cut is
`m`. Then `M` is `GL_{n_1} × ⋯ × GL_{n_k} × O_2`, and `M°` has the additional split factor
`SO_2 ≅ GL_1`. In AGIKMS this is the case `Z(M°) ≠ Z(M)` of Lemma 1.7.1, p. 24. The two
`A_{M°}`-weights `e_I ± e_last` are both weights of `n̂_Q`, and they restrict to the same
`A_M`-weight `e_I`. The sum of their two weight spaces is the `A_M`-weight space at `e_I`.
`L`-factors and `ε`-factors are multiplicative in direct sums. The block characters have last
coordinate `0` (see below), so the two exponents agree. So the product of the rank-one factors
over the `A_{M°}`-weights is the factor over the `A_M`-weights.

A root Levi subgroup that separates no two parabolic subgroups in `P(M)` contributes no factor:
`separatingLevis` keeps only the `L` with `Q.P ⊓ L ≠ Q'.P ⊓ L`. For example, take `d` a square
and `M = GL_{n-1} × SO_2`, which does not contain `ε`. Then `L = GL_{n-1} × O_2` contains `M`,
and `Q.P ⊓ L = M` for every `Q ∈ P(M)`.

## Expected block characters

The statement asserts only that block characters exist. As for `SO_{2m+2}`, the natural choice
gives a general linear block of `stableFlag s` the indicator vector of its coordinates and the
dual block its negative. The middle block gets zero. On the middle factor the block valuation
vanishes, since the determinant there is `±1`. So `λ_s` is trivial on the split middle factor
`SO_2` of `M°`. It is a character of `A_M`, as `λ ∈ a*_{M,ℂ}` requires.
