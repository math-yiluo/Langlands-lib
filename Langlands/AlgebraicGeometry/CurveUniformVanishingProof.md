# A degree bound for vanishing over every field extension

In `Langlands.AlgebraicGeometry.CurveUniformVanishingProof`, the theorem
`CurveUniformVanishing.uniformVanishing` proves [UniformVanishingStatement](CurveUniformVanishing.md).
Let `X` be a smooth proper geometrically connected curve over `k` and `F` a locally free
module of rank `r`. Choose an invertible module `P` over `k` for which `F ⊗ P` is generated
by finitely many global sections. The proof uses the bound

\[
 d_0 = 2g - 1 + \deg_k P,\qquad g = \operatorname{arithmeticGenus}_k X.
\]

Every extension `K/k` and every invertible `L` on `X_K` of degree at least `d₀` then
satisfy `H¹(X_K, F_K ⊗ L) = 0`. Choosing `P` before extending the field is what makes
this bound uniform.

## Choosing the twist

Smoothness of relative dimension one gives `topologicalKrullDim X ≤ 1` by
`topologicalKrullDim_le_of_smoothOfRelativeDimension`. The proper curve therefore admits
an ample invertible module `A` by `Modules.exists_isAmple_of_dim_le_one`. The rank
hypothesis gives local freeness, finite type and quasi-coherence of `F`. Applying
`Modules.exists_finite_generatingSections_tensorPow_of_isAmple` and taking the natural
number part of its threshold gives an integer power `P = A^{⊗ e}` with `e ≥ 0` and an
epimorphism `π` from a finite free module `𝒪_X^{⊕ I}` to `F ⊗ P`.

## Vanishing after base change

In `subsingleton_H_one_baseChange`, let `G` be pullback along `X_K ⟶ X` and set
`M = (G P)ᵛ ⊗ L`. Smoothness, properness and geometric connectedness persist under base
change. Smoothness gives geometric reducedness by
`SmoothReducedProof.geometricallyReduced_of_smooth`, so `baseChange_globalSectionsBijective`
gives `GlobalSectionsBijective K X_K`. The degree and genus formulas
`Modules.degree_tensorObj`, `Modules.degree_dual`, `Modules.degree_pullback` and
`arithmeticGenus_pullback` give

\[
 \deg_K M = \deg_K L - \deg_k P \ge 2g(X_K)-1.
\]

Thus `Modules.finrankH_one_eq_zero_of_degree` gives `H¹(X_K, M) = 0`. Pulling back `π`
and tensoring by `M` gives an epimorphism

\[
 \bigoplus_I M \longrightarrow (F_K\otimes P_K)\otimes(P_K^\vee\otimes L)
 \simeq F_K\otimes L.
\]

Pullback is a left adjoint and tensoring with `M` is an equivalence. Both preserve
coproducts and epimorphisms. The identifications use `Modules.pullbackObjUnitIso`,
`Modules.nonempty_pullback_tensorObj_iso` and `Modules.nonempty_tensorObj_dual_iso_unit`.
The source has vanishing `H¹` by `Modules.subsingleton_H_sigma`.

For the last step, `subsingleton_H_one_of_epi` applies to any epimorphism `φ` on a
noetherian scheme of dimension at most one. The long exact sequence places `H¹` of its
target between `H¹` of its source and `H²(ker φ)`. The latter vanishes by
`Modules.subsingleton_H_of_topologicalKrullDim_lt`, so `Modules.subsingleton_H_of_shortExact`
transfers vanishing from source to target. This applies to `X_K` by
`isNoetherian_of_locallyOfFiniteType` and the same dimension bound as for `X`.

## Origin

[Simultaneous lifting on discs](CurveTruncatedDiscProof.md) applies this result after
subtracting a divisor from the twist. This supplies the vanishing behind the interpolation
step in Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), proof of Proposition 5.7.2, p. 103. The choice of `P` and the explicit bound
above are part of the argument here. The registered source is
`ngo-2010-fundamental-lemma-published` (PDF SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
