# Simultaneous lifting of sections on disjoint truncated discs

In `Langlands.AlgebraicGeometry.CurveTruncatedDiscProof`, the theorems `restriction` and
`uniformRestriction` prove [RestrictionStatement and UniformRestrictionStatement](CurveTruncatedDisc.md).
The key point is that prescribing values on `n` disjoint discs of length `N` costs `nN`
in the degree bound. The proof first constructs an invertible ideal `J` of degree `-nN`
through whose zero scheme all the discs factor. Containment of `J` in the kernels of
the disc maps suffices for the argument.

## The divisor of the centres

Let `Y` be a smooth proper curve over `K` and let `δ_j` be the given closed immersions over
`K` from `truncatedDisc K N = Spec (K⟦t⟧/(tᴺ))`. The theorem `restriction` constructs an
effective divisor `E` as follows.

* When `N = 0`, the quotient is the zero ring, so the discs are empty. Take `E = 0`
  and `J = 𝒪_Y` by `Divisor.idealSheaf_zero`.
* When `N > 0`, every prime of the quotient is `(t)` by `eq_span_X_of_isPrime`. The
  constant coefficient map gives a section `Spec K ⟶ truncatedDisc K N` over `K`.
  Thus the unique point maps to a closed point `y_j` of degree one by closedness of
  the immersion and `Scheme.Hom.degreeOver_eq_one_of_comp_eq_id`. Set `E = ∑_j N · y_j`.
  Its degree is `nN`, including when the family is empty.

For positive `N` the nilradical of the ring of sections on every open of the disc has
zero `N`-th power. Indeed, the open is empty or the whole disc, and `(t)ᴺ = 0` in the
quotient (`nilradical_Γ_pow_eq_bot`). A function vanishing at `y_j` pulls back to a
nilpotent function, since the support of `ker δ_j` lies in `{y_j}`. This gives the ideal
inclusion `I(y_j)^N ≤ ker δ_j` on affine opens of `Y` in `vanishingIdeal_pow_le_ker`.
The product formula for divisor ideals now yields `J = Divisor.idealSheaf E ≤ ker δ_j`
for every `j`.

The ideal is invertible by `Divisor.isInvertible_idealSheaf`. The formulas
`Divisor.degree_dual_toModules_idealSheaf` and `Modules.degree_dual` give `deg J = -nN`.
The subscheme `Z = V(J)` is finite over `K` by `IdealSheafData.IsInvertible.isFinite_subschemeι_comp`,
so it is affine.

## Combining the prescribed sections on the affine subscheme

In `exists_lift_of_le_ker`, write `ι` for the inclusion of `Z` in `Y`. The lemma works for
any finite family of affine schemes `T_j` with pairwise disjoint closed immersions `δ_j`
factoring through `ι`, and any quasi-coherent `M` on `Y` satisfying `H¹(Y, J ⊗ M) = 0`.
Each factor `ε_j` from `T_j` to `Z` is a closed immersion, hence the homomorphism from
`Γ(Z, 𝒪)` to `Γ(T_j, 𝒪)` is surjective.

1. For an affine morphism between affine schemes with surjective map on global functions,
   `surjective_sectionPullbackLE_top` lifts sections of the pullback of a quasi-coherent
   module. By `Langlands.Scheme.Modules.pullbackTensorMap_bijective`, such sections are sums
   of tensors of functions with sections. Lift each function to the base and multiply it
   into the corresponding section. Applying this to `ε_j` and `ι^* M` gives a lift `t_j`
   on `Z` of each prescribed section `m_j`.
2. The kernels of the maps on global functions are pairwise comaximal. The supports of
   the defining ideals of the `T_j` in `Z` are disjoint, so each pair of ideals sums to
   the unit ideal on the affine scheme `Z`. The Chinese remainder argument produces
   functions `e_j` on `Z` restricting to one on `T_j` and to zero on all other `T_k`.
3. By additivity and compatibility of pullback with scalar multiplication,
   `t = ∑_j e_j t_j` restricts to `m_k` on each `T_k`. The pullback isomorphisms for
   composition and equality of morphisms identify these restrictions with those for `δ_k`.

## Lifting from the subscheme to the curve

The scheme `Y` is noetherian of dimension at most one by `isNoetherian_of_locallyOfFiniteType`
and `topologicalKrullDim_le_of_smoothOfRelativeDimension`. In
`surjective_sectionPullback_of_isClosedImmersion`, the unit `M ⟶ ι_* ι^* M` is an
epimorphism with kernel the image of `J ⊗ M ⟶ M`, by `Scheme.Modules.closedImmersion_unit_quotient`.
That image is a quotient of `J ⊗ M`. Its first cohomology vanishes by
`CurveUniformVanishing.subsingleton_H_one_of_epi`, which uses vanishing of second
cohomology on `Y`. This argument requires no flatness assumption on `M`.

Now `Scheme.Modules.surjective_app_g_of_subsingleton` gives surjectivity on global sections.
The proof transports the unit from the tensor pullback adjunction to the usual pullback
adjunction by uniqueness of left adjoints. Thus `t` lifts to a global section of `M` with
all the prescribed pullbacks.

## One bound over all field extensions

`uniformRestriction_of` takes `d₀` from [uniform vanishing](CurveUniformVanishingProof.md)
for the locally free module `F` of rank `r` on the smooth proper geometrically connected
curve `X/k`. For any field extension `K/k`, apply `restriction` to the discs on `X_K`.
If `L` is invertible with `deg L ≥ d₀ + nN`, then `deg (L ⊗ J) = deg L - nN ≥ d₀` by
`Modules.degree_tensorObj`. Uniform vanishing gives `H¹(X_K, F_K ⊗ (L ⊗ J)) = 0`.
Symmetry and associativity identify this tensor product with `J ⊗ (F_K ⊗ L)`, so the
lifting property applies to the quasi-coherent module `F_K ⊗ L`. The theorem
`uniformRestriction` supplies `restriction` and `CurveUniformVanishing.uniformVanishing`
as the two inputs. The same `d₀` works for every extension, line bundle and disc family.

## Origin

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), proof of Proposition 5.7.2, p. 103, uses surjectivity of restriction from the
Hitchin base to a product of truncated local values. The result here isolates the curve
argument for a common truncation length `N`. The paper allows individual lengths `N_i`.
The registered source is `ngo-2010-fundamental-lemma-published` (PDF SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
