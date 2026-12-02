# Descent along a smooth surjective Abel difference map

The module `Langlands.AbelianScheme.CurveAbelDifferenceQuotientReduction`
defines and proves the following implication in `Langlands.AbelianScheme`.

```lean
def CurveAbelDifferenceQuotientReductionStatement : Prop :=
  CurveAbelDifferenceSmoothStatement.{u} → CurveAbelDifferenceQuotientStatement.{u}

theorem curveAbelDifferenceQuotientReduction :
    CurveAbelDifferenceQuotientReductionStatement.{u}
```

Let `C` be a smooth proper geometrically connected curve over a field `k`,
and let `J` represent `Pic⁰_{C/k}`. If the Abel difference map
`α : H ×_k H ⟶ J` is smooth and surjective for the Hilbert schemes `H` of
degree `d ≥ d₀`, the same `d₀` works for the quotient property. Every
morphism `Ψ : H ×_k H ⟶ Z` to a separated `k`-scheme that is constant on
geometric fibres in the sense of `CurveAbelDifferenceQuotientStatement`
factors through `α`. The theorem has universe parameter `u` and uses only
`propext`, `Classical.choice` and `Quot.sound`.

## Split divisors and Picard classes

The auxiliary declarations lie in `Langlands.AbelianScheme.CurveAbelDifferenceQuotient`.

- `idealDualClass I hI` gives the class in `Pic X` of the dual of an
  invertible ideal sheaf `I` on `X`. For the effective Cartier divisor `D`
  cut out by `I`, this is the class of `𝒪_X(D)`. `idealDualClass_congr`
  transports the class along equality of ideal sheaves.
- `idealDualClass_mul` shows that the dual class of `I J` is the product
  of the dual classes of `I` and `J`. The package lemma
  `IdealSheafData.IsInvertible.nonempty_toModules_iso_dual_tensorObj_mul`
  gives `I ≅ Jᵛ ⊗ (I J)`. Passing to `Pic X` gives `[I] = [J]⁻¹ [I J]`,
  and inverting gives the product identity. `idealDualClassHom X` packages
  this map as a monoid homomorphism on the submonoid `invertibleIdeals X`.
  Applying `map_prod` and coercing the submonoid product to an ideal sheaf
  gives `idealDualClass_prod`.
- `abelClass_eq_prod` applies `idealDualClass_prod` to a split Hilbert divisor
  whose ideal sheaf is the product of the graph ideals of points `xᵢ`. Its
  class is the product of the classes `abelClass c (curveGraphDivisor c (x i) (hx i))`.
- `exists_fiberPowerGraphSum_eq_prod` expands `fiberPowerGraphSum c p`,
  for `c : C ⟶ Spec k` separated and a `T`-point `p` of the fibre power
  `C^d`, as the product of the graph ideals of its coordinates. The induction
  extends the family by the last coordinate using `Fin.snoc` and splits the
  product using `Fin.prod_univ_castSucc`.
- `exists_eq_prod_of_isAlgClosed` splits each `K`-point of `H` over an
  algebraically closed extension `K` of `k`. The iterated addition map
  `C^d ⟶ H` from `exists_iteratedAddition_hilbertPresheaf_curve` is finite
  and surjective, so its fibre over the given `K`-point is a nonempty finite
  `K`-scheme. The proof takes a closed point of the fibre using its Jacobson
  property and uses `pointOfClosedPoint` to obtain a `K`-point. This yields
  a lift to `C^d` whose graph product is the given divisor.
- `toSheafify_app_injective_of_isAlgClosed` proves injectivity of the fppf
  sheafification unit on sections over `Spec K` for algebraically closed
  `K`. Two sections with equal images agree on a covering sieve by
  `Presheaf.equalizerSieve_mem`. This sieve contains a locally finitely
  presented morphism `W ⟶ Spec K` with `W` nonempty, given by
  `Scheme.exists_flat_mem_of_mem_fppfTopology_over`. A closed point again
  gives a section of this morphism, so the sieve contains the identity.

By `lift_comp_curveAbelDifferenceMap`, the image under `α` of a pair of
Hilbert points is the point of `J` classifying `𝒪(D) ⊗ 𝒪(E)⁻¹` after fppf
sheafification. In `comp_eq_of_isAlgClosed`, two pairs over `Spec K` with
the same image therefore have equal difference classes in `Pic (C_K)`,
by injectivity of the representing equivalence and the sheafification unit.
Splitting all four divisors and applying `abelClass_eq_prod` puts the
class equality in the form required by the hypothesis on `Ψ`.

## Proof of descent

For `d ≥ d₀`, smoothness and surjectivity of `α` supply the flatness,
surjectivity and local finite presentation of its underlying scheme map.
Mathlib's `Mathlib.AlgebraicGeometry.Sites.Fpqc` gives `EffectiveEpi` for
such a map. Its two projections from the relation scheme
`R = (H ×_k H) ×_J (H ×_k H)` must induce equal composites with `Ψ`.

The theorem `smoothOfRelativeDimension_of_representableBy_hilbertPresheaf`
shows `H` is smooth over `k`. Smoothness is preserved by base change and
composition, so `R` is smooth over `k` and hence reduced by
`isReduced_of_smooth`. Since `Z` is separated over `k`, Mathlib's
`ext_of_fromSpecResidueField_eq` reduces equality on `R` to equality at
every residue field. For a point `p` of `R`, extend `κ(p)` to its algebraic
closure `K`, with the `k`-algebra structure induced by `p`. The two lifts
of `Spec K` to `H ×_k H` from the projections agree after `α`, so
`comp_eq_of_isAlgClosed` gives agreement after `Ψ`. The map
`Spec K ⟶ Spec κ(p)` is dominant, and
`ext_of_isDominant_of_isSeparated` gives equality on `Spec κ(p)`.

Any two scheme maps that agree after `α` factor as a pair through `R`.
`EffectiveEpi.desc` now gives `f` with `α ≫ f = Ψ` on underlying schemes.
The equation over `Spec k` for `f` follows by cancelling the epimorphism
`α`. For split divisors over an arbitrary test scheme, `abelClass_eq_prod`
identifies the section `L` in the quotient statement with
`curveDivisorDifference c D E`. Applying `lift_comp_curveAbelDifferenceMap`
and then `α ≫ f = Ψ` gives the required identity on that test scheme.

## Mathematical origin

The fppf descent argument follows the outline in
`CurveAbelDifferenceQuotientStatement.md`. Its geometric input is
`CurveAbelDifferenceSmoothStatement`, whose source is the large-degree
smoothness of the Abel map in J. S. Milne, *Jacobian varieties*, Remark 5.6(c)
(PDF p. 19, `milne-jacobian-varieties-1986-author-2021`). The Hilbert
presheaf, the Picard functor and class `abelClass`, and the iterated
addition map `C^d ⟶ H` are those of the pinned `weil-conjectures` package.
