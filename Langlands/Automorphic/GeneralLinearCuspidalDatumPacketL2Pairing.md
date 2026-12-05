# Canonical `L²` pairings of continuous automorphic functions on `GL_{r+1}`

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumPacketL2Pairing` works in the namespace
`Langlands.Automorphic.DiscreteHeckeIsolation`. It computes the inner product of canonical
`L²([GL_{r+1}])` between the classes of two continuous functions on
`GL_{r+1}(F) \ GL_{r+1}(𝔸)`. The inner product is an integral over the norm-one rational quotient
`GL_{r+1}(F) \ GL_{r+1}(𝔸)^1`. For the pseudo-Eisenstein packets of two cuspidal data, it is the
integral of the function `cuspidalDatumPacketPairing` of the module
`Langlands.Automorphic.GeneralLinearCuspidalDatumPacketGram`. That module computes this integral
as a Weyl sum of contour integrals, so the two modules together express the `L²` inner product of
two datum packets by that formula.

## Setting and notation

`F : Type` is a number field and `GLG` is the group scheme `GL_{r+1}` over `F`.

- `canonicalMeasure F GLG` is the measure on the canonical quotient
  `[GL_{r+1}] = A_G GL_{r+1}(F) \ GL_{r+1}(𝔸)`, where `A_G` is the positive split centre (module
  `Langlands.Global.AdelicRestrictionSplitCentreCanonical`).
  It is the image of the Haar measure `normOneRationalQuotientHaarMeasure F GLG` of the norm-one
  rational quotient under the map `normOneToQuotient` induced by the inclusion. Canonical
  `L²([GL_{r+1}])` is `Lp ℂ 2 (canonicalMeasure F GLG)`.
- `ContinuousRationalFunctions F (r + 1)` is the space of continuous left `GL_{r+1}(F)`-invariant
  functions on the matrix group `GL_{r+1}(𝔸)`, with evaluation map
  `ContinuousRationalFunctions.evaluate F (r + 1)`.
- `adelicHomeomorph F (r + 1)` identifies the adelic scheme points of `GL_{r+1}` with the matrix
  group. For a coset `q` of the norm-one rational quotient, `q.out.val` is the adelic point of the
  chosen norm-one representative of `q`.
- `IsCanonicalGeneralLinearFormClass F r y f` (module
  `Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationStatement`) says that
  `y ∈ Lp ℂ 2 (canonicalMeasure F GLG)` is the class of `f`. Precisely, after transport to the
  positive quotient of the canonical split component by `canonicalL2Equiv`, `y` agrees almost
  everywhere with a continuous function `h` on that quotient whose pullback to the adelic points,
  transported to the matrix model, is `f`.

## Main declarations

- `normOneRationalPairing F r f f'` (a definition): for `f`, `f'` in
  `ContinuousRationalFunctions F (r + 1)`, the integral over `q` in the norm-one rational
  quotient, for `normOneRationalQuotientHaarMeasure F GLG`, of

  `conj (f (adelicHomeomorph F (r + 1) q.out.val)) * f' (adelicHomeomorph F (r + 1) q.out.val)`,

  where `f` and `f'` stand for their evaluations. As for every Bochner integral, the value is `0`
  when the integrand is not integrable.
- `normOneToQuotient_ae_eq_of_isCanonicalGeneralLinearFormClass`: if `y` is the class of `f`, then
  `q ↦ y (normOneToQuotient F GLG _ _ q)` agrees almost everywhere on the norm-one rational
  quotient with `q ↦ f (adelicHomeomorph F (r + 1) q.out.val)`.
- `inner_eq_normOneRationalPairing`: if `y` is the class of `f` and `y'` is the class of `f'`, then
  `inner ℂ y y' = normOneRationalPairing F r f f'`. The inner product of `Lp ℂ 2` is
  conjugate-linear in its first argument, and so is the pairing.
- `inner_eq_integral_cuspidalDatumPacketPairing`: let `d : Fin k → ℕ` and `d' : Fin k' → ℕ` with
  `hd : ∑ j, (d j + 1) = r + 1` and `hd' : ∑ j, (d' j + 1) = r + 1`. Let
  `φ ψ : AdelicGL F (r + 1) → ℂ`, `h₀ : ℝ^k → ℂ` and `h₀' : ℝ^{k'} → ℂ`. Suppose `y` is the class
  of `f` and `y'` the class of `f'`, and that `f` and `f'` evaluate everywhere to the
  pseudo-Eisenstein packets `cuspidalDatumPacket d hd φ h₀` and `cuspidalDatumPacket d' hd' ψ h₀'`.
  Then

  `inner ℂ y y' = ∫ q, cuspidalDatumPacketPairing d hd d' hd' φ ψ h₀ h₀' q
  ∂normOneRationalQuotientHaarMeasure F GLG`.

  The integrand is the packet of `ψ` times the complex conjugate of the packet of `φ` at the
  chosen representative. No hypothesis on `φ`, `ψ` is needed beyond the existence of the
  continuous functions `f`, `f'` with these values.

The module does not prove that datum packets are continuous, left `GL_{r+1}(F)`-invariant or
classes of canonical `L²`. These facts enter only through `f`, `f'` and the class hypotheses.

## Proofs

**Almost-everywhere identification.** The class hypothesis gives a continuous function `h` on the
positive quotient `PositiveRationalQuotient F GLG (canonicalTorus F GLG) (canonicalComponent F GLG)`,
the identity `continuousGeneralLinearEquiv F (r + 1) (positiveQuotientContinuousPullback h) = f`,
and the almost-everywhere equality of `(canonicalL2Equiv F GLG).symm y` with `h`.

1. The canonical subgroup is the positive image of the canonical split component
   (`canonicalSubgroup_eq_imageSubgroup`). The resulting identification
   `e = quotientMeasurableEquiv F GLG _` of the positive quotient with the canonical quotient is
   measure preserving (`measurePreserving_quotientMeasurableEquiv`).
2. `canonicalL2Equiv` is the `L²` transport along `e`, so `coeFn_quotientL2Equiv` gives
   `y =ᵐ ((canonicalL2Equiv F GLG).symm y) ∘ e.symm`. Composing the almost-everywhere equality with
   `h` along the measure-preserving map `e.symm` gives `y =ᵐ h ∘ e.symm` for `canonicalMeasure`.
3. `canonicalMeasure` is by definition the image of the norm-one Haar measure under
   `normOneToQuotient`, which is measurable (`measurable_normOneToQuotient`). Pulling back along it
   (`ae_eq_comp`) gives `y ∘ normOneToQuotient =ᵐ h ∘ e.symm ∘ normOneToQuotient` on the norm-one
   quotient.
4. Pointwise, `e.symm (normOneToQuotient q) = normOneToPositiveQuotient q`
   (`quotientMeasurableEquiv_normOneToPositiveQuotient`). Writing `q` as the class of `q.out`,
   `h (normOneToPositiveQuotient q)` is the value of the pullback of `h` at `q.out.val`. By
   `evaluate_continuousGeneralLinearEquiv_at_point` (module
   `Langlands.Automorphic.GroupSchemeFiniteLevel`) this is the value of `f` at
   `adelicHomeomorph F (r + 1) q.out.val`.

**Inner product.** `MeasureTheory.L2.inner_def` writes `inner ℂ y y'` as the integral of
`inner ℂ (y c) (y' c)` over the canonical quotient. Since `canonicalMeasure` is an image measure,
`integral_map` turns it into an integral over the norm-one quotient of the composites with
`normOneToQuotient`. By the identification above for `y` and for `y'`, and by
`inner ℂ a b = conj a * b` on `ℂ` (`RCLike.inner_apply` and commutativity), the integrands agree
almost everywhere with that of `normOneRationalPairing` (`integral_congr_ae`).

**Datum packets.** After `inner_eq_normOneRationalPairing`, the hypotheses on `f` and `f'` rewrite
the integrand of `normOneRationalPairing` pointwise. It becomes the integrand of
`cuspidalDatumPacketPairing` up to the order of the two factors.

## Sources

The module is Library-internal. It relates the canonical `L²` space of the Library, defined on the
quotient by the positive split centre, to integrals over the norm-one rational quotient. These are
the integrals of the Gram identity in `Langlands.Automorphic.GeneralLinearCuspidalDatumPacketGram`.
In C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
§II.1, printed p. 645 (`moeglin-waldspurger-1989-residual-spectrum`), the contour formula is
identified with the `L²` scalar product `⟨A' φ', A φ⟩` of pseudo-Eisenstein series by Langlands'
lemma 4.6 (ii). The source works in the space `L²_χ` attached to a fixed unitary central character
`ξ` and a class `χ` of cuspidal data. Its Hermitian products are linear in the right argument,
while the Lean `inner ℂ y y'` is conjugate-linear in its first argument `y` and linear in `y'`.
The present module identifies the inner product of the canonical `L²` space of the Library, on
the quotient by the positive split centre, with the integral over the norm-one rational quotient.
It does not compare this space with `L²_χ`.
