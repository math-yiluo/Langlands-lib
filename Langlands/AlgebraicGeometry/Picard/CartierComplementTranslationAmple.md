# Ampleness from symmetric translates of a Cartier complement

## The canonical section

Let `L` be a line bundle on a scheme `X` and `s` a global section.
`SectionZeroIdeal.mem_support_iff_not_mem_trivializationOpen` states that a
point lies in the support of the zero ideal of `s` exactly when it lies
outside the open where `s` generates `L`. The proof pulls back to the
residue field of the point. There a local frame shows that the point lies
in the support exactly when the pulled-back section is zero.

For an effective Cartier divisor `D` on `X`, the zero ideal of the
canonical section of `O_X(D)` is the ideal of `D`. Hence
`EffectiveCartierDivisor.trivializationOpen_canonicalSection` states that
if `U` is an open of `X` whose complement is the support of `D`, then the
canonical section generates `O_X(D)` exactly on `U`.

## The ampleness criterion

`CartierComplementTranslationAmpleStatement` is the following criterion.
Let `X` be a quasi-compact separated scheme, `D` an effective Cartier
divisor on `X`, and `U` an affine open of `X` whose complement is the
support of `D`. Suppose that for every point `x` of `X` there are an
automorphism `t` of `X` and an integer `n > 0` such that

- `t(x)` and `t⁻¹(x)` both lie in `U`, and
- there is an isomorphism of line bundles
  `(t^* O_X(D))^{⊗ n} ⊗ ((t⁻¹)^* O_X(D))^{⊗ n} ≅ O_X(D)^{⊗ (n + n)}`.

Then `O_X(D)` is ample.

`EffectiveCartierDivisor.isAmple_of_symmetric_translates` proves the
criterion. The Library's predicate `LineBundle.IsAmple` asks that `X` be
quasi-compact, which is a hypothesis here. It also asks that every point
lie in the generation open of a section of a positive tensor power of the
bundle whose whole generation open is affine. Fix `x` and take `t` and `n`
as above. The pullbacks of the canonical section along `t` and `t⁻¹`
generate exactly on the inverse images of `U` under `t` and `t⁻¹`, by the
computation above. The tensor product of their `n`-th powers, transported
through the given isomorphism, is a section of `O_X(D)^{⊗ (n + n)}`. Its
generation open is the intersection of the two inverse images of `U`.
This intersection contains `x` by the first condition. Each inverse image
is affine because `t` is an isomorphism, and their intersection is affine
because `X` is separated.

This is the section argument of Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), §6.4 Proposition 2, printed p. 154. There, after
replacing the divisor by a positive multiple, the theorem of the square
supplies the isomorphism of the two translated powers with the doubled
power, and the opens `gU ∩ g⁻¹U` cover the scheme. The criterion here
takes both facts as hypotheses, and separatedness makes the
intersections affine.
