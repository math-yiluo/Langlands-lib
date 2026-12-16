# Invariant maps on a principal open

This module gives the algebraic part of the comparison of an affine quotient
with the principal open in the specified fixed ring. It uses the restriction
and action of `Langlands.AlgebraicGeometry.AffineFreeLocus`.

`chart` uses `basicOpenIsoSpecAway` to identify the principal open with the
spectrum of its localization. `chart_inv_ι` identifies the inclusion with the
localization map and `chart_cover` represents the restricted map by
`Localization.awayMap`. By full faithfulness of the spectrum functor,
`chart_act` represents the action of the inverse of `g` by a ring map on the
localization extending `ρ g`.

`fixed_mem_range` uses an injective algebra map from `A` to a domain `B`,
nonzero `d : A` and the fixed-ring hypothesis. For any family of endomorphisms
of the localization of `B` extending the action, a common fixed fraction comes
from the localization of `A`. Multiplying by a power of the image of `d` gives
a numerator from `B`. It is fixed because the denominator is fixed and
localization of the domain at this nonzero element is injective. Write the
numerator using `A` and multiply by the inverse power there.

`desc_affine` proves that an invariant map from the inverse image of `D(d)`
into any affine scheme factors uniquely through `cover B d`. In affine charts,
the coordinate homomorphism lands in the image just described. The localized
inclusion is injective, so the homomorphism factors uniquely through it by
identifying the domain with the range. The chart identities transfer this
factorization back to schemes. Neither finiteness nor freeness of the action
is needed for this comparison.
