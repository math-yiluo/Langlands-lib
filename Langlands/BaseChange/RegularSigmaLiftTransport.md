# Transport and rescaling of regular σ-lifts

This module proves four elementary invariance properties of the predicate
`IsRegularSigmaLift σ l π hπ τ hτ A c` from
`Langlands.BaseChange.SigmaDiscreteRegularDescentStatement`. That predicate
says that \(c \ne 0\) and that, for all Haar measures on \(\mathrm{GL}_n(F)\)
and \(\mathrm{GL}_n(E)\) and all concordant tests \(\varphi, f\) with
σ-regular, respectively regular, support and with \(\det\) in the norm
subgroup on the support of \(f\), the twisted distribution of \((\tau, A)\)
at \(\varphi\) equals \(c\) times the character distribution of \(\pi\) at
\(f\).

## Representation equivalences

`IsRegularSigmaLift.transport` replaces \(\pi\) and \(\tau\) by equivalent
admissible representations \(\pi'\) and \(\tau'\) (on spaces in any
universes), along `Representation.Equiv`s `eF : π.Equiv π'` and
`eE : τ.Equiv τ'`. The σ-intertwiner is carried along by
`SigmaIntertwiner.transport eE` and the constant is unchanged. The proof
rewrites the twisted distribution with `twistedDistribution_eq_of_equivalent`
and the character distribution with `Character.distribution_eq_of_equivariant`.

## Rescaling the intertwiner

`IsRegularSigmaLift.of_toLinearMap_eq_smul`: if a second σ-intertwiner
\(A'\) has underlying linear map \(a \cdot A\) with \(a \ne 0\), then the
identity holds for \(A'\) with constant \(a c\). The proof is linearity of
the twisted distribution in the intertwining operator
(`twistedDistribution_smul`).

`IsRegularSigmaLift.exists_of_isIrreducible`: when \(\tau\) is
irreducible, every σ-intertwiner \(A'\) of \(\tau\) is a nonzero multiple
of \(A\) (`SigmaIntertwiner.exists_smul_toLinearMap`), so some constant
\(c'\) makes `IsRegularSigmaLift σ l π hπ τ hτ A' c'` hold.

## Change of coefficient rings

Let \(a : F \simeq F'\) and \(b : E \simeq E'\) be ring isomorphisms that
are homeomorphisms, commute with the scalar inclusions
(\(b(x) = a(x)\) on \(F\)) and carry \(\sigma\) to \(\sigma'\)
(\(b \circ \sigma = \sigma' \circ b\)). Write \(\kappa_a, \kappa_b\) for the
entrywise isomorphisms `generalLinearRingEquiv a` and
`generalLinearRingEquiv b` of the general linear groups.

- `SigmaIntertwiner.pullbackCrossBaseRingEquiv` turns a σ'-intertwiner of a
  representation \(\tau'\) of \(\mathrm{GL}_n(E')\) into a σ-intertwiner of
  \(\tau' \circ \kappa_b\) with the same underlying linear map
  (`SigmaIntertwiner.pullbackCrossBaseRingEquiv_toLinearMap`). It uses
  `generalLinearRingEquiv_entrywiseAut`. Here \(\sigma\) is an automorphism
  of \(E\) over \(F\) and \(\sigma'\) one of \(E'\) over \(F'\), so the two
  base fields may differ. The definition `SigmaIntertwiner.pullbackRingEquiv`
  of `Langlands.BaseChange.EllipticTraceIdentityTransport` is the analogous
  construction for two algebras over one common base field.
- `determinant_generalLinearRingEquiv`: \(\det(\kappa_a g) = a(\det g)\),
  from `RingHom.map_det`.
- `units_map_mem_normRange_of_ringEquiv`: \(a\) maps the image of the
  norm \(N_{E/F}\) on units into the image of \(N_{E'/F'}\). This follows
  from Mathlib's `Algebra.norm_eq_of_equiv_equiv`. Here \(E\) and \(E'\)
  are only commutative rings, with no topology.
- `IsRegularSigmaLift.pullbackRingEquiv`: if the scalar inclusions
  \(F \to E\) and \(F' \to E'\) are continuous, a regular σ'-lift
  `IsRegularSigmaLift σ' l π' hπ' τ' hτ' A' c` (so \(\tau'\) is a regular
  σ'-lift of \(\pi'\)) gives the same identity for the pulled-back
  representations: \(\tau' \circ \kappa_b\), with intertwiner
  `A'.pullbackCrossBaseRingEquiv b hb hb' hσ`, is a regular σ-lift of
  \(\pi' \circ \kappa_a\) with the same constant \(c\). The
  admissibility of the two pullbacks is taken as hypotheses.

The proof of the last item fixes Haar measures \(\mu_F, \mu_E\) and tests
\(\varphi, f\) on the unprimed groups. It pushes the measures forward along
\(\kappa_a, \kappa_b\) (Haar again by `isHaarMeasure_map`) and moves the
tests to the primed groups by composing with \(\kappa_a^{-1}, \kappa_b^{-1}\).
Concordance of the moved tests comes from `areConcordant_pullback_ringEquiv`
applied to the inverse pair \((a^{-1}, b^{-1})\). The two pushforwards of the
pushed measures along the inverse maps return \(\mu_F, \mu_E\). The support
conditions transfer by `generalLinearRingEquiv_isNormAssociated_iff`,
`generalLinearRingEquiv_isRegularSemisimple_iff` and the two determinant and
norm lemmas above. Both distributions then change variables:
`twistedDistribution_comp_equiv` for the twisted distribution and
`distribution_comp_equiv` for the character distribution.

## Origin

These are internal changes of variables. Arthur–Clozel (1989), Ch. 1,
§6.3, use them implicitly when they identify a σ-discrete series of a
local cyclic extension with a local component of a global representation
over a number field and rescale the intertwining operator; Henniart–Lemaire
(2011), II.6.16–II.6.17, do the same over the global function field of
their II.6.1. The determinant and norm lemmas are standard facts about
isomorphisms of algebras.
