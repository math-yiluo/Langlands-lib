# Vanishing of the cameral defect on smooth fibres

`Langlands.Ngo.Hitchin.cameralDeltaVanishesAtSmoothFibre` proves
`CameralDeltaVanishesAtSmoothFibreStatement`. At a geometric point \(b\) where
the cameral fibre is smooth, `cameralDelta` is zero.

## A normal fibre realizes defect zero

`Langlands.AlgebraicGeometry.fibrewiseNormalizationDefect_eq_zero_of_isNormal`
works for any family with the group and lattice actions of
`fibrewiseNormalizationDefect`. Write \(Y\) for its fibre over a field-valued
point. If \(Y\) is normal, \(\xi=\mathrm{id}_Y\) satisfies
`IsCurveNormalization`. It is finite and restricts to an isomorphism over the
whole of \(Y\), a dense open whose preimage is also dense. The given
`fibreAction` itself lifts the action through \(\xi\).

The structure map \(\mathcal O_Y\to\xi_*\mathcal O_Y\) is definitionally
the inverse component of `Scheme.Modules.pushforwardId` at the structure
sheaf. It is an epimorphism, so its cokernel `normalizationQuotient` is a
zero object. Evaluating the equality of its identity and zero endomorphisms
on any global section shows that the section is zero. The tensor product
with the dual of the scalar-extended lattice and the invariant subspace are
therefore both subsingletons. The latter has `finrank` zero. This puts zero
in `fibreNormalizationDefects`, so `Nat.sInf_le` bounds the natural number
`fibrewiseNormalizationDefect` by zero.

## Passing to the split cameral fibre

Write \(U\) for the generically regular base, \(f:Y\to U\) for the cameral
family and \(g:Z\to Y\) for `splitCameralFst`. Since the splitting cover is
étale over \(X\), `splitCameralFst_etale` makes \(g\) étale. The structure
map of the split family is \(f\circ g\). The pullback isomorphism
`pullbackRightPullbackFstIso` identifies its fibre projection with the
composite
\[
 Z_b \simeq Z\times_Y Y_b \longrightarrow Y_b
       \longrightarrow \operatorname{Spec}\Omega .
\]
The first projection to \(Y_b\) is étale by base change and the map from
\(Y_b\) is smooth by hypothesis. Their composite is smooth. By
`isRegular_of_smooth_over_field` and `isNormal_of_isRegular`, \(Z_b\) is
normal. Applying the normal-fibre result to `splitCameralFamilyAction` and
\(\kappa\) proves the assertion.

## Relation to Ngô's formula

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), Corollaire 4.9.4 (p. 70), expresses \(\delta_a\) using
the quotient of the pushforwards of the normalized and original structure
sheaves. The proof of Lemme 5.6.4 (p. 101) invokes this formula for the
maximal stratum. The theorem here proves the vanishing step for the
Library's split cameral invariant given smoothness at \(b\). It does not
address existence of such points or identify the maximal stratum.
The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
