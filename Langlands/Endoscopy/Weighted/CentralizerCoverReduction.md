# The simply connected cover of the connected centralizer, from the cover of a model

This module derives `Langlands.Endoscopy.Weighted.CentralizerCoverStatement`
(the existence of a `CentralizerCover L` for every Levi subgroup `L` of the
connected centralizer, Waldspurger, *À propos du lemme fondamental pondéré
tordu*, Math. Ann. 343 (2009), §1.3 and §4.4) from
`Langlands.GroupScheme.ReductiveModelSimplyConnectedCoverStatement`, the
existence of a reductive model of the simply connected cover of the derived
group of a group with a reductive model, whose integral points are the
preimage of the integral points of the given model. It does not prove that
statement.

## Reduction theorem

`centralizerCover_of_reductiveModelSimplyConnectedCover
(h : ReductiveModelSimplyConnectedCoverStatement.{u}) :
CentralizerCoverStatement.{u, v, w}`.

For `C : CentralizerModel P`, the generic fibre of the reductive model
`C.model` is connected reductive (`IsReductive.isConnectedReductive_algebraMap`),
and `C.model.genericIso` identifies it with `P.D` (`IsConnectedReductive.of_iso`).
This is the assertion of [`CentralizerModel.isConnectedReductive`](LeviFaceCocharacters.md).

## Proof of the reduction

Fix the data of `CentralizerCoverStatement`: a twisted Levi model `T`, a
point `P` with connected centralizer \(D\) = `P.D`, a model `C` of \(D\) and
a Levi subgroup `L` of \(D\), with group \(R\) = `L.R`, the Levi embedding
`L.l : R ⟶ L.parabolic` and the parabolic embedding
`L.p : L.parabolic ⟶ D`.

1. Since \(D\) is connected reductive, the Library's existence theorem
   `simplyConnectedDerivedCoverExistence` gives the derived subgroup
   `d : D_der ⟶ D` and a simply connected central cover
   `π : D_SC ⟶ D_der` with `IsSimplyConnectedDerivedCover d π`.
2. The hypothesis `h`, applied to the reductive model `C.model` of \(D\)
   and to `d`, `π`, gives a reductive model `N` of \(D_{SC}\) with
   `C.model.integralPoints.comap (rationalPoints.map (π ≫ d)) =
   N.integralPoints`; these are the fields `model`, `reductive` and `level`.
   The cover \(D_{SC}\) is semisimple, hence connected reductive, hence
   affine over \(F\) (field `affine`).
3. The preimage \(R_{sc}\) of \(R\) is the fibre product
   `subgroupIntersection (π ≫ d) (L.l ≫ L.p)` of \(D_{SC}\) and \(R\) over
   \(D\), with `iR` its first projection to \(D_{SC}\) and `πR` its second
   projection to \(R\); `leviMap` is the commutativity of the fibre product
   (`subgroupIntersection_condition`).
4. `representsR`: the range of the first projection is the preimage of the
   range of `L.l ≫ L.p` (`range_subgroupIntersectionFst_eq_comap`). The
   first projection is a monomorphism of schemes over \(F\) because it is a
   base change of `L.l ≫ L.p`, which is one: `L.l` is a closed immersion
   (`L.isLevi.isClosedSubgroup`) and `L.p` a monomorphism
   (`L.isParabolic.mono`). The proof checks this with the uniqueness of
   maps into the pullback square `subgroupIntersection_isPullback`.
5. `leviAffine`: \(D_{SC}\), \(D\) and \(R\) are affine schemes, so
   `L.l ≫ L.p` is an affine morphism, and its base change \(R_{sc}\) along
   \(D_{SC}\to D\) is an affine scheme (`IsAffine.of_isPullback` with
   `subgroupIntersection_isPullback_scheme`); a morphism between affine
   schemes is affine.
