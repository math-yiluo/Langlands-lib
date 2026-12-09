# Generic charts of the point-count Hecke frame

`cmHarrisPointCountGenericInclusion` takes the generic fibre at the conjugate
place to the point-count model via `cmConjugatePlaceModelIso`. Its naturality
follows from the naturality of that isomorphism and of
`cmIntegralTraitGenericInclusion`. The generic point of the conjugate trait is
open, and its pullback gives the generic inclusion in the conjugate model.

`cmHarrisPointCountGenericChart` sends an étale chart with a lift to rational
level \(T\) into the point-count model at tame level \(N\) when \(T\) is contained
in the hyperspecial product at \(N\). The morphism between étale objects, the
rational level inclusion and the open generic inclusion are all étale.
`cmHarrisPointCountGenericChart_over` identifies the same structural map after
forgetting part of the tame level. The identity follows from naturality and
the identity translating element of both level inclusions.

At positive coefficient exponent \(r+1\),
`cmHarrisPointCountLambdaCoverProjection` is the pullback projection onto the
single-place cover at the conjugate trait. The model isomorphism for this cover
is the projection followed by the conjugate-place comparison at the coefficient
level. Consequently `cmHarrisPointCountHeckeFrameLift_projection` identifies a
generic frame lift followed by the projection with the represented fine-level
arrow on the conjugate trait. The formula applies to the forgetting and
transporter arrows from the common Hecke refinement.
