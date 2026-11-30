# Naturality of bounded pullbacks on affinoid probes

## Setting

`X` is an object of `SpaceOverField.{u, v}`: a complete ultrametric
field `X.field` together with an object of the analytic localization
over it. Morphisms of `SpaceOverField` may change the field. `U`, `V`
and `W` are terms of `SemilinearAffinoidProbe X` as defined in
`SemilinearAnalyticContinuity`: each is a compatible affinoid atlas
presentation `atlas` over `X.field`, an object of
`X.field.CompatibleCategory.{u, v}`, with a chosen chart `chart` whose
range contains the range of every chart, and a map `inclusion` from the
localization of `atlas` into `X` whose image under the localized
saturation functor is an affinoid domain embedding. `U.algebra` is the affinoid
algebra of the greatest chart, and `U.arrow` is the inclusion as an
arrow of `SpaceOverField` into `X` with identity field map.

Write `Q` for the localization functor on compatible presentations over
`X.field`, `F` for `fixedFieldAnalyticInclusion X.field`, the inclusion
of the fibre over `X.field` into `SpaceOverField`, and `U₀` for the
source of `U.arrow`, the object `withField X.field (Q.obj U.atlas)`.
An arrow `m : U.atlas ⟶ V.atlas` is a morphism of compatible
presentations over the fixed field `X.field`; it is not localized.
An arrow `a : U₀ ⟶ U₀` of `SpaceOverField` may act nontrivially on
`X.field`, and `U.boundedPullback a`, defined in
`SemilinearAffinoidProbeComparison`, is the bounded ring map
`U.algebra → U.algebra` given by the scalar embedding of `U.algebra`
followed by the greatest-chart pullback of the strong representative
of `a`.

## Declarations

`fixedFieldPullback m`, for `m : U.atlas ⟶ V.atlas`, is the bounded
`X.field`-algebra map `V.algebra → U.algebra` obtained as the pullback
of the underlying strong map of `m` from the greatest chart of `V` to
the greatest chart of `U` (`StrongHom.pullbackAtTop`).

`fixedFieldPullback_id` proves that `fixedFieldPullback` of the
identity of `U.atlas` is the identity bounded algebra map of
`U.algebra`.

`fixedFieldPullback_comp` proves, for `m : U.atlas ⟶ V.atlas` and
`n : V.atlas ⟶ W.atlas`, that `fixedFieldPullback (m ≫ n)` is the
composite of `fixedFieldPullback n : W.algebra → V.algebra` followed
by `fixedFieldPullback m : V.algebra → U.algebra`.

`boundedPullback_naturality` takes `m : U.atlas ⟶ V.atlas`, arrows
`a : U₀ ⟶ U₀` and `b : V₀ ⟶ V₀` of `SpaceOverField`, and the equation
`a ≫ F.map (Q.map m) = F.map (Q.map m) ≫ b`. It proves the equality of
bounded ring maps `V.algebra → U.algebra`

    (U.boundedPullback a) ∘ (fixedFieldPullback m)
      = (fixedFieldPullback m) ∘ (V.boundedPullback b).

The arrows `a` and `b` are not assumed to be isomorphisms, `m` is not
assumed to be an isomorphism or a domain embedding, and the ambient
arrows `U.arrow` and `V.arrow` do not occur in the statement. The proof
first compares base components of the square: since `F.map (Q.map m)`
has identity field map, `a` and `b` induce the same endomorphism `e` of
`X.field`. The fibre component of the square is then an equation between
localized maps into the scalar extension of `V.atlas` along `e`. That
target has a greatest chart, so by `greatestTargetHomEquiv` the
localization functor is injective on maps into it, and the strong
representatives `α` of `a` and `β` of `b` satisfy
`α ≫ E.map m = m ≫ β`, where `E` is scalar extension of compatible
presentations along `e`. Composition of greatest-chart pullbacks
(`CompatibleStrongHom.comp_pullback`) turns this into an equation of
bounded algebra maps out of the scalar extension of `V.algebra`, and
evaluating it on the scalar embedding of a section, with `map_iota`
for the naturality of the scalar embedding, gives the statement.

`liftProbeIso i` takes an isomorphism `i : Q.obj U.atlas ≅ Q.obj
V.atlas` in the localized category and gives an isomorphism
`U.atlas ≅ V.atlas` of compatible presentations. No compatibility of
`i` with the inclusions into `X` is assumed. Both `i.hom` and `i.inv`
are maps into a presentation with a greatest chart, so each has a
unique preimage under `greatestTargetHomEquiv`, and the two inverse
laws follow from injectivity of the localization functor on such maps.

`localizationFunctor_map_liftProbeIso_hom` proves
`Q.map (liftProbeIso i).hom = i.hom`.

`isNearIdentity_of_iso` takes an isomorphism `m : U.atlas ≅ V.atlas`
with `F.map (Q.map m.hom) ≫ V.arrow = U.arrow`, an automorphism
`σ : Aut X`, an automorphism `b : Aut V₀` with
`b ≫ V.arrow = V.arrow ≫ σ`, a section `s : U.algebra` and a real
number `ε`. Put `t = fixedFieldPullback m.inv s`, a section of
`V.algebra`. If every point `x` of the Banach spectrum of `V.algebra`
satisfies `x (V.boundedPullback b t - t) ≤ ε`, then
`U.IsNearIdentity σ s ε` holds. No sign condition on `ε` is assumed.
In the proof, `a` is the conjugate of `b` by the isomorphism
`F.map (Q.map m)` of probe sources; it lies in the restriction square
`a ≫ U.arrow = U.arrow ≫ σ`. With `r = fixedFieldPullback m.hom`, the
identity and composition laws give `r t = s`, and
`boundedPullback_naturality` gives
`U.boundedPullback a s - s = r (V.boundedPullback b t - t)`. A point
`x` of the spectrum of `U.algebra` therefore takes on the left side the
value that its image under the map of spectra induced by `r` takes on
`V.boundedPullback b t - t`, which is at most `ε`. The conclusion then
follows from `isNearIdentity_of_boundedPullback` of
`SemilinearAffinoidProbeComparison`.

## Scope

The module does not prove that two probes with the same image in `X`
are isomorphic, and it does not produce the automorphism `b` from `σ`;
both are hypotheses of `isNearIdentity_of_iso`. It proves the transfer
of the spectral bound in one direction, from `V` to `U`, for one
section; the converse direction is the same statement applied to the
inverse isomorphism. It does not treat maps of probes that change the
field, and it does not define a topology on an automorphism group.

## Source

The function test is that of V. G. Berkovich, *Étale equivariant
sheaves on p-adic analytic spaces* (unfinished manuscript, 1996), §1.1,
pp. 1–2: the topology of the automorphism group `G(X)` is defined by
the subgroups of those `σ` with `σ(U_i) = U_i` and
`ρ(σ_i^* f_ij − f_ij) ≤ t_ij` for finitely many compact analytic
domains `U_i`, functions `f_ij` on them and positive numbers `t_ij`,
where `ρ` is the maximum of the absolute value. Berkovich works with
analytic domains and functions on them and does not discuss
presentations; the independence of the test from the chosen
presentation of an affinoid domain, proved here, is derived from the
greatest-chart pullbacks of the Library and is not a statement of the
manuscript. The manuscript is the literature entry
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`
(folder SHA-256
`e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`, PDF
SHA-256
`91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`).
