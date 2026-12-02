# The quotient property of the Abel difference map

The theorem `Langlands.AbelianScheme.curveAbelDifferenceQuotientStatement`
has type `CurveAbelDifferenceQuotientStatement.{u}`. It takes the arithmetic
genus of `C` as the threshold `d₀`. For `d ≥ d₀`, let `H` represent the
Hilbert functor of degree `d` and let `J` represent the degree-zero Picard
functor. Write `α : H ×_k H ⟶ J` for `curveAbelDifferenceMap c r e`.
The proof constructs a morphism `f : J ⟶ Z` from a morphism
`Ψ : H ×_k H ⟶ Z` satisfying the hypothesis on split divisors, with
`α ≫ f = Ψ` in schemes over `k`.

## The Abel difference map

The smooth geometrically connected curve is geometrically integral. By the
Jacobian representability theorem in `weil-conjectures`, a proper smooth
geometrically integral scheme over `k` represents the degree-zero Picard
functor. The representing isomorphism transfers properness, smoothness and
integrality to `J`. The Library theorem `smoothNormalDomainStalks` gives
normal stalks of `J`.

The Hilbert scheme is proper and smooth over `k`, so the fibre product
`X = H ×_k H` is proper and reduced. Since `J` is separated over `k`,
`IsProper.of_comp` makes `α` proper. The point-lifting theorem
`curveAbelDifferencePointLifting` supplies a lift of every `Spec K ⟶ J`
for separably closed `K`. In particular `α` is surjective, by lifting at
the separable closures of the residue fields of `J`.

For an algebraically closed `K`, two points of `X` that agree after `α`
induce the same map to `Spec k`. This map gives `K` its `k`-algebra
structure. The lemma `CurveAbelDifferenceQuotient.comp_eq_of_isAlgClosed`
then compares the two points after `Ψ`. It uses the splitting of the four
Hilbert divisors into graphs and injectivity of the sheafification unit
over `Spec K` to apply the hypothesis on `Ψ`.

## The scheme-theoretic image

The proof takes the image `I` of the map `γ = (α, Ψ) : X ⟶ J ×_k Z`.
The first projection of the product is separated because `Z` is separated
over `k`. Since composing `γ` with that projection gives `α`, `γ` is
proper. The map `X ⟶ I` is proper and has dense image, so it is surjective.
The projection `p : I ⟶ J` is separated and surjective. Universal
closedness of `α` passes to `p` by `UniversallyClosed.of_comp_surjective`.

Two points of `I` over an algebraically closed field with equal image in
`J` lift to points of `X` over that field. Each lift uses a closed point of
the nonempty finite-type fibre of `X ⟶ I` and Mathlib's
`pointOfClosedPoint`. The lifts agree after `α` and thus after `Ψ`. Since
`I ⟶ J ×_k Z` is a closed immersion, the original points of `I` agree.
For any field `K`, equality after extension to an algebraic closure implies
equality over `K` by `ext_of_isDominant_of_isSeparated` for `p`. The
field-point criterion `tfae_universallyInjective` therefore gives universal
injectivity of `p`.

The underlying map of `p` is a closed bijection, so it is a homeomorphism.
Mathlib's `isAffineHom_of_isInducing` gives affineness, and affineness
with universal closedness gives integrality of the morphism. The scheme
`I` is irreducible by the homeomorphism and reduced as the image of the
reduced scheme `X`, hence integral.

At the generic point of `I`, the residue extension of `p` is purely
inseparable by universal injectivity. The lift through `α` of the generic
point of `J` over the separable closure of its residue field gives a point
of `I` over that separable closure. Injectivity of `p` ensures that this
point lies over the generic point of `I`. Its residue embedding makes
the generic extension separable as well, so the extension is trivial.
Thus the map of generic stalks is an isomorphism.

For every nonempty affine open `U` of `J`, the ring of its preimage under
`p` is integral over `Γ(J,U)`. Both rings embed in the common function
field. Normality makes `Γ(J,U)` integrally closed there, so the rings
agree. Checking on affine opens shows that `p` is an isomorphism.
Composing its inverse with the second projection of the image gives
`f` over `k`, and the two projections of `γ` give `α ≫ f = Ψ`.

## Evaluation on split divisors

On any test scheme over `k`, `CurveAbelDifferenceQuotient.abelClass_eq_prod`
identifies the class of a split divisor with the product of its graph
classes. This identifies the given `L` in the conclusion with
`curveDivisorDifference c D E`. The lemma `lift_comp_curveAbelDifferenceMap`
identifies its representing point of `J` with the image of `(D,E)` under
`α`, so `α ≫ f = Ψ` yields the required identity. The proof uses only
`propext`, `Classical.choice` and `Quot.sound`.

The genus threshold comes from the Riemann–Roch effectivity calculation
in `CurveAbelDifferencePointLifting.md`. The image argument uses properness,
field-point injectivity and normality to obtain the quotient property for
morphisms into separated schemes.
