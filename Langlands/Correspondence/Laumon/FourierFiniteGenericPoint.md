# The geometric generic point of a finite Fourier target

The nearby vertex of the specialization sequence in Laumon (1987),
(2.3.2), pp. 159–160, comes from the geometric generic point of the
finite target trait. `FiniteFourierTargetGenericPointStatement`
asserts that this point maps to the generic point of the affine
Fourier target for any extension of fields `κ/k` and branch `a ∈ κ`.

The structure morphism of the strict identity chart is a pullback of
the identity of the end trait. It is an isomorphism, and the same is
true of its base changes to the generic point and then to the
separable generic closure. The pullback projection identities
identify the special point and the geometric generic inclusion with
the corresponding morphisms to the strict trait.

The trait map evaluates the target coordinate at `a + t`.
`finiteFourierTargetEval_injective` factors this evaluation through
the extension of polynomial coefficients from `k` to `κ`, the
translation automorphism `x ↦ x + a` on `κ[x]`, and the injection
into the end ring given by `x ↦ t`. The latter is the polynomial
inclusion into power series after applying `endPowerSeriesHom`.
The end ring embeds in the separable generic closure, so the resulting
map from `k[x]` to that field has zero kernel. The affine polynomial
presentation therefore sends the point to the generic point of the
target.
