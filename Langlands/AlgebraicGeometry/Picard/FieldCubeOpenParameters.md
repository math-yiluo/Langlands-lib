# The field cube comparison on opens of proper parameter factors

Let `k` be a field and let `X`, `Y` and `Z` be schemes over `Spec k`.
Let `Z` be smooth and geometrically connected over `k`, with a rational
point `z₀`. For rational points `x` of `X` and `y` of `Y`, the parameter
fibre `parameterFibre X Y Z x y : Z → X × Y × Z` is the morphism
`z ↦ (x, y, z)`. For a line bundle `L` on `X × (Y × Z)` write `F(x, y)`
for the class of the pullback of `L` along this fibre, in the group of
isomorphism classes of line bundles on `Z`. Both theorems below prove
the four-fibre identity

`F(x, y) / F(x₀, y) = F(x, y₀) / F(x₀, y₀)`.

The case where `X` and `Y` are smooth, proper and geometrically
connected over `k` is `parameterFibreClass_div_eq` in the module
`FieldCubeParameterPullback`.

## Opens of proper parameter factors

`parameterFibreClass_div_eq_of_properOpenParameters` assumes moreover
two `k`-schemes `C` and `D`, each smooth, proper and geometrically
connected over `k`, opens `U ⊆ C` and `V ⊆ D`, and `k`-morphisms
`f : U → X` and `g : V → Y`. For rational points `a₀, a` of `U` and
`b₀, b` of `V` it proves

`F(f a, g b) / F(f a₀, g b) = F(f a, g b₀) / F(f a₀, g b₀)`.

The proof pulls `L` back along `f × g × id_Z` to `U × V × Z`. The product
`C × D × Z` is smooth over `k`, so its stalks are regular local rings
and hence unique factorization domains. The pulled-back bundle therefore
extends across the open immersion `U × V × Z → C × D × Z`. The four-fibre
identity for the extension, given by `parameterFibreClass_div_eq`, is
restricted back to the four points. Naturality of pullback identifies
the restricted classes with the classes `F` of `L` at the images of the
same points.

## Curve-connected rational points

`rationalPoint_value_eq_of_curveInvariant` lets `k` be algebraically
closed and `W` a separated integral scheme locally of finite type over
`k`. Let `v` be a function on the rational points of `W`. Suppose that
for every integral `k`-scheme `C`, proper and smooth of relative
dimension one, every open `U ⊆ C` and every `k`-morphism `f : U → W`, the
values `v(f p)` and `v(f q)` agree for all rational points `p, q` of `U`.
Then `v` takes the same value at any two rational points of `W`. The
proof applies the curve-chain connectedness theorem
`AlgebraicGeometry.mem_of_isSeparated_of_forall_smoothProperCurve_opens_mem`
to the set of rational points where `v` takes a given value.

## Separated integral parameter schemes

`parameterFibreClass_div_eq_of_algebraicallyClosed` lets `k` be
algebraically closed and `X` and `Y` be separated integral schemes
locally of finite type over `k`. For rational points `x₀, x` of `X` and
`y₀, y` of `Y` it proves the four-fibre identity above. A smooth proper
integral curve with a rational point is geometrically connected, so the
result on opens of proper factors applies to opens of two such curves.
Fix opens `U` and `V` of curves mapping to `X` and `Y` and rational
points `p, q` of `U`. Curve-connectedness in `Y`, applied to
`b ↦ F(f p, b) / F(f q, b)`, shows that this ratio is the same at `y` and
`y₀`. Curve-connectedness in `X`, applied to `a ↦ F(a, y) / F(a, y₀)`,
then shows that this ratio is the same at `x` and `x₀`, which is the
identity.

This implements the restriction and extension method for square
comparisons in Raynaud, *Faisceaux amples sur les schémas en groupes
et les espaces homogènes*, LNM 119 (1970), Chapter IV, Theorem 2.6.
