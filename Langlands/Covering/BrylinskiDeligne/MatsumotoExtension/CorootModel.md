# Twisted products in simple-coroot coordinates

The module `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.CorootModel` provides the
common frame of the two concrete torus covers. Matsumoto (*Sur les sous-groupes
arithmétiques des groupes semi-simples déployés*, §6, printed pp. 37–38) builds the central
extension of the torus from a two-cocycle on the torus `H ≅ (Kˣ)^Δ`, written in the
coordinates of the simple coroots. This module does the same with explicit twisted products.

## Twisted products

- `TwistCocycle V A` is a normalized two-cocycle of a commutative group `V` with values in a
  commutative group `A`, for the trivial action: `f(s,t) f(st,r) = f(s,tr) f(t,r)` and
  `f(1,1) = 1`. Consequently `f(1,t) = f(t,1) = 1` (`one_left`, `one_right`).
  `TwistCocycle.ofBimul` makes a bimultiplicative function into such a cocycle.
- `TwistProd f` is the set of pairs `(a, t)` with the product
  `(a, t)(a', t') = (a a' f(t, t'), t t')` and the inverse
  `(a, t)⁻¹ = ((a f(t⁻¹, t))⁻¹, t⁻¹)`. It is a group (`Group.ofLeftAxioms`); associativity is
  the cocycle law. The inclusion `incl : A →* TwistProd f` is injective and central
  (`incl_injective`, `incl_comm`). The projection `sndHom` to `V` has kernel the image of
  `incl` (`eq_incl_of_snd_eq_one`).
- `mul_mul_inv`: for commutative `V`, conjugation is
  `x y x⁻¹ = incl(f(x̄, ȳ) / f(ȳ, x̄)) · y`, where `x̄, ȳ` are the projections to `V`.

## Coroot coordinates

Let the simple coroots span the cocharacter lattice (`hspan`).

- `projV P b K t = ∏_d h_d(t_d)` sends coordinates `t : Δ → Kˣ` to a character of `X`. It is
  a homomorphism, by `corootChar_one` and `corootChar_mul`.
- `rootValue_projV`: its root values are `∏_d t_d^{⟨α_i, α_d^∨⟩}`.
- `projV_mulSingle`: the coordinate vector `Pi.mulSingle i u` goes to `h_i(u)`.
- `projV_weight`: evaluation at the fundamental weight `ω_e`
  (`Langlands.RootDatum.fundamentalWeightBasis`) recovers the coordinate `t_e`. Hence
  `projV` is injective (`projV_injective`). It is surjective by `char_eq_prod_corootChar`
  (`projV_surjective`). So the characters of `X` are exactly `(Kˣ)^Δ`.
- `prod_zpow_eq_zpow_sum`: `∏ a^{n_i} = a^{∑ n_i}` in a commutative group.

## Extensions in coroot coordinates

For a cocycle `f` on `Δ → Kˣ`:

- `projT f` is the projection of `TwistProd f` to the characters, `projV ∘ sndHom`.
- `pureElt f a y u = (a, (u^{y_d})_d)` is the point `y(u)` of the cocharacter
  `y = ∑ y_d α_d^∨`, with coefficient `a`. `rootValue_projT_pureElt`: its root value at `i` is
  `u^{⟨α_i, y⟩}`.
- `corootExt` builds a `TorusExt` (module `TorusExt`) on `TwistProd f` from:
  - lifts `lift i u` with second coordinate `Pi.mulSingle i u`;
  - their Steinberg cocycles;
  - the multiplication law of the lifts;
  - the commutation rule.

  The projection, its surjectivity and its kernel come from the properties of `projV`.
