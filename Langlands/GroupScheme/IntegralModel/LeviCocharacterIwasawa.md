# Iwasawa decomposition along a central cocharacter of a Levi subgroup

Module `Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawa`. It states one proposition,
`Langlands.GroupScheme.LeviCocharacterIwasawaStatement`, and does not prove it.

Throughout, `F` is a nonarchimedean local field with valuation ring `𝒪 = 𝒪[F]`, and a model of
a group scheme `G` over `F` is a `LocalFieldIntegralModel F G`: an affine flat finite-type group
scheme over `𝒪` with an identification of its generic fibre with `G`. A model is reductive when
its `group` satisfies `IsReductive` (smooth and affine with connected reductive geometric
fibres); its integral points then form a hyperspecial subgroup of `G(F)`. For a model `𝒢`,
`𝒢(𝒪)` denotes `𝒢.integralPoints ⊆ G(F)`, and a model morphism `𝒢 ⟶ 𝒢'` extending
`f : G ⟶ G'` is an element of `𝒢.Hom 𝒢' f`. For a cocharacter `λ : 𝔾_m ⟶ G`,
`Dynamic.centralizer λ`, `Dynamic.unipotent λ` are the dynamic subgroup functors `Z_G(λ)` and
`U_G(λ)` (points whose conjugation orbit under `λ` is constant, resp. extends to `𝔸¹` with
limit `1`), and `(·).rationalPoints` is the subgroup of `G(F)` of their `F`-points.

## Statement

Data:

- group schemes `G` and `M` over `F`, a homomorphism `m : M ⟶ G`, and reductive models `𝒢` of
  `G` and `ℳ` of `M`;
- a model morphism `ℳ ⟶ 𝒢` extending `m` (`Nonempty (ℳ.Hom 𝒢 m)`);
- `𝒢(𝒪) ∩ M(F) = ℳ(𝒪)`, in the form
  `𝒢.integralPoints.comap (rationalPoints.map m) = ℳ.integralPoints`;
- a cocharacter `ν : 𝔾_m ⟶ M` such that `Z_G(ν ≫ m)` is represented by `m`; so `M` is the Levi
  subgroup `Z_G(ν)` of the parabolic subgroup `P_G(ν)`, whose unipotent radical is `U_G(ν)`.

Conclusion, writing `U_G(ν)(F)` for `(Dynamic.unipotent (ν ≫ m)).rationalPoints`:

1. (Iwasawa decomposition) every `g ∈ G(F)` is `g = u · m(x) · k` with `u ∈ U_G(ν)(F)`,
   `x ∈ M(F)` and `k ∈ 𝒢(𝒪)`;
2. (integrality) if `u ∈ U_G(ν)(F)`, `x ∈ M(F)` and `u · m(x) ∈ 𝒢(𝒪)`, then `x ∈ ℳ(𝒪)`.

## Origin

Part 1 is the Iwasawa decomposition `G = PK` for a special maximal compact subgroup `K` and a
parabolic subgroup `P` (Cartier, *Representations of p-adic groups: a survey*, Corvallis 1979,
§3.5, p. 140, stated there for the minimal parabolic subgroup, which is contained in every
parabolic subgroup of the standard family), together with the Levi decomposition
`P_G(ν)(F) = U_G(ν)(F) Z_G(ν)(F)`. Part 2 is the decomposition
`K ∩ P(F) = (K ∩ U_P(F))(K ∩ M(F))` for `K` in good position with respect to `M`. Both are used
by Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.3,
pp. 142–144: on p. 142 the parabolic subgroups of `G̃` with Levi component `M̃` are cut out by
cocharacters `x*` of the centre of the Levi subgroup, and on p. 144 every `x` is written
`x = r u k` and its heights are read off from such a decomposition.

Intended proof (not formalized in this module). The cocharacter `ν` has image in the centre of
`M`, since `M = Z_G(ν)`. The centre of the reductive group scheme `ℳ` is a group of
multiplicative type whose generic fibre is the centre of `M`; it splits over an unramified
extension, so `ν` extends to a cocharacter `λ` of `ℳ` over `𝒪`, and through `ℳ ⟶ 𝒢` to a
cocharacter of `𝒢`. Then `P_G(ν)` is the generic fibre of the dynamic parabolic `P_𝒢(λ)`
(Conrad, *Reductive group schemes*, 2014, §4.1, Theorem 4.1.7), for which the Iwasawa covering
`P(F) 𝒢(𝒪) = G(F)` holds (the Library theorem
`Langlands.GroupScheme.IntegralModel.range_mul_integralPoints_eq_univ_of_cocharacter`), and
`P_G(ν)(F) = U_G(ν)(F) M(F)` gives part 1. For part 2, the `λ`-orbit map of `g = u · m(x)` is
`t ↦ (λ(t) u λ(t)⁻¹) · m(x)`; it is defined over `𝒪` because `g ∈ 𝒢(𝒪)`, and it extends over
`𝔸¹_F` because `u ∈ U_G(ν)(F)`; since `𝒪[t, t⁻¹] ∩ F[t] = 𝒪[t]` and `𝒢` is affine, it extends
over `𝔸¹_𝒪`, so its value `m(x)` at `0` lies in `𝒢(𝒪) ∩ M(F) = ℳ(𝒪)`.
