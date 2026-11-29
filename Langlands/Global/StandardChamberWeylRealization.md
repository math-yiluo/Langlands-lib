# Weyl realization of the real Weyl sets of standard parabolics

Module `Langlands.Global.StandardChamberWeylRealization` shows that the real parameter maps
`σ = realWeylParameter l_J c π` of the Weyl conjugations `(w, c)` from a standard parabolic
`P_J` to a standard parabolic `P_S` are exactly the restrictions to `𝔞_J^*` of the elements of
the relative Weyl group that carry the simple roots in `J` onto those in `S`. This is clause 1
(Weyl realization) of `Langlands.Global.StandardChamberParametrizationStatement` (module
`Langlands.Global.LocalWavePacketMainTermChamberStatement`), together with its converse.

Here `J` and `S` are sets of simple relative roots of the maximal split torus `i : T → G` for
the generic cocharacter `ν`: the simple roots of the standard Levi subgroups `M_J` and `M_S`
(`Standard.leviScheme i ν J`), and `P_J = Standard.parabolicScheme i ν J`. The map
`restrictToTorus F i ν J` (module `Langlands.Global.ArthurParabolicSpaces`) restricts a real
character parameter of `P_J` to `𝔞_0^* = Vstar T`, and `relativeWeylRealCharacterAction`
(module `Langlands.Geometry.Building.RealTorusInvariantForm`) is the action of the relative Weyl
group on `Vstar T`.

## Statements

- `realWeylParameter_comp_innerIso_inv l c π' z`: replacing the Levi conjugation `c` by
  `c ≫ Int(z)⁻¹` for a rational point `z` of the source Levi `M` does not change
  `realWeylParameter l c π'`. This is the real counterpart of `weylParameter_comp_innerIso_inv`
  (module `Langlands.Global.AdelicIntertwiningRightLeviRepresentative`).
- `rationalCharacterRestrictReal_realWeylParameter i ht ht' hπ hw y`: let `t : T → M` and
  `t' : T → M'` factor `i` through the Levis of `P` and `Q`, let `π'` be a retraction of `Q`
  onto `M'`, and let `(n, c)` be a Weyl conjugation from `P` to `Q` given by a point `n` of the
  normalizer of `T` (`normalizerPoints i`). Then restricting `realWeylParameter l c π' y` to `T`
  along `t'` gives the Weyl action of the class of `n` on the restriction of `y` along `t`.
- `StandardParabolicFamily.exists_normalizer_realWeylParameter fam I J hw`: for a Weyl
  conjugation `(w, c)` from `P_I` to `P_J` in a standard parabolic family, there are a point `n`
  of the normalizer of the maximal split torus and a Levi conjugation `c'` such that `(n, c')` is
  a Weyl conjugation from `P_I` to `P_J`, the class of `n` maps the simple roots in `I` into `J`,
  its inverse maps those in `J` into `I`, and
  `realWeylParameter l_I c' π = realWeylParameter l_I c π` for every `π`.
- `torusToParabolic_eq_leviTorusHom_comp i ν J`: the factorization `torusToParabolic` of the
  torus through `P_J` is the factorization through `M_J` followed by `M_J → P_J`.
- `restrictToTorus_realWeylParameter_of_normalizer i ν π hπ hw y`: for a Weyl conjugation
  `(n, c)` from `P_J` to `P_S` given by a normalizer point `n` and a retraction `π` of `P_S`
  onto `M_S`,
  `restrictToTorus S (realWeylParameter l_J c π y) = [n] · restrictToTorus J y`.
- `exists_relativeWeyl_of_isWeylConjugation i ν hG hi hν hJ hS π hπ hw`
  (**Weyl realization**): for `G` connected reductive, `i` a maximal split torus, `ν` generic,
  `J, S ⊆ simpleRelativeRoots i ν`, a retraction `π` of `P_S` onto `M_S` and a Weyl conjugation
  `(w, c)` from `P_J` to `P_S`, there is `u` in the relative Weyl group with
  `relativeWeylCharacterAction i u α ∈ S` for `α ∈ J`,
  `relativeWeylCharacterAction i u⁻¹ α ∈ J` for `α ∈ S`, and
  `restrictToTorus S (realWeylParameter l_J c π y) = u · restrictToTorus J y` for every `y`.
- `exists_isWeylConjugation_of_relativeWeyl i ν hG hi hν hJ hS π hπ u hJS hSJ` (converse):
  under the same hypotheses on `G`, `i`, `ν`, `J`, `S`, `π`, if `u` maps the simple roots in
  `J` into `S` and `u⁻¹` maps those in `S` into `J`, there is a Weyl conjugation `(w, c)` from
  `P_J` to `P_S` with `restrictToTorus S (realWeylParameter l_J c π y) = u · restrictToTorus J y`
  for every `y`.

## Proofs

- `realWeylParameter_comp_innerIso_inv`: both sides are `ℝ`-linear maps out of a tensor product,
  so it suffices to compare them on `s ⊗ χ`. There the left side restricts `χ ∘ l` along
  `Int(z)⁻¹` first; a character is invariant under inner automorphisms
  (`DominantMultiple.innerIso_hom_comp_character`, module
  `Langlands.GroupScheme.Reductive.DominantMultipleCoefficients`, applied to `z⁻¹`).
- `rationalCharacterRestrictReal_realWeylParameter`: `n` normalizes `T`
  (`isNormalizingPoint_normalizingAut`, module `Langlands.GroupScheme.Torus.Maximal`), so
  conjugation by `n⁻¹` restricts on `T` to the torus automorphism `(normalizingAut i n)⁻¹`. The
  defining identity `c ≫ l ≫ p = l' ≫ q ≫ Int(n)⁻¹` of the Weyl conjugation and the
  factorizations of `i` give `t' ≫ c ≫ l = (normalizingAut i n)⁻¹ ≫ t ≫ l` after cancelling the
  monomorphism `p`, hence `(t' ≫ l') ≫ π' ≫ c ≫ l = (normalizingAut i n)⁻¹ ≫ t ≫ l` using
  `l' ≫ π' = 𝟙`. The identity then holds on pure tensors by functoriality of
  `characterRestrict` and `relativeWeylRealCharacterAction_mk`, and on all tensors by induction.
- `StandardParabolicFamily.exists_normalizer_realWeylParameter` follows the proof of
  `FamilyRegularComparison.exists_normalizerRepresentative` (module
  `Langlands.Global.AdelicEisensteinFamilyNormalizerRepresentative`) with real parameter maps
  in place of the family comparison:
  1. `StandardParabolicFamily.exists_normalizerPoints_mul_levi` (module
     `Langlands.Global.AdelicStandardWeylSteps`) gives a rational point `z` of `M_I` with
     `n₀ = w · z` in the normalizer, and `(n₀, c ≫ Int(z)⁻¹)` is a Weyl conjugation
     (`IsWeylConjugation.mul_right_levi`, module
     `Langlands.Global.AdelicIntertwiningRightLeviRepresentative`).
  2. With `I` and `J` written as root sets of finite sets of simple roots
     (`StandardParabolicFamily.exists_rootSet_eq`, using `finite_simpleRelativeRoots`),
     `standardWeylRepresentative` (module `Langlands.Global.AdelicStandardWeylRepresentative`)
     gives a rational point `z'` of `M_I` and a normalizer point `n' = n₀ · z'` whose class maps
     the simple roots of `I` into `J` and whose inverse maps those of `J` into `I`. Put
     `c' = (c ≫ Int(z)⁻¹) ≫ Int(z')⁻¹`; `(n', c')` is a Weyl conjugation by `mul_right_levi`.
  3. Two applications of `realWeylParameter_comp_innerIso_inv` give the equality of the real
     parameter maps.
- `torusToParabolic_eq_leviTorusHom_comp`: after composing with `Standard.parabolicHom i ν J`,
  which is a monomorphism because it is a closed subgroup
  (`Standard.isClosedSubgroup_parabolicHom`), both sides are `i` (`torusToParabolic_comp`,
  `Standard.leviToParabolic_comp`, `Standard.leviTorusHom_comp`).
- `restrictToTorus_realWeylParameter_of_normalizer`: unfold `restrictToTorus`, rewrite both
  torus factorizations with `torusToParabolic_eq_leviTorusHom_comp`, and apply
  `rationalCharacterRestrictReal_realWeylParameter` with `t = Standard.leviTorusHom i ν J` and
  `t' = Standard.leviTorusHom i ν S`.
- `exists_relativeWeyl_of_isWeylConjugation`: apply
  `exists_normalizer_realWeylParameter` to the standard parabolic family
  `StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν` (module
  `Langlands.Global.AdelicStandardParabolicFamilyConstruction`), whose objects are by definition
  the standard schemes `Standard.parabolicScheme i ν J` and `Standard.leviScheme i ν J`. Take
  `u` the class of the normalizer point `n` it returns; the identity of real parameters comes
  from `restrictToTorus_realWeylParameter_of_normalizer` for `(n, c')` and the equality
  `realWeylParameter l_J c' π = realWeylParameter l_J c π`.
- `exists_isWeylConjugation_of_relativeWeyl`: choose a normalizer point `n` with class `u`. The
  two inclusions give `weylAction i n '' J = S` (for `α ∈ S`, the root `u⁻¹ α ∈ J` maps to
  `u u⁻¹ α = α`). `StandardParabolicFamily.exists_isWeylConjugation_of_image` (module
  `Langlands.Global.AdelicStandardWeylSteps`) for the family `ofMaximalSplitTorus` gives `c`
  with `(n, c)` a Weyl conjugation from `P_J` to `P_S`, and
  `restrictToTorus_realWeylParameter_of_normalizer` gives the identity of real parameters.

## Source

J. Arthur, *On a family of distributions obtained from Eisenstein series II: Explicit
formulas*, Amer. J. Math. 104 (1982), registered as `arthur-1982-eisenstein-distributions-II`,
§1, p.1292: `W(𝔞_M, 𝔞_{M₁})` is the set of isomorphisms `𝔞_M → 𝔞_{M₁}` obtained by restricting
elements of the Weyl group `W_0` of `(G, A_0)`. The first main theorem realizes every element of
the Library's real Weyl set `Ω(P_J, P_S)` in this way, and the second shows that every element
of `W_0` carrying the simple roots of `M_J` onto those of `M_S` occurs. The reduction to
normalizer representatives with the simple-root property is that of J. Bernstein and E. Lapid,
*On the meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024),
registered as `bernstein-lapid-2024-meromorphic-continuation-eisenstein`, §6.7, pp. 206–207,
as implemented by `standardWeylRepresentative`.
