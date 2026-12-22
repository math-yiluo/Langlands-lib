# Statements: the normalized factor (5.1) for `SL₂`, its quaternion form and the norm-one torus

Sources:

- T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016) (source id
  `kaletha-rigid-inner-forms-2016`): Theorem 4.8, the factor (5.1) of §5.3 (printed pp. 599–600), and the example of
  `SL₂` in §5.4 (printed pp. 609–610).
- J.-P. Labesse and R. P. Langlands, *L-indistinguishability for SL(2)*, Canad. J. Math. 31
  (1979) (source id `labesse-langlands-1979-l-indistinguishability-sl2`): §2 (printed
  pp. 728–730) and §4 (printed pp. 748–749).

The file states three results and does not prove them. The definitions it uses are in
`Langlands.Endoscopy.Rigid.TransferFactor` (`IsRigidFactorTerms`, `IsRigidFactorValue`),
`Langlands.Endoscopy.Rigid.RefinedDatum` (`IsRefinedEndoscopicDatum`),
`Langlands.Endoscopy.Rigid.Pairing` (`ReductiveDualPlus`), `Langlands.Endoscopy.Rigid.InnerTwist`
(`RigidInnerTwist`), `Langlands.Endoscopy.Rigid.Abelianized` (`ReductiveObject`),
`Langlands.Endoscopy.Rigid.Cohomology` (`SchemeRigidH1`) and `Langlands.Endoscopy.Rigid.TateNakayama`
(`TorusObject`, `TorusFamily`, `IsKalethaTorusFamily`). The elliptic endoscopic datum of a quadratic extension `E/F` is
`Langlands.Endoscopy.Data.quadraticDatum` (module `Langlands.Endoscopy.Data.SL2QuadraticDatum`).
The group `SL₂` is `Langlands.GroupScheme.SpecialLinear.groupScheme (Fin 2)` (module
`Langlands.GroupScheme.SpecialLinear`) and the norm-one torus `E¹` is
`Langlands.GroupScheme.WeilGm.normOne`, as a commutative group scheme `WeilGm.normOneCommGroupScheme`
(module `Langlands.GroupScheme.Torus.WeilRestrictionNormOne`).

## Setting

Throughout, `F` is a local field of characteristic `0` with separable closure `K` and local
invariant `inv : H²(Γ, K^×) → ℚ/ℤ` (`IsLocalInvariant`, which allows `p`-adic fields and `ℝ`;
`ℂ` has no quadratic extension, so the statements are empty for it), `W` is Kaletha's
canonical extension of `Γ` by `u` (`W.IsCanonical inv`) and `iotaT` is a family of maps
`ι : Ȳ_{+,tor} → H¹(u → W, Z → S)` with the properties of Theorem 4.8
(`IsKalethaTorusFamily inv W iotaT`). The group `G` is given as a `ReductiveObject` `XG` with an
isomorphism `XG.G ≅ SL₂` and with `Z(K)` of order `2`, so `Z = μ₂` is the centre of `SL₂`. The
endoscopic group is a `ReductiveObject` `XH` with `XH.G ≅ E¹` for a quadratic extension `E/F`
(`Module.finrank F E = 2`), and `ṡ : ReductiveDualPlus hXH` with `IsRefinedEndoscopicDatum`
refines `quadraticDatum τ q hq h₂`. So `(H, ṡ)` is the elliptic endoscopic datum of `SL₂` whose
group is the anisotropic torus `E¹`, with `s = -1 ∈ Ĥ = ℂ^×`. The isomorphisms are hypotheses: no
`ReductiveObject` is built here. The module `Langlands.Endoscopy.Data.SL2EndoscopicGroup` proves
(`quadratic_isEndoscopicGroup`) that `E¹` is an endoscopic group of `SL₂` for `quadraticDatum`.

The factor (5.1) of a rigid inner twist `t = (ψ, z) : G → G'` realized by `Z` is
`Δ[ṡ, t](γ, δ') = Δ(γ, δ) · ⟨inv(δ, δ'), ṡ_{γ,δ}⟩⁻¹`, where `Δ` is a transfer factor of the
quasi-split group `G`, given as a parameter, `δ ∈ G(F)` is stably conjugate to `δ' ∈ G'(F)`, and
the pairing is that of `inv(δ, δ') ∈ H¹(u → W, Z → S)` with the image `ṡ_{γ,δ}` of `ṡ` in
`π₀(Ŝ̄^+)`. `IsRigidFactorTerms … a b` records a choice of all these data with `a = Δ(γ, δ)` and
`b` the pairing term; `IsRigidFactorValue … v` says `v = a · b⁻¹` for some such choice.

## `NormOneRigidH1Statement`

For an object `[Z → S]` of Kaletha's category `𝒯` (`X : TorusObject F`, `X.IsValid K`) with
`S ≅ E¹` and `Z(K)` of order `2`, the set `H¹(u → W, Z → S)` (`SchemeRigidH1 W X.z`) has four
elements.

Mathematical origin. `Z` is then `μ₂ ⊂ E¹`. Write `Y = X_*(S) = ℤ`, on which the non-trivial
element of `Gal(E/F)` acts by `-1`, and `Ȳ = X_*(S/Z) = ½ℤ`. Then `I Y = 2ℤ`, the norm `1 + σ`
vanishes on `Y`, and the group `Ȳ_{+,tor}` of Theorem 4.8 is `½ℤ/2ℤ`, cyclic of order `4`. The
ordinary cohomology `H¹(Γ, E¹) = F^×/N(E^×)` (the image of `Y/IY = ℤ/2ℤ`) has order `2`. Proof
idea: a family with `IsKalethaTorusFamily` is a bijection `Ȳ_{+,tor} → H¹(u → W, Z → S)` for
every object, and the order of `Ȳ_{+,tor}` is unchanged under the isomorphism `S ≅ E¹`.

## `SL2RigidPairingStatement`

With the setting above, let `t = (ψ, z)` be a rigid inner twist of `G` realized by `Z`. Over a
`p`-adic field, `SL2RigidH1Statement` in `Langlands.Endoscopy.Rigid.SL2Statement` states that
there are two classes: the trivial one (`G' = SL₂`) and the one of `G'(F) = SL₁(D)` for the
quaternion division algebra `D` over `F`. The statement below distinguishes only the trivial
class from the others, and so applies over `ℝ` as well.

1. For every choice of terms `a`, `b` of (5.1) at `(γ, δ')`: `b² = 1` if the class of `t`
   (`t.cohomologyClass`) is that of the trivial twist `RigidInnerTwist.trivial`, and `b² = -1`
   otherwise. On `SL₁(D)` the pairing term is `± i`.
2. If `v` is a value of (5.1) for `ṡ` at `(γ, δ')`, then `v` is a value for `ṡ⁻¹` when the class
   of `t` is trivial, and `-v` is a value for `ṡ⁻¹` when it is not. Here `ṡ` and `ṡ⁻¹ = -ṡ` are
   the two lifts of `s = -1`, and the quasi-split factor `Δ` is the same for both.

Mathematical origin. The second part is Kaletha's explanation (printed p. 610) of the sign
ambiguity of the transfer factors for `SL₁(D)` in Shelstad's treatment of `SL₂`: the transfer of
the stable character of an anisotropic torus to `SL₁(D)` is determined up to the choice of the
lift `ṡ` of `s`, and the two lifts give opposite signs. Labesse–Langlands, §2 (printed p. 730),
define `Δ(γ) = λ(L/F, ψ) κ((γ₁ − γ₂)/(γ₁⁰ − γ₂⁰)) |(γ₁ − γ₂)²/γ₁γ₂|^{1/2}` and note that
"different choices of `ψ` and `γ⁰` lead either to `Δ(γ)` once again or to `-Δ(γ)`"; in §4
(printed pp. 748–749) they use the same `Δ` for the multiplicative group of a quaternion algebra.
Here the sign on `SL₂` is fixed by `Δ`, while on `SL₁(D)` the choice of `ṡ` fixes it.

Proof idea. Identify `inv(δ, δ')` with `ȳ ∈ ½ℤ/2ℤ` by `ι`. In the coordinate `w = ṡ(½)` on
`Ŝ̄ = ℂ^×` one has `w² = s = -1`, and `⟨ι(ȳ), ṡ⟩ = w^{2ȳ}`. The image of `inv(δ, δ')` in
`H¹(u → W, Z → G)` is the class of `t`. The classes `ι(0)` and `ι(1)` come from
`H¹(Γ, S(K))`; their images in `H¹(u → W, Z → SL₂)` factor through `H¹(Γ, SL₂(K)) = 1`, so they
are trivial, and for them `b ∈ {1, -1}`. The classes `ι(±½)` restrict to a non-trivial
homomorphism on `u`, so their image class is non-trivial, and for them `b = ±i`. Hence the
integral `ȳ` occur exactly for the trivial class of `t`. Replacing `ṡ` by `ṡ⁻¹` replaces `b` by `b⁻¹`, which is `b` when `b² = 1` and `-b` when
`b² = -1`, and keeps `a`.

## `SL2RigidConjugationStatement`

With the setting above, let `t = (ψ, z)` be a rigid inner twist realized by `Z`, and let
`x ∈ G'(K)` be such that `x⁻¹ σ(x)` is central for every `σ ∈ Γ`, so that conjugation by `x`
preserves `G'(F)`. Let `a ∈ F^×` and `r ∈ K` with `r² = a` and `σ(x) = x` exactly when
`σ(r) = r`. If `δ'₂ = x δ' x⁻¹` (an equality in `G'(K)` of the images of `δ', δ'₂ ∈ G'(F)`), then
for every value `v` of (5.1) at `(γ, δ')` the number `η(a) · v` is a value at `(γ, δ'₂)`, where
`η(a) = 1` if `a` is a norm from `E^×` and `η(a) = -1` otherwise (the condition is
`a ∈ (Units.map (Algebra.norm F)).range`).

The typical case: for `h ∈ GL₂(F)` (`G' = SL₂`) or `h ∈ D^×` (`G'(F) = SL₁(D)`), with `a` the
determinant, resp. the reduced norm, of `h`, take `x = h/r`. Conjugation by `h` is then the
conjugation by `x`.

Mathematical origin. This is the character `κ` of Labesse–Langlands: in §2 (printed pp. 728–729)
the `G(F)`-classes in the stable class of `γ` are `𝔇(T) ≅ F^×/N L^×` through `h ↦ det h`, and the
stable distribution is `Φ^{T,κ}(γ, f) = Δ(γ) Σ_{δ ∈ 𝔇(T)} κ(δ) Φ^δ(γ, f)`. In §4 (printed
pp. 748–749) the same holds for `D^×` with `ω(Nm h) = κ'(δ)`, `ω` the quadratic character of the
extension. So the factor changes by `κ(det h)`, resp. `κ'(Nm h)`, under conjugation by `h`.

Proof idea. Use the same `δ` and torus `S`, and replace `g` with `ψ(g δ g⁻¹) = δ'` by
`ψ⁻¹(x) g`. The new invariant is the old one multiplied by the class of the Kummer cocycle
`σ ↦ σ(r)/r ∈ μ₂ ⊂ S(K)`, whose class in `H¹(Γ, S(K)) = F^×/N(E^×)` is the class of `a`. This
class lies in the image of `Y/IY`, so its pairing with `ṡ` is `s = -1` on the non-trivial
element and `1` on the trivial one.
