# Global frames of relative differentials are invariant under unital families

The module `Langlands.AlgebraicGeometry.GlobalFrameInvariance` proves that a global frame of
the relative differentials of a smooth, proper, geometrically connected morphism with a
section is fixed by every family of endomorphisms which is the identity over the section.
The module states this for a general morphism; applied to an abelian variety, whose
translations form such a family, it says that every global frame of `Ω_{B/K}` is
translation invariant. All declarations are in the namespace
`Langlands.Scheme`. Transport of forms is `formTransport` from the module
`Langlands.AlgebraicGeometry.RelativeFormTransport`.

## Setting

Let `f : B ⟶ S` be a morphism of schemes and `η : S ⟶ B` a section, `hη : η ≫ f = 𝟙 S`.
The fibre product `B ×_S B` is `pullback f f`, with projections `pr₁ = pullback.fst f f` and
`pr₂ = pullback.snd f f`. Relative differentials on `B ×_S B` are taken relative to `pr₂`.

- `unitFibreInclusion f η hη : B ⟶ B ×_S B` is `pullback.lift (𝟙 B) (f ≫ η) _`, the map
  `x ↦ (x, η(f(x)))`. The lemmas `unitFibreInclusion_fst` and `unitFibreInclusion_snd`
  give its two components `𝟙 B` and `f ≫ η`.
- `appLE_top_top` states that `g.appLE ⊤ ⊤ h` is `g.appTop`.

From now on `f` is smooth, proper and geometrically connected (instance arguments
`Smooth f`, `IsProper f`, `GeometricallyConnected f`).

- `unitFibreInclusion_appTop_injective`: the map on global functions
  `Γ(B ×_S B, ⊤) → Γ(B, ⊤)` induced by `unitFibreInclusion f η hη` is injective. By
  `Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions`, applied to `f` and to
  its base change `pr₂` (smooth, proper and geometrically connected by base change), both
  `f.appTop` and `pr₂.appTop` are bijective, so every global function on `B ×_S B` is the
  pullback of a global function `k` on `S` along `pr₂ ≫ f`. The composite
  `unitFibreInclusion f η hη ≫ pr₂ ≫ f` equals `f`, so the restriction of that function
  to `B` is `f.appTop k`, and `f.appTop` is injective.

## Invariance of frames

Let `E : SheafOfModules.free κ ≅ relativeDifferentials f` be a global frame of `Ω_{B/S}`
with finite index type `κ`, and let `m : B ×_S B ⟶ B` satisfy `wm : m ≫ f = pr₂ ≫ f` and
`hm : unitFibreInclusion f η hη ≫ m = 𝟙 B`. Then `m` is a morphism over `S` from `B ×_S B`,
viewed over `B` through `pr₂`, to `B`, that is, a family of endomorphisms `m_b` of the
fibres of `f`, parametrized by points `b` of `B`, with `m_{η} = id`.

`formTransport_globalSectionBasis_of_unitFibre` proves, for every open `V` of `B ×_S B` and
every `i : κ`,

`formTransport m f wm h (globalSectionBasis E ⊤ i) = globalSectionBasis (baseChangeFrame f f E) V i`,

that is, the transport of the frame along `m` is the frame `pr₁^* E` of `Ω_{B ×_S B / B}`:
the base change of `f` along `f` has structure morphism `pr₂`, and the frame `E` is pulled
back along `pr₁` to the differentials relative to `pr₂`.

The proof works over `V = ⊤` and then restricts with `formTransport_restrict` and
`globalSectionBasis_restrict`. Write `ω = m^* E_i` in the basis `F = pr₁^* E`:
`ω = Σ_k c_k F_k` with `c_k` global functions on `B ×_S B`. Let `j = unitFibreInclusion f η hη`,
a commutative square over `η` (`j ≫ pr₂ = f ≫ η`), and let `τ` be transport along it. By
`formTransport_comp` and `formTransport_id`, `τ(ω) = (j ≫ m)^* E_i = E_i` and
`τ(F_k) = (j ≫ pr₁)^* E_k = E_k`, using `hm` and `unitFibreInclusion_fst`; the base change
of `η ≫ f = 𝟙 S` is handled by `formTransport_congr`. As `τ` is semilinear,
`Σ_k j^*(c_k) E_k = E_i`, so the coordinates `j^*(c_k)` are those of `E_i`, namely `1` for
`k = i` and `0` otherwise. By `unitFibreInclusion_appTop_injective`, `c_k` itself is `1`
for `k = i` and `0` otherwise, so `ω = F_i`.

No group law is used: any family `m` which is the identity over the section has this
property.

## Translations

`formTransport_globalSectionBasis_translate` specializes the result to translation by a
family of points. Let `fX : X ⟶ T` and `tS : T ⟶ S`, let `s : T ⟶ B` with `s ≫ f = tS` be a
family of points of `B` over `T`, and let `L : X ⟶ B ×_S B` satisfy
`L ≫ pr₂ = fX ≫ s`. Then the transports of the frame member `E_i` along `L ≫ m` and along
`L ≫ pr₁`, both over `tS`, are equal on every open `V` of `X`. For `L = (x, fX ≫ s)` this
says that `(x ↦ m(x, s))^* E_i = x^* E_i`: translating by `s` does not change the
pulled-back frame. The proof rewrites `tS` as `s ≫ f`, splits the transport along
`L ≫ m` with `formTransport_comp`, applies `formTransport_globalSectionBasis_of_unitFibre`
and `globalSectionBasis_baseChangeFrame`, and recombines with `formTransport_comp`.

The module does not mention group schemes. For an abelian variety `B` over a field `K`
with unit section `e`, the multiplication with its arguments exchanged, `m(x, b) = b · x`,
is a family as above (`hm` is the unit law), and then `L ≫ m` is the left translation
`x ↦ s · x`.

## Provenance

The module is an internal derivation. It proves, by the argument above, the classical fact
that every global differential form on an abelian variety is translation invariant, here
for relative one-forms and global frames of `Ω_{B/S}` over an arbitrary base. The page of
the module `Langlands.AbelianScheme.OmegaMinimalOpenStatement` explains how Bosch,
Lütkebohmert and Raynaud, *Néron Models* (1990), §4.3, use a translation-invariant
differential form `ω`. The implemented proof uses only the transport calculus of
`Langlands.AlgebraicGeometry.RelativeFormTransport` and the theorem
`Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions` (module
`Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof`) on global
functions of a smooth, proper, geometrically connected morphism.
