# The Corrections identity from the local identity and the relations `(*)`

The module `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceCorrectionReduction` proves
that the local identity `KPLocalExceptionalSphericalWhittakerStatement` (Theorem I.4.2 of Kazhdan
and Patterson, *Metaplectic forms*, at `h = 1` with Proposition I.2.4) and the relations
`KPThetaWhittakerPlaceRelationsStatement` (the relations `(*)` of p. 119 at an added place) imply
the identity `KPThetaWhittakerPlaceCorrectionStatement` of the *Corrections to: Metaplectic forms*,
p. 419. It proves none of the three statements. The notation is that of
`KPThetaWhittakerPlaceCorrectionStatement.md` and
`KPLocalExceptionalSphericalWhittakerStatement.md`.

## Results

- `kpThetaWhittakerPlaceCorrectionProperties_of_relations`: for every cover `D` and data as in
  `KPThetaWhittakerPlaceCorrectionProperties`,
  `KPLocalExceptionalSphericalWhittakerProperties D c hA σ ε →
  KPThetaWhittakerPlaceRelationsProperties D c hOpen hπ hA σ hσ ε μ →
  KPThetaWhittakerPlaceCorrectionProperties D c hOpen hπ hA σ hσ ε μ`.
- `kpThetaWhittakerPlaceCorrectionStatement_of_relations`:
  `KPLocalExceptionalSphericalWhittakerStatement.{u} → KPThetaWhittakerPlaceRelationsStatement.{u} →
  KPThetaWhittakerPlaceCorrectionStatement.{u}`, by applying the previous result to the number
  field cover of `KPThetaWhittakerStatement`.

## Proof of `kpThetaWhittakerPlaceCorrectionProperties_of_relations`

Given the data of the Corrections identity, apply the local identity to `ω, l, H, ω', ψ` and the
relations to all the data; they give finite sets `S₁` and `S₂`. The last condition of
`IsKPLocalMaximalAbelianFamily` says that `D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v` for
all but finitely many `v`; let `S₃` be the finite set of the other places, and take
`S₀ = S₁ ∪ S₂ ∪ S₃`.

Let `S ⊇ S₀`, `v ∉ S`, `c'` a coefficient function at `S ∪ {v}`, `μv` with `IsKPPlaceHaar v μv`
and `η ∈ H̃_𝔸(S)`, and put `c_v(u) = c'(η ι_v(u))`.

1. The relations at `S` give `IsKPLocalLongKernelCoefficient D hA v μv ψ_v (H v) χ_v c_v`.
2. The transformation law: let `m ∈ H v` and `u ∈ H̃_v`. Since `v ∉ S₃`,
   `commute_localEmbedding_of_mem_kpPlaceSetTorus` shows that `η` commutes with `ι_v(m)`, so
   `c_v(m u) = c'(ι_v(m) · η ι_v(u))`. The element `ι_v(m)` is
   `kpLocalSubgroupEmbedding D H v m`, which lies in `kpPlaceSetCover D (S ∪ {v})`, and
   `η ι_v(u) ∈ H̃_𝔸(S ∪ {v})` (`localEmbedding_mem_kpPlaceSetTorus`, `kpPlaceSetCover_mono`). The
   transformation law of the coefficient function `c'` (the second component of
   `IsKPThetaWhittakerCoefficientAt`) gives
   `c'(ι_v(m) · η ι_v(u)) = (ω'(ι_v m) δ^{1/2}(ι_v m))⁻¹ c'(η ι_v(u))`, and
   `coe_kpLocalSphericalCharacter` identifies the factor with `χ_v(m)⁻¹`. Hence
   `c_v(m u) = χ_v(m)⁻¹ c_v(u)`.
3. Since `v ∉ S₁`, the local identity applies to `μv` and `c_v` and gives
   `∑ᶠ_x c_v(u_x) J_v(u_x) = T_v c_v(1)`, and `c_v(1) = c'(η ι_v(1)) = c'(η)` since `ι_v` is a
   homomorphism.
