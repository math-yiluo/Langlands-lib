# Passing an Iwasawa integration formula through a Levi subgroup

Module `Langlands.Representation.Archimedean.StageIwasawa`, namespace
`Langlands.Archimedean.StageIwasawa`. It is generic in a group `G` with measurable
multiplication.

`lintegral_levi_stage` turns an Iwasawa formula through a Borel subgroup into one through a
parabolic subgroup. Let `G` be a group with a measurable space structure in which multiplication
is measurable (`MeasurableMul₂ G`), let `β : X → G`, `υ : U → G`, `ι : M → G`, `κ : K → G` and
`l : K_M → G` be measurable maps from measurable spaces, let `μX`, `μU`, `μM` and `ν` (on `K`)
be s-finite measures, `ν_M` a probability measure on `K_M`, `μG` a measure on `G` and
`c_B, c_M ∈ [0, ∞]`. Suppose, for all measurable functions `f, h, φ : G → [0, ∞]`,

- `hB`: `∫⁻_G f dμG = c_B ∫⁻_X ∫⁻_U ∫⁻_K f(β(x) υ(u) κ(k))` (Borel coordinates `β(x) υ(u)`
  followed by `K`);
- `hM`: `∫⁻_M h(ι(m)) dμM = c_M ∫⁻_X ∫⁻_{K_M} h(β(x) l(j))` for the Levi `ι(M)`, through the same
  `β(X)` and `l(K_M)` (in the application a compact group) with the probability measure `ν_M`;
- `hconj`: for every `j`, `∫⁻_U φ(l(j) υ(u) l(j)⁻¹) dμU = ∫⁻_U φ(υ(u)) dμU`;
- `htrans`: for every `j`, `∫⁻_K φ(l(j) κ(k)) dν = ∫⁻_K φ(κ(k)) dν`.

Then `c_M ∫⁻_G f dμG = c_B ∫⁻_M ∫⁻_U ∫⁻_K f(ι(m) υ(u) κ(k))` for every measurable `f ≥ 0`.

The proof applies `hM` to the measurable function `h(g) = ∫⁻_U ∫⁻_K f(g υ(u) κ(k))`. By `hconj` and `htrans`,
`h(β(x) l(j)) = h(β(x))`, so the integral over the probability space `K_M` drops out and both
sides reduce to `c_B c_M ∫⁻_X h(β(x))` through `hB`.
