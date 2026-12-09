# Archimedean smoothness of restricted tensor products on the number field cover

The module `Langlands.Covering.KazhdanPatterson.KPArchimedeanTensorSmooth` shows that a restricted
tensor product `f = D.restrictedTensor F` (`KPPlaceSetRestrictedTensor`) on the number field cover
of `GL_r(𝔸_K)` is smooth in the archimedean directions (`IsArchimedeanSmooth`, one of the
conditions of the induced space `borelInducedFunctions`) when its local factors at the infinite
places are. The setting is a restricted product cocycle `D` over the tame levels whose lifted
levels are open at almost all places (`hOpen`), with the adelic topology `D.adelicTopology`. All
declarations are in the namespace `Langlands.KazhdanPatterson`.

- `exists_isOpen_eq_one_of_right_eq_one` (theorem): if the projection of the local cover `E_v` is
  a local homeomorphism, some open neighbourhood `U` of the identity meets the kernel of the
  projection only in the identity: `k ∈ U` and `k.right = 1` imply `k = 1`.
- `IsGenuineLocalFactors.isArchimedeanSmooth_restrictedTensor` (theorem): **archimedean
  smoothness of a restricted tensor product.** Let `F` satisfy `IsGenuineLocalFactors χ F`, let
  every local projection be a local homeomorphism, and let every factor at an infinite place `w`
  have smooth slices: for every `g ∈ E_w` there is a smooth function `h` on `GL_r(K_∞)` with
  `F_w(g y) = h(x)` for all `y` near the identity and all `x ∈ GL_r(K_∞)` whose `w`-component is
  the projection of `y`. Then `f` is smooth in the archimedean directions.

  At a point `e = D.coverMap ζ₀`, take open neighbourhoods `U_v` of the identity: at a finite
  place, the lifted level when it is open (its elements over the identity are trivial) and
  otherwise the neighbourhood of the previous theorem; at an infinite place `w`, a neighbourhood
  on which the slice of `F_w` at `ζ₀_w` is given by the function `h_w`. The image under `D.coverMap` of
  the box `∏_v U_v` is a neighbourhood of the identity. An element `y` of it over the archimedean
  element `x` is `D.coverMap ζ` with `ζ_v` over the identity at the finite places, hence `ζ_v = 1`
  there, and `ζ_w` over the `w`-component of `x` at the infinite places. Therefore
  `f(e y) = ∏ᶠ_v F_v(ζ₀_v ζ_v) = c · ∏_w h_w(x)`, with `c` the product of the factors at the finite
  places, and this is smooth in `x` by `prod_mem_archimedeanSmoothFunctions`.
