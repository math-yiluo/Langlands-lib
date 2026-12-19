# The generic fibre of a reductive model over a nonarchimedean local field

Let \(F\) be a nonarchimedean local field with ring of integers \(\mathcal O\),
and let \(G\) be a group scheme over \(F\) with an integral model
\(\mathcal G\) over \(\mathcal O\) (`LocalFieldIntegralModel F G`): a group
scheme over \(\mathcal O\) with an isomorphism of its generic fibre
\(\mathcal G_F\) with \(G\) (`LocalFieldIntegralModel.genericIso`). When
\(\mathcal G\) is reductive in the sense of `IsReductive` (smooth affine with
connected reductive geometric fibres, as in Conrad, *Reductive group schemes*,
Definition 3.1.1), the generic fibre \(G\) is a connected reductive group over
\(F\). This file records the two consequences used for groups carrying
hyperspecial models.

## Results

- `smooth_of_isReductive_model`: if `IsReductive M.group` for an integral model
  `M` of `G`, then the structure morphism of `G` is smooth. The model is smooth,
  smoothness is stable under the base change to the generic fibre, and the
  generic fibre is isomorphic to `G`.
- `isConnectedReductive_of_isReductive_model`: under the same hypothesis,
  `IsConnectedReductive G`. The base change of a reductive group scheme along
  the generic point `Spec F → Spec 𝒪` is connected reductive
  (`IsReductive.isConnectedReductive_baseChange`), and connected reductivity
  is invariant under isomorphism (`IsConnectedReductive.of_iso`).
