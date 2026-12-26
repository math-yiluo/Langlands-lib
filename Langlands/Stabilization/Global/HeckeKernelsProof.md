# Localization kernels for products of dual centres: proof

`Langlands.Stabilization.Global.heckeKernels` proves
[`HeckeKernelsStatement`](HeckeKernels.md). Assume `KerOneStatement`
([`KerOne`](../Coefficient/KerOne.md)); only its cyclic case is used. Throughout,
\(\Gamma\) is the absolute Galois group \(\mathrm{Gal}(\overline F/F)\) of a number
field \(F\), \(M\) is a finitely generated abelian group with an action \(\rho\) of
\(\Gamma\) having open kernel, and `centreRep ρ` is the \(\Gamma\)-module
\(\widehat T(\rho)=\operatorname{Hom}_{\mathbb Z}(M,\mathbb C^\times)\), on which
\(\Gamma\) acts through \(\rho\) on the source. Its localization kernel `kerOne ρ hρ`
is the group of classes of \(H^1(\Gamma,\widehat T(\rho))\) that vanish at every
finite place and every real place (`absoluteSha` for the standard place embeddings,
membership by `mem_absoluteSha`).

## A cyclic image gives one factor

If \(\Gamma/\ker\rho\) is cyclic, `cyclicPieces_of_isCyclic` takes \(n=1\) and the
single factor \(N=M\), \(\sigma=\rho\), with projection and inclusion the identity of
\(M\); then \(\sum_i u_ip_i=1_M\) holds trivially.

## Additivity and naturality on cohomology

Four auxiliary lemmas concern the map `coeffMap f n` induced on \(H^n\) by a morphism
\(f:A\to B\) of smooth representations.

- `ProfiniteCohomology.cohomologyMap_add`: `coeffMap (f + g) n = coeffMap f n + coeffMap g n`. The cochain map
  of \(f+g\) is the sum of the cochain maps, checked pointwise on cochains, and the
  induced map on homology is additive (`HomologicalComplex.homologyMap_add`).
  `ProfiniteCohomology.cohomologyMap_finsetSum` extends this to finite sums by induction on the index set, with
  `coeffMap_zero` for the empty sum.
- `coeffMap_comp_map`: for a continuous homomorphism \(\varphi:H\to G\), the map on
  cohomology induced by \(\varphi\) with identity coefficients commutes with coefficient
  maps. Both sides are composites of the functorial maps `map`, and `map_comp`
  reduces the equality to the equality of the composite pairs of homomorphisms and
  coefficient maps.
- `localCohomologyMap_coeffMap_eq_zero`: since a local map `localCohomologyMap Kv ι A n`
  is such a map, for the decomposition homomorphism of the place, a class whose
  localization vanishes keeps a vanishing localization after any coefficient map.
- `eq_zero_of_sum_eq_id`: if morphisms \(\alpha_i:A\to B_i\) and
  \(\beta_i:B_i\to A\) satisfy \(\sum_i\beta_i\alpha_i=1_A\), a class \(x\) of \(A\)
  with \(\alpha_{i*}x=0\) for every \(i\) is zero. Indeed
  \(x=(\sum_i\beta_i\alpha_i)_*x=\sum_i\beta_{i*}\alpha_{i*}x=0\), by `coeffMap_id`,
  `ProfiniteCohomology.cohomologyMap_finsetSum` and `coeffMap_comp`.

## Factors kill the localization kernel

For an equivariant linear map \(u:N\to M\), precomposition \(z\mapsto z\circ u\) is a
morphism `precomp u` from \(\widehat T(\rho)\) to \(\widehat T(\sigma)\) of
\(\Gamma\)-modules; equivariance is the hypothesis \(u(\sigma(g)n)=\rho(g)u(n)\).

Let \(M\xrightarrow{p_i}N_i\xrightarrow{u_i}M\) (\(i<n\)) be the factors given by
`CyclicPieces ρ`, with \(\sum_iu_ip_i=1_M\). In `subsingleton_kerOne` put
\(\alpha_i=\) `precomp` \(u_i:\widehat T(\rho)\to\widehat T(\sigma_i)\) and
\(\beta_i=\) `precomp` \(p_i:\widehat T(\sigma_i)\to\widehat T(\rho)\). The composite
\(\beta_i\alpha_i\) sends \(z\) to \(z\circ u_i\circ p_i\), so
\[
 \Big(\sum_i\beta_i\alpha_i\Big)(z)=\sum_i z(u_ip_i(m))=z\Big(\sum_iu_ip_i(m)\Big)=z(m)
\]
at every \(m\in M\), since \(z\) is additive: \(\sum_i\beta_i\alpha_i\) is the identity
of \(\widehat T(\rho)\). Both `centreRep ρ` and each `centreRep σ_i` are smooth by
`centreRep_smooth`.

Let \(x\in\) `kerOne ρ hρ`. By `localCohomologyMap_coeffMap_eq_zero` at every finite
place and every real place, \(\alpha_{i*}x\) lies in `kerOne σ_i`. The action
\(\sigma_i\) has open kernel and cyclic image, so `kerOne σ_i` is a subsingleton by the
cyclic case of `KerOneStatement`, and \(\alpha_{i*}x=0\). Then \(x=0\) by
`eq_zero_of_sum_eq_id`. Every element of `kerOne ρ hρ` is therefore zero, which is the
second half of the first assertion.

## The coefficient (3.2.6)

For `A : GlobalData F D` with `CyclicPieces A.G.ρ` and `CyclicPieces A.H.ρ`, the first
assertion makes both localization kernels subsingletons. Each contains zero, so each
has exactly one element and `kernelOrder`, its `Nat.card`, equals \(1\)
(`Nat.card_unique`). Hence `k A`, the quotient of the two kernel orders, is \(1\), and
substituting \(k=1\) in the definition of `arthurCoefficient` gives
\[
 |\pi_0(\kappa_G)|^{-1}\,|\overline Z(\widehat G')^\Gamma|^{-1}\,
 |\operatorname{Out}_G(G')|^{-1},
\]
written in Lean as `(componentOrder (kappaG L) : ℚ)⁻¹ * (barredCentreOrder D : ℚ)⁻¹ *
(Nat.card D.Out : ℚ)⁻¹`.
