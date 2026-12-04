# The coroot defect of the Steinberg Kazhdan–Patterson cocycle

The module `Langlands.Covering.KazhdanPatterson.KPSteinbergCorootDefect`
studies the canonical coroot lifts of the cover defined by
`steinbergKPCocycle`. The defect does not follow from the construction
alone; it is controlled by two hypotheses. If \(\psi\) takes the value
\(H(x,y)^{-1}\) on the Steinberg torus defect of every root (hypothesis
`hψ`), the coroot lifts have the inverse symbol \(H(x,y)^{-1}\) as their
multiplicative defect. If moreover the cocycle is given on the diagonal torus
by the normalized diagonal formula `torusPairing H c` (hypothesis `hσ`), this
defect is the cocycle defect of the section. So the cocycle then satisfies
the condition `KPCorootSectionDefect` of
`Langlands.Covering.KazhdanPatterson.KPRankOneBruhat`.

## Setting

\(\psi\) is a homomorphism from the kernel of the projection of the type A
Steinberg group onto \(\mathrm{SL}_{r+1}(F)\) to \(\mu_n(F)\), the kernel
being central (hypothesis `hc`). `steinbergPushoutCocycle hc ψ` is the cocycle
\(\sigma_p\) of the pushout extension of \(\mathrm{SL}_{r+1}(F)\), and
`steinbergKPCocycle hc ψ n hn hA H c` is the cocycle \(\sigma\) of
\(\mathrm{GL}_r(F)\) obtained from the normalized Bruhat section \(s\) of the
pushout (`steinbergBruhatSection`). The theorem `steinbergKPCocycle_apply_eq`
records its definition:
\[
  \sigma(g,h)=\kappa\bigl(s(\iota g)\,s(\iota h)\,s(\iota g\,\iota h)^{-1}\bigr)\,
  H(\det g,\det h)^{c+1},
\]
where \(\iota\) is `determinantEmbedding` and \(\kappa\) reads off the
coefficient of an element over the identity.

## Results

- `determinantEmbedding_transvectionUnit`: \(\iota\) sends the transvection
  \(1+aE_{ij}\) of \(\mathrm{GL}_r\) to the transvection with the same
  indices in \(\mathrm{SL}_{r+1}\).
- `steinbergDetOneMap`: on the determinant-one part `kpDetOnePreimage σ` of
  the extension of \(\sigma\), the map \((a,g)\mapsto a\cdot s(\iota g)\) into
  the extension of \(\sigma_p\) is a homomorphism. Its image lies over
  \(\iota g\) (`projection_steinbergDetOneMap`).
- `steinbergDetOneMap_transvectionPowerLift`,
  `steinbergDetOneMap_rootCorootPowerLift`: this homomorphism sends the
  canonical root lifts and coroot lifts of the determinant-one part to the
  canonical root lifts and coroot lifts of the pushout, in the same two
  coordinates of \(\mathrm{SL}_{r+1}\).
- `steinbergKPCocycle_kpCorootLift_mul`: if
  \(\psi\) takes the value \(H(x,y)^{-1}\) on the Steinberg torus defect of
  every root (hypothesis `hψ`), then for distinct positions \(i\neq j\) in
  `Fin r`
  \[
    h(x)\,h(y)=H(x,y)^{-1}\,h(xy)
  \]
  for the coroot lift `kpCorootLift`.
- `steinbergKPCocycle_corootSectionDefect`: if moreover \(\sigma\) is given on
  the diagonal torus by `torusPairing H c` (hypothesis `hσ`), then
  `KPCorootSectionDefect σ hij` holds. Indeed
  `torusPairing_kpRootDiagonal` evaluates the pairing of the two coroot
  tuples to \(H(x,y)^{-1}\).

## Proofs

For \(x=(a,g)\) and \(y=(b,h)\) with \(\det g=\det h=1\) the coefficient of
\(xy\) is \(ab\,\kappa(s(\iota g)s(\iota h)s(\iota g\iota h)^{-1})\), because the
determinant twist is \(H(1,1)^{c+1}=1\). Since coefficients are central, the
image of \(xy\) is \(a\,b\,s(\iota g)\,s(\iota h)\), the product of the images.

The homomorphism carries a homomorphic lift of the root group of
\(\mathrm{GL}_r\) at \((i,j)\) to a homomorphic lift of the root group of
\(\mathrm{SL}_{r+1}\) at the same indices, by
`determinantEmbedding_transvectionUnit`. By uniqueness of such lifts
(`transvectionPowerLift_eq_of_hom`) the root lifts correspond, and the coroot
lifts are words in the root lifts.

For the defect, let \(D=h(x)h(y)h(xy)^{-1}\) in the determinant-one part. It
lies over the identity, so \(D=(d,1)\) and its image is \(d\) in the centre
of the pushout. On the other hand its image is the defect of the canonical
coroot lifts of the pushout. The Steinberg homomorphism `steinbergPushoutHom`
carries the Steinberg torus defect of the root \((i,j)\) to that defect
(`typeASteinberg_map_defect_eq_rootCoroot`) and to \(\psi\) of the defect
(`steinbergPushoutHom_kernel`), which is \(H(x,y)^{-1}\) by `hψ`. Injectivity
of the coefficient inclusion gives \(d=H(x,y)^{-1}\).

## Source

The cocycle is the Kazhdan–Patterson cocycle \(\sigma^{(c)}\) of
D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142, [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770),
§ 0.1, pp. 40–41 (PDF pp. 7–8), in the coordinates of the Library modules
`Langlands.Covering.KazhdanPatterson.SteinbergPushout` and
`Langlands.Covering.KazhdanPatterson.SteinbergDefectTransport`. The transport
along the determinant-one part is worked out for the Lean definitions.
