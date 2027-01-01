# From the remaining stable forms to support at absent sites

`RemainingSitesStatement` is a conditional reduction in the exhaustion
argument for Arthur, *The Endoscopic Classification of Representations*,
§1.5, pp. 45–46, and Mok, *Endoscopic Classification of Representations
of Quasi-Split Unitary Groups*, pp. 34–35. It concerns the support of the
ordinary discrete traces before the multiplicity comparison. The reduction
uses the Hecke expansion and positivity formalism of the Library.

Fix a spectral expansion with `U.AtParameters A₀ Y`, lower support `R.Below n`,
frames, charts away from finitely many places and the opposite-block rule.
For each simple site choose its target and source. For each parameter $ψ$
let $D_ψ$ consist of the simple sites where $ψ$ is neither admissible nor
proper for that source. The hypotheses include

* `RemainingForms` for the complement of $D_ψ$, still including the product
  sites, and `SiteLocalizations` for the omitted coordinates,
* `SelectedLabels` on every level of each ordinary model, with counted
  residual data when a residual site occurs, and
* `ProjectedProducts` on each proper product below an absent simple site.

The statement takes as premises the implications for selected labels,
residual transport, product projection, omitted sites, absent components,
stable factors, product range, block cancellation, lower induction and
residual support. On the original simple family it concludes that every
omitted selected fibre is empty and its discrete trace is zero. It supplies
`SiteProbes`, `StableFactors` and `LowerInducing` in the displays used by
`GroupedAtSites`. This does not construct the shorter transfer identity or
supply local packets. Emptiness concerns the discrete isotypic parts at a
joint spectral label.
