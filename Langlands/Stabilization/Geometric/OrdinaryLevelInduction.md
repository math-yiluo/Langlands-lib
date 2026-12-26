# The induction in Proposition 10.3 and Corollary 10.4

`OrdinaryLevelInductionStatement` combines the invariant expansion (2.8),
the recursion of §7, the unramified identities of §8 and the proper Levi
calculation of §10 in James Arthur, *A stable trace formula I. General
expansions*, especially pp. 137–141. It isolates the induction behind the
replacement of the smaller differences in (10.12) on p. 139.

## Scope and inputs

Fix a solution of the ordinary coefficient recursion, with `OrdinaryFamily.Inputs`
and `Solution.Levels`. These supply the invariant series, the Hecke and
transfer realizations, local normalization, Levi induction and restriction
laws, and the invariant formula at sufficiently large sets of places.
The settings in a set \(P\) must include, with each member, its immediate
proper auxiliary settings. All use the same solution. The rank decreases
with derived dimension, and for the equal-dimension transition from a
non-quasi-split group to its quasi-split form.

`StableLevels` specifies the unramified stable functions \(s_M^G\), the
quasi-split Levi hypotheses and three sets of places for each setting.
`LocalInputs` requires discreteness on the extended endoscopic indices
and
\[
  V_{\rm ram}\cup V_{\rm fund}\subseteq V\cup V_{\rm extra}.
\]
In the usual range take \(V_{\rm extra}=\varnothing\). If \(V\) is reduced,
the same local inputs must hold also at newly used places in
\(V_{\rm extra}\). The choice of an exceptional set alone gives no local
identity.

For each test \(f\) on \(V\), choose matching representatives \(g_e\) at
the proper data on \(V\). These are fixed before choosing the threshold
for \(S\). For all sufficiently large \(S\supseteq V\) in the specified
range, `ComparisonRows` gives the following inputs.

* On the full group use the support and product conditions `ProductDomains`,
  the §8 local models for the unit and the identifications of products,
  images and weights in `TransferProducts`.
* On proper Levis use the chosen constant terms, local factorization of
  transfer, ramified models, finite support and admissibility conditions of
  `LeviLevelData` and `StableLarge`. The elliptic vanishing used here is
  on the smaller Levis. The preimages of elliptic products must lie in
  the indicated extended domains, and a stable product must have stable
  first component.
* On the auxiliary groups use the same enlargement and unit for the
  transfer and the smaller expansion, together with product support,
  constant terms, admissibility and the smaller elliptic vanishing in
  `EllipticAt` and `StableInputs`.
* Use the identifications of proper Levi labels, Weyl ratios, weights
  and individual stable summands in `PairClasses` for Lemma 10.2.
  `stableSummand` uses the actual elliptic row and constant term in the
  smaller problem. `LevelProducts` gives local models and factorization
  through the transferred constant term, zero at a Levi missing from the
  group. `Classes` and `Transport` identify the corresponding rows on
  the group, including its identity term when quasi-split.

For each immediate auxiliary setting assume `Products` (support of the
products and stability of the first factor) and `GlobalOne` (elliptic
Global Theorem 1 on that group and its proper Levis at large sets).
The smaller orbital comparisons and (10.11) are obtained by induction.

## Conclusions

`Result` provides the data for `OrdinaryPassageStatement` with precisely
the chosen stable functions, and proves `Formulas`. This includes (10.10),
(10.11), the vanishing of the difference outside the stable orbital
domain, and a simultaneous threshold on each stable semisimple part.
The factors of the proper Levi terms are \(|W_0^M|/|W_0^G|\).

Under `Products` and `GlobalOne` at the setting itself, `GlobalOnePrime`
gives the orbital coefficient comparisons, equality of the endoscopic and
invariant orbital forms, identification with the supplied invariant form,
stability of the quasi-split residual form and the corresponding statements
on each stable semisimple part.
