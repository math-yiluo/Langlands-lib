# Proof of the quasi-split cover construction

The proof of `quasiSplit` follows Constructions 2.3.1 and 2.3.3 of
T. Kaletha, *Covers of reductive groups and functoriality*, arXiv
2209.14357v2, pp. 20–22. The input hypotheses are detailed in `QuasiSplit`.

* `barToPseudo_surjective` factors the lattice projection as the quotient
  by the image of the simply connected cocharacters followed by the
  bijection given by `algebraicFundamentalGroupComparison`. Its composite
  with the simply connected cocharacter map is zero. The last clause of
  `hyperCocycle` now gives the surjection on Pontryagin duals of Definition
  2.1.9.
* For any given lift, `splitCentralCover` uses `finitePushout` and
  composes with the continuous comparison map. Projection of the composite
  recovers the original map to the base. `bothCovers` applies this argument
  twice, first to the initial extension and then to the pushout obtained
  from `compactPushoutAt`. Surjectivity of the map between the total
  groups follows from surjectivity on the kernels by
  `centralPushoutFromOld_surjective`.
* The affine point results give Hausdorff topological groups for $T(F)$
  and $G(F)$ and local compactness for $T(F)$. Apply `torusSplitting` to
  the identity family of hypercocycles. This supplies the lift $\sigma$
  with its evaluation formula and the topologically exact extension of
  $T(F)$. Apply `presentation` to this extension and the given presentation
  of Lemma 2.3.2. The lift from the kernel of the presentation's torus
  projection, precomposed with its prescribed identification with
  $G_{sc}(F)$, projects to the derived covering map by the compatibility
  in `IsAdmissiblePresentation`. Finally `bothCovers` gives the asserted
  conclusions for (2.1.2), (2.1.1) and their finite pushouts.
