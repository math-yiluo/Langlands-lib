# Finite-dimensional restriction and induction in stages

Let $H\xrightarrow{\kappa} L\xrightarrow{\iota}G$ be continuous homomorphisms
with pairs $E$ for $\kappa$ and $D$ for $\iota$. In
`Langlands.Parahoric.Coefficients`, `FD k G` denotes the full subcategory
of finite-dimensional smooth representations over a field $k$.

* `fdStagesRes` restricts `stagesRes` to these subcategories, assuming
  $G,L$ Hausdorff profinite of invertible pro-order in $k$. For $H$ a group
  with topology suffices. The theorems `fdStagesRes_hom` and `fdStagesRes_inv`
  identify the underlying components. In particular the forward comparison
  forgets the intermediate subtype and sends the two successive projections
  to the single projection by `stagesRes_project`.
* `fdStagesInd` restricts `stagesInd` assuming also $H$ Hausdorff profinite
  of invertible pro-order in $k$ and `D.IsProduct`, `E.IsProduct`.
  `Pair.stages_isProduct` gives the combined closed product, so `fdInd`
  applies to all three pairs. `fdStagesInd_hom` and `fdStagesInd_inv` identify
  both components with their smooth counterparts. Thus `stagesInd_apply`
  gives $x(g)(1)$, `stagesInd_inv_apply` gives $y(\iota(l)g)$ and
  `stagesInd_onto` still compares the two maps from the full smooth function
  space. That ambient function space need not be finite-dimensional.

Both isomorphisms use `ObjectProperty.isoMk` on each component. Faithfulness
of the subcategory inclusion transfers naturality. For genuine decompositions
`I : Iwahori G`, `J : Iwahori I.L`, take `D = I.pair`, `E = J.pair` and
use `I.isProduct`, `J.isProduct` from `Parahoric.Level`. The two Levis are
compact by `I.isClosed_L` and `J.isClosed_L`. Their pro-order conditions are
`hL = hG.subgroup I.L` and `hH = hL.subgroup J.L`. This specialization
requires no choice of a common decomposed normal basis.

The source is T. Crisp, E. Meir and U. Onn, *A variant of Harish-Chandra
functors*, `crisp-meir-onn-1607-04486-v1`, SHA-256
`4de74d03cd00c4820952da07639e97b5d0e21ed7149022e0b69ed482ea7307ac`,
Observation 2.2(2) p. 6 and Theorem 2.15(6)–(7) p. 10 with proof p. 12.
They give finite-dimensional preservation and transitivity of induction for
complex representations and virtual decompositions. The comparisons here
are derived by restriction of the smooth isomorphisms over $k$. For induction,
`ind_finite_of_product` supplies finite-dimensional preservation under the
stated genuine product hypotheses. No nonvanishing result is needed.
