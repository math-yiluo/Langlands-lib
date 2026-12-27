# The ordinary comparison from the proper terms at a parameter

`CriticalProperStatement` uses one `SpectralExpansion` and the ordinary spectral models and product data of `SimpleSites.Spectra`. Fix the Hecke realization theorem and its laws. Let $J$ be the family obtained from these sites with the stable class expansions of that spectral expansion, and $M$ the predictions at the simple data. The statement applies at any simple site $j$, including a second site used alongside the first for a singleton parameter.

## Residual equality

For a symmetric test $f$, denote by $L$ the ordinary proper Levi remainder at a level representing $f$. Let $E$ denote the sum over active proper endoscopic data at that level on matching tests. Its summands use the compositions of the two class transfers to the ambient parameter, with the weights of the proper system. The first conclusion is the equivalence

$$
  \mathrm{zeroR}_j = \mathrm{zeroS}_j
  \quad\Longleftrightarrow\quad
  \text{for each } f \text{ there is such a level and match with } L=E+M_j(f).
$$

Thus the right side at all simple sites outside a given set suffices for `CriticalBalance.Away`. It is a criterion. The assertion that the predictions satisfy it at those sites remains to be proved in an application.

## Grouping at a selected site

For a parameter image in the datum of $j$, assume the component form identities and the equality of the weight with the Arthur coefficient. Require regular and elliptic regroupings cofinally for each symmetric test at all its restrictions to the indicated levels. The elliptic regrouping uses simultaneous level matches for the proper system. The index `none` adjoins the principal datum with weight one and value $M_j(f)$ to the indices `some e` of the proper data. No identity between the principal prediction and the stable trace is imposed.

The result gives both grouped formulas for the same component forms. Constancy on the Weyl and elliptic fibres (`Descends`) then gives `EllipticFamilies.ClassicalComparison`. The individual regroupings, descent and coefficient hypotheses are separate inputs. The invariant class expansion, the radius comparison and the discrete trace all come from the simple sites of the given expansion.

## Mathematical origin

The ordinary trace comparison is `HeckeDiagram.Twisted.SpectralExpansion.at_parameter`. The adjoining of one index restores the prediction in the ordinary part of `LevelComparisonStatement`. `FibreComparisonStatement` then converts the grouped expansions to the component comparison.

* J. Arthur, *The Endoscopic Classification of Representations*, (3.2.3), pp. 134–135, §3.3 pp. 141–145, §§4.3–4.5 pp. 185–209 and §5.2 pp. 263–265 (`arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`).
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, §4.3 pp. 92–94, §§5.5–5.7 pp. 117–135 and §6.2 pp. 160–162 (`mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`).
