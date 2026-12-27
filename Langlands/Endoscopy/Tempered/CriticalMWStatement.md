# The twisted comparison on a critical seed from spectral stabilization

`CriticalMWStatement` applies the parameter expansion of `HeckeFromMWParameters` to a critical row. Its purpose is to use the same comparison for a global test, its restriction to a finite level, and the terms that survive at the linear parameter of the row.

## Inputs and scope

The spectral stabilization and triplet descent theorems are hypotheses, as are the Hecke constituent and realization theorems and realization laws. The formula, its induction and separation, `ComparisonData` and `ParameterData` specify the adelic and general linear inputs. These include the ordinary spectral inputs and the description of constituents at nonzero coefficients. The result derives the spectral identity at pairs inside `U.Conclusion`.

The independent standard-model input `h : SigmaStatement` supplies the enumerations, central quotient realizations and unique constants satisfying the sigma laws. The barred realization uses these quotient realizations. The elliptic regrouping uses `h.constants`, and the twisted sigma comparison identifies the Weyl and elliptic weights.

The assembled seed has cardinality greater than one, counting repetitions. The comparison `A₀` and its expansion `Y₀` are chosen before the simple sites. `U.AtParameters` relates the tests, radii and levels of the two choices. For any simple sites, the conclusion supplies coefficient data for their common cocycle with the original projection and centre models. The weights agree with Arthur's coefficients.

For an ambient lift with trivial cocycle on the lift, square of the twist in the dual group and connected reductive centralizer, one obtains a barred group. Fix such a realization `T`, predictions `M₀` at the simple sites and `Y : TwistedValues Z T`. For every test $f$, `Y.regular_value` requires $Y.\mathrm{op}(f,j)=Y.\mathrm{value}(f)$ whenever $\det(Y.\mathrm{weyl}.\mathrm{action}(j)-1)\ne 0$. The condition `Y.elliptic_value` requires $Y.\mathrm{endo}(f,s)=Y.\mathrm{value}(f)$ for every chosen elliptic representative $s$. This agreement is an input before either regrouping. It expresses the prior twisted general linear intertwining input used in Arthur, p. 264 before (5.2.5). For the unitary comparison see Mok, pp. 160–161, where the deduction of (6.2.3) uses Corollary 5.7.3.

Both regroupings use the functions and the same sign of `Y`.

* For each test, cofinally many levels must have the discrete block description and regular regrouping for every restriction and display with nonzero pairs whenever the test is a unit outside the level.
* The elliptic regrouping uses each matching family's actual support, the same predicted terms and the prescribed representatives.

The conclusion gives an expansion with the specified value and signed factor of one half, and `TwistedBalance.Balanced` on that simple family. Existence of the indicated adelic models, lift, common twisted values and regroupings remains conditional.

## Mathematical origin

The implication specializes the adelic formula through `HeckeDiagram.Twisted.ComparisonData.from_formula` and `at_parameters`, then applies the twisted part of `LevelComparisonStatement` to the critical parameter. The requirement on cofinally many levels is an internal way to choose a single display for these applications.

* J. Arthur, *The Endoscopic Classification of Representations*, Hypothesis 3.2.1, pp. 134–137, Corollary 3.3.2 and its specialization, pp. 144–145, and §5.2, pp. 263–265, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, Hypothesis 4.2.1, pp. 88–90, §4.3, pp. 92–94, and §6.2, pp. 160–162, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.9–X.5.11, pp. 1218–1219, and X.8.1 (2), p. 1241, `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
