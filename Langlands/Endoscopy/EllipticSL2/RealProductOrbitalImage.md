# The image of real product orbital sums on lifts

`OrbitalAgreement R l q` compares the rows of two finite complex combinations with independent supports. Each pure test couples a real product with a Schwartz–Bruhat test in the finite coordinates. The two injections into the domain of `R` distinguish a group product from a lifted product. `mapDomain` adds coefficients of coincident images. Equality is required at every rational norm-one point with nonzero imaginary coordinate and finite coordinates in $W$.

## From orbital measures to lifted values

Let $K$ be a number field, $S$ a finite set of finite places and $r$ an embedding of a finite index type into the real places. The radicand $d$ is nonsquare at each selected real place. Use the Borel structure and Haar measures $\mu_i$ on $\mathrm{SL}_2(\mathbb R)$ and measurable real tori with measures $dt_i$. The parameters $a_i,t_i$ are real units, with real normalization `realLambda` applied to $a_i$. For `genuineRows` and `auxiliaryRows`, each $u_i$ lies outside the norm subgroup, and the orbital measures for every regular torus point satisfy `CompatibleOrbits` with $\mu_i,dt_i$. Each choice of pairs above the regular real samples must have root projections equal to those samples. The auxiliary projections agree by the fibre product condition.

In the auxiliary formula, $\rho_i$ is a multiplicative character with smooth complex-valued function. The character $\chi_i$ restricts to the norm sign on scalar units (`IsChi`), and the torus character $\theta_i$ satisfies
\[
  \operatorname{rootParameter}(\chi_i)(x)\,\theta_i(\operatorname{hilbertMap}(x))=1
\]
for every extension unit. The auxiliary scales $s_i$ are real units.

`orbitalAgreement_iff` is a consequence of `groupRows_eq` and `read_transport`. It applies to a row family agreeing on each group test and its transported transfer, and reading each lifted test with finite multiplier `scaledSample Q`. At a row $v$ the group sum is the ordinary regular sum times the lift weight and $Q(v)$. The other sum is `liftedValue` times $Q(v)$. Distribute both products through the finite sums and cancel the unit $Q(v)$. This gives `LiftedAgreement`. `genuineOrbitalAgreement_iff` and `auxiliaryOrbitalAgreement_iff` apply the calculation using `genuineTransfer_rows`, `classicalTransfer_rows` and `realTestComparison_genuine`.

`orbitalAgreement_compare` applies `liftedAgreement_compare` to the same source and a genuine sum pushed forward by `comparePair`. The two lift choices and the two nonzero row factors may be independent. Within each presentation the source and target use the same factor.

## Exact image

Assume also that the real index type is nonempty, $d$ is nonsquare in $K$, $W$ is open and each $dt_i$ is Haar. Apply `exists_liftedAgreement_iff` using surjectivity of the projections. For each finite tuple of local torus points with coordinates in $W$, all tuples of real lifts $y$, and every subset $E$ of the real indices, write $y^E$ for inversion in those coordinates. The resulting conditions on the summed lifted values $V$ are

* `exists_genuineOrbitalAgreement_iff` requires $V(y^E)=V(y)$.
* `exists_auxiliaryOrbitalAgreement_iff` requires $V(y^E)\prod_{i\in E}\rho_i(y_i)^2=V(y)$.

Each condition is necessary and sufficient, by the respective inversion lemma of `RealProductComparisonImage`. This includes lifts above singular torus points. `exists_commonOrbitalAgreement_iff` gives the genuine criterion for a single source matching both a genuine sum and its comparison. `exists_uniformOrbitalSource` uses `exists_uniformLiftedSource` to choose a map on pure genuine tests before specifying $W$, either system of lifts, either row factor or the combination. Pushing the combination forward along that map works in both presentations exactly under `LiftedInvariance`. These are statements about regular orbital matching. They impose no singular orbital decomposition or identity of orbital measures at singular points.
