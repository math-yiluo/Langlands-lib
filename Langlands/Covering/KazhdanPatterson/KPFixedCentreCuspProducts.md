# A weighted trace identity on tuples with supercusp factors

`KPTraceCoverData.HasCuspProducts` fixes a finite set $Y$, splitting data, a target family $\rho$, a family $\pi_i$ indexed by $I$, a selection predicate $A$ on $I$, and covered Haar measures. Write $T_v(\pi,f)$ for the character distribution applied to $f$. There must be coefficients $d_i$ independent of the test tuple such that

$$
\prod_{v\in Y} T_v(\rho_v,f_v)
  = \sum_{i\in I} \mathbf{1}_{A(i)}\,d_i \prod_{v\in Y} T_v(\pi_{i,v},f_v)
$$

for every `IsCuspPowerTuple`. The sum is a `HasSum` over the full index type with zero summands at unselected indices.

`exists_cuspProducts` derives this identity for a sector expansion, selecting the summands lifting the given source outside $Y$. It assumes fixed-centre local targets and sector models, the spherical orbital transfer statement, tame targets and unit conditions outside $Y$, and compatible measure and central character data. The infinite tests satisfy orbital matching after averaging, ordinary smoothness, covered convolution and a source detection condition with the given tail. The ordinary and covered supercusp conditions are imposed on the finite tuples as in `IsCuspPowerTuple`. No existence of a nonzero tuple is asserted.

## Proof

Use `HasOutsideUnits.exists_cuspPowerTensor` to fix the ordinary group measures and the nonzero local trace multipliers $a_v,b_v$. Use `HasKPSourceDetection.exists_factor` to obtain a nonzero source factor $z$. With the infinite and tail factors fixed, `exists_powerCompressionOfKind` supplies weights for the spectral expansion of the ordinary compressed operator trace divided by $\prod_{v\in Y}b_v$.

For each tuple, form the matching tensor. The infinite factors have the prescribed values, so smoothness and convolution carry over. The finite factors are locally constant and each side has a supercusp factor. Thus `RealizesRestrictedTensor.exists_productCuts` constructs the central tests and operators required by the compression identity. The source factor and `RealizesPowerTraces` express the compressed trace as the target product times $z\prod_{v\in Y}a_v$. Divide the weights by the nonzero scalar

$$
\frac{(\prod_{v\in Y}a_v)\,z}{\prod_{v\in Y}b_v}
$$

using `HasKPWeightedTraceProduct.of_scaled`. All choices entering this scalar and the original weights precede the choice of the tuple.
