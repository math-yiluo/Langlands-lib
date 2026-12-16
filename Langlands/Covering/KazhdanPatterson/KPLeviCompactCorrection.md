# Compact scalar correction

`IsKPBlockLevelMap d D α` says that a homomorphism from the block determinant-power subgroup to the covered Levi sends each tuple of split integral elements to the ambient split integral level. This is the compatibility needed to lift arbitrary compact tuples to common pairs.

`exists_kpCompactCorrection` uses Mezo's Assumption 1 to split any tuple $x$ at the block levels as $hs$. Here $h$ is a tuple at those levels with all determinants $n$th powers and $s$ is at the levels with scalar projections. There is also an element $u$ at the ambient Levi level with the same scalar projections as $s$.

Indeed, the determinant $b$ in a block of rank $m$ is an integral unit by `determinant_mem_unitSubgroup`. Choose Bézout coefficients $A,B$ for $An+Bm=1$ as in `IsKPLeviPowerMap.correction`. Lift the scalars $b^B$ in the block levels and in the ambient level using the integral diagonal criterion. The corrected tuple $xs^{-1}$ stays in the compact levels and has determinant $(b^A)^n$ in each block.

`IsKPBlockLevelMap.lift_compact_tuple` applies the result to `kpInducingDiagram`, assuming level preservation by `ProductDetection.powerBlockHom`. The common pair uses the power component $h$ and corrections $u,s$. Its ambient component belongs to the split integral level, projects to the embedded linear block tuple by `powerBlockHom_projection`, and has weight one by triviality of the half modulus on compact elements. The second component is exactly $x$.
