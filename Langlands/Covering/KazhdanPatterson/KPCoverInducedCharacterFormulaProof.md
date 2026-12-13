# Induced character formula on a locally split finite central cover of GL

`Langlands.KazhdanPatterson.kpCoverInducedCharacterFormula.{u,v}` proves `KPCoverInducedCharacterFormulaStatement.{u,v}`. Let \(q:\widetilde G\to\mathrm{GL}_r(F)\) be the locally split cocycle cover in the statement, with \(n\ne0\) in \(F\), and let \(\tau\) be the admissible genuine smooth representation of the covered Levi. Suppose \(x\) lies over regular semisimple \(\gamma\), and the class system has representatives \(m_j=g_j^{-1}\gamma g_j\) written in block diagonal form. For \(t_j=\mathrm{sectionMap}(g_j)\), assume the local character value of \(\tau\) at \(d_j=t_j^{-1}xt_j\) is \(a_j\). The normalized induction has local character value
\[
 \sum_j |D_{G/M}(m_j)|_F^{-1/2} a_j
\]
at \(x\), with the weight defined by `BaseChange.relativeDiscriminantWeight`. The empty system gives zero. The two universe parameters for the field and the representation space remain independent.

## Proof

The inverse image of the integral subgroup is compact open by `isProperMap_projection` and continuity. `lift_factorization` lifts the linear Iwasawa decomposition. The finite kernel and local splitting give second countability of the cover. The closed parabolic and Levi inherit local compactness. `isAdmissible_kpInducingRepresentation` and `isAdmissible_kpNormalizedInduction` supply the two admissibility results needed in addition to that of \(\tau\).

The radical character in `kpInducingRepresentation` is trivial. The remaining scalar is the half-modulus of the covered Levi projection. `CoverInduced.half_modulus` identifies it with the linear half-modulus pulled back by \(q\). Its local constancy follows from the open kernel of the covered half-modulus and continuity of the Levi projection.

Apply `CoverInduced.induced_value` with these data and the masses of `CoverInduced.cover_mass`. The supporting modules compute the induced trace at a finite level (`CoverInducedTrace`), evaluate its parabolic terms using the Levi distribution (`CoverInducingTrace`), and normalize the compact factorization (`CoverInducedMeasures`). `CoverLinearMass` uses degree-one twisted local descent on GL. `CoverOrbitalPushforward` transfers the scalar orbital integrals by finite central averaging.

The character values themselves are evaluated on the cover. The linear rigidity argument forces \(q(k)g_j\) into the parabolic for the class detected at \(kxk^{-1}\). Consequently \(kt_j\) lies in the covered parabolic and conjugates the specified \(d_j\) to \(kxk^{-1}\). Projecting this identity to the covered Levi gives the required conjugacy there. `CoverInducedLocalValue` uses compactness to obtain a common open neighborhood for this calculation and combines the local densities with the orbital masses. This requires neither irreducibility of \(\tau\) nor any lifting map beyond the section in the statement.
