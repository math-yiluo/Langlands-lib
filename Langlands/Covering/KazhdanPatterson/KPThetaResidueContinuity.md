# Continuity of Eisenstein evaluations and exceptional residues on smooth sections

`Langlands.KazhdanPatterson.kpThetaResidueContinuity` proves `KPThetaResidueContinuityStatement` for the specified number field cover of $\mathrm{GL}_{r+1}$. Given the scalar meromorphic Eisenstein family and exceptional residue limits of the statement, $g\mapsto\theta(f)(g)$ is continuous for every smooth inducing section $f$. Existence of the family and of the limits remains an assumption.

`kpContinuedEisensteinContinuity` proves `KPContinuedEisensteinContinuity` at every regular parameter $ν₀$ under the same general cover conditions used in the fixed-level argument, in positive rank with finite central group. This assertion requires only the character and exponent hypotheses, convergence-chamber agreement for the canonical flat family and scalar meromorphy on the common regular domain. It gives continuity in the group variable for every smooth inducing section.

The proof extends the fixed-level evaluation argument of `KPExceptionalResidueCompactAverage` to translations in a lifted archimedean chart. The private lemma `continuous_scaled_limit` works in arbitrary positive matrix size with the indicated finite central group. Write $p$ for the adelic projection, $F_\nu$ for flat extension at parameter $\nu$, and $b(x)$ for a lift near the identity obtained from `exists_kpArchimedeanUnitLift`.

## A continuous family at fixed level

Form the translated section
$$
v(\nu,x)=F_{-\nu}\big(g\mapsto (F_\nu f)(g b(x))\big).
$$
It belongs to the original inducing space. Take the subgroup of elements with trivial archimedean projection that fix all these sections on the right. `exists_commonFiniteLevel_flatBorelRightTranslate` gives a neighborhood of the identity whose elements with trivial archimedean projection belong to this subgroup. This supplies a common finite level for the general linear group scheme model.

Let $S$ be the closed fixed-level section space at the growth exponent of the inducing character, and $j$ its map to functions on the cover. The section $v(\nu,x)$ defines an element of $S$. Joint smoothness of its compact enveloping derivative coordinates follows from `contDiffOn_kpCompactEnvelopingCoordinate_flatBorelRightTranslate`. Continuity in the compact supremum norms gives the estimates required by `kpFixedLevelSectionSpace.continuous_of_compactEnvelopingDerivatives`. Thus $v$ is continuous into $S$. At fixed $x$, each point evaluation of $jv(\nu,x)$ is entire in $\nu$, since the two flat twists contribute exponentials of linear functions of $\nu$.

## Translation and the residue limit

Use the derivative coordinates and closedness of the fixed-level space to obtain completeness, and complete metrizability to obtain the Baire property. At a regular parameter $\nu\in U$, `kpContinuedEisensteinEvaluation` gives a continuous linear form $T_g(\nu)$ on $S$ with value $\mathrm{Eis}_\nu(ja)(g)$ at $a$. Set this form to zero outside $U$ for convenience. For fixed $x$ the identity
$$
T_g(\nu)(v(\nu,x))=\mathrm{Eis}_\nu(f)(g b(x))
$$
holds in the convergence chamber intersected with $U$ by `flatBorelFamily_flatBorelRightTranslate` and the defining series. Apply `eqOn_of_meromorphic_forms` from [KPResidueContinuation](KPResidueContinuation.md), using point evaluations of $j$ as separating forms, to obtain the identity throughout $U$.

The common argument takes a countably generated nontrivial filter converging to a parameter $ν₀$ and supported on $U$. It assumes pointwise convergence of the evaluations multiplied by a scalar function of the parameter. For ordinary evaluations take the pure filter at $ν₀∈U$ and constant multiplier one. In this case the translated input at the limit is $v(ν₀,x)$. The exceptional residue specializes this argument as follows.

Multiply $T_g(\nu)$ by the reciprocal of the prescribed product of completed factors $\Lambda_{ij}(n(\nu_i-\nu_j))$ over $i<j$. Approach zero in $U$ where all these factors are analytic at their arguments. Meromorphy of the factors and density of $U$ give a nontrivial neighborhood filter on this domain. The residue hypothesis gives pointwise convergence to $a\mapsto\theta(ja)(g)$, which is continuous linear by `continuousLinearMapOfTendsto`. The lemma `tendsto_apply_varying` permits the input $v(\nu,x)$ in this limit. Uniqueness of limits gives
$$
\theta(f)(g b(x))=\theta(jv(0,x))(g).
$$
The right side is continuous in $x$.

## Returning to the adelic group

Small elements with trivial archimedean projection fix $f$ on the right and project into the standard compact subgroup. Hence they also fix every flat twist. The series identity, scalar meromorphic uniqueness and the residue limits give the same right invariance for $\theta(f)$. Near any $g$, `eventually_kpArchimedean_decomposition` expresses a point as $g b(x)$ times such an element, with $x$ its continuous relative archimedean coordinate. The chart continuity therefore gives continuity at $g$.

Finally specialize to the rational lift and central roots of unity of the number field cover. The chamber assumption applies to the canonical flat family, and the completed L-function hypotheses supply meromorphy of the factors. No compact-finiteness assumption enters the argument.
