# Central actions on a component of admissible traces

Arthur, *A stable trace formula III*, §5, pp. 62–65, defines the component test space by spectral support, intersects it with a fixed height class and compares central translates of unipotent forms in Lemma 5.1. `sourceOrbitExpansion_of_traces` supplies the stability and spectral action required for that comparison from conditions on the individual virtual traces and on their dependence on the torus parameter.

## Traces and component support

Work with the ordinary nonarchimedean source and central data of `SourceHeightTrace`. Fix a valuation class $q$ modulo the period group $Z$. For a function $\omega$ on the full centre, `sourceTraceSpan` is the complex span of the slice traces of admissible representations $\pi$ such that

* $Z$ acts by the prescribed character $\zeta$,
* $\pi(k^{-1})$ acts by $\omega(k)$ for central $k$ of valuation zero.

The second requirement is imposed only on the kernel $K$ of `sourceCentralChart`. Each such trace on the slice is independent of the lift by `sourceHeightTrace_lift`. By `sourceHeightTrace_pull` and linearity, every form $U$ in that span satisfies $U(f(k\cdot))=\omega(k)U(f)$ for $k\in K$.

For a specified set of rows outside the component, `sourceTraceComponent` consists of tests supported in class $q$ and killed by every outside row. If each outside row belongs to a `sourceTraceSpan`, allowing its own $\omega$, this subspace is preserved by pullback along $k\in K$. Indeed this pullback preserves the height of each point and multiplies each outside value by a scalar. Identification of the specified rows with the full complement of a spectral component depends on the spectral parametrization.

## A uniform scalar on the component

Let $T$ be a preconnected topological group with a measurable space. Supply forms $\varphi_y$ on the compact source tests and a map $e:T\to Y$. `sourceTraceTransform` restricts the family to the component above. Assume that each $\varphi_{e(t)}$ lies in some `sourceTraceSpan`, once again allowing the function $\omega$ to depend on $t$. For each test $f$ on the component, assume $t\mapsto\varphi_{e(t)}(f)$ is a finite sum of continuous circle characters with complex coefficients.

Fix $k\in K$. For any compact source test $f$, choose a compact open subgroup giving its bi-invariance. Its intersection with $K$ has finite index since $K$ is compact. A positive power of $k$ therefore belongs to the subgroup, so iteration of pullback has a positive period on $f$ (`sourcePull_periodic`). Restricting this action to the component, `Torus.common_scalar_of_periodic` now gives a scalar for $k$ independent of $t$. This argument does not require that the prescribed functions $\omega$ for different forms agree.

Finally supply central translation measures, a basis of `sourceOver X {1}` and the Fourier densities at one representative if the height class meets the centre. The preceding results give `SourceOrbitExpansion` with the valuation chart as the second height and constant twist factor $1$ on the kernel. The affine character and invariant multiplier hypotheses for the subsequent `orbitalSpectrum` theorem are separate inputs. The construction also leaves the actual choice of spectral rows and their regularity and density proofs open.
