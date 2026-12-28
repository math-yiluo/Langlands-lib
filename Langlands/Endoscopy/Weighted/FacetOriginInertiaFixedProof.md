# Reductions of the full fixer are fixed by θ

`originInertiaFixed` proves `OriginInertiaFixedStatement` from `FacetOriginReduction`. Under the stated hypotheses on the rank, residue characteristic, chart, position, geometric grading and integral model, every element of the full fixer reduces, after the prescribed shift, to a point fixed by the grading automorphism $θ$.

## Choosing the inertia action

Write $m$ for the grading period and $ζ$ for its primitive root. For a system $ξ$ of tame roots whose component at $m$ is $(ζ^c)^{-1}$, consider the inertia operator $τ=(1,ξ)$. By `GeometricGrading.autLie_pow_expand`, the differential of $θ^c$ in split coordinates is `t.act v τ`. This uses the tameness of the root depths. Since the Galois part of $τ$ is trivial, this coordinate action is also `TransportGeneration.sAct t v τ`.

The standard torus condition provides some inertia operator for $θ$ without prescribing its component at $m$. In `inertiaTorus_pow` we iterate that condition to obtain an operator $τ'$ describing $θ^c$ on the torus. To check multiplication of the lattice actions, choose a Galois realization and use its powers with `WeightImage.weight_mul`. For the zeroth power use the identity operator.

Now `SplitChart.toral_of_aut` compares the pointwise torus action for $τ'$ with the Lie action for $τ$. For every character $χ$ and every linear form $X$ valued in the algebraic closure of the residue field, it gives

$$X\bigl((t.\mathrm{weight}\;τ)^{-1}(t.\mathrm{weight}\;τ'\;χ)\bigr)=X(χ).$$

`Transport.weight_eq_of_toral` uses the good-prime and rank bounds and the realization of the transport to conclude equality of the two integral lattice maps. This proves `GeometricGrading.inertiaTorus_of_component` with the particular operator selected by the grading.

## Comparing reductions

Let $σ$ realize $τ$. Write $H$ for the geometric point of the shift and $a=Hσ(H)^{-1}$. Suppose integral sections $x,y$ have generic points satisfying $y=aσ(x)a^{-1}$. The theorem `Chart.OriginModel.reduce_of_isGaloisImage_component` proves

$$\operatorname{red}(y)=θ^c(\operatorname{red}(x)).$$

Indeed, use the homomorphism on points induced by $θ^c$. Its differential intertwines adjoint actions by `OriginCoords.autLie_adjoint`. Substituting the formula for this differential proves `OriginCoords.IntertwinesAdjoint`, so `adjoint_reduce_conj_tame` gives equality of the reduced adjoint actions.

To pass from adjoint actions to points, `exists_isGaloisImage` supplies integral corrected images of all sections and `exists_isGaloisImage_torus` supplies compatible lifts of torus points using the character calculation. With these inputs `reduce_of_isGaloisImage` gives the claimed equality. This step accounts for the central ambiguity in the adjoint representation.

As a consequence, `reduce_of_isGaloisImage_inertia` shows that a section with $θ$-fixed reduction retains its reduction under every corrected inertia operator. Indeed the inverse of the component at $m$ is some power of $ζ$, and every iterate of $θ$ fixes that reduction.

## Applying the comparison to the fixer

Choose $ξ$ with component $ζ^{-1}$ by `exists_inertia_root` and realize $(1,ξ)$ by `WeightImage.exists_realizer`. For a rational fixer element the shifted generic point is fixed by corrected Galois transport. The given inclusion in the integral subgroup allows `exists_fixer_section_corrected` to represent it by an integral section $x$ whose reduction is the fixer reduction. Taking $y=x$ and $c=1$ in the comparison proves the assertion. The normalization hypothesis is part of the statement. The argument uses the supplied realization, grading and model directly, without further choices of normalized root vectors.
