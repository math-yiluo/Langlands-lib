# Measured walls from two reflected rays

`RayWall` gives a way to supply a wall in `CellGallery` using rank-one geometry. It uses a forward word and a dual word at zero with nonzero real slope $c$. The input on each side consists of a reduction by measured cells on an accumulating subset of the corresponding ray, subject to the grade strip bounds. `RayPair` fixes the measure decomposition and assumes the common-Levi integral formula at the identity for all sections eventually on each ray.

## Proof

For $z=t/c$ with $t$ positive real, $-\bar z=t/(-c)$. Thus `ray_reflection` carries the first filter to the second. Right translation promotes the two integral formulas at the identity to formulas at every group element. Pulling back the eventual return formula to the forward ray gives simultaneous realization. This proves the reflected input of `CellCalculations` with the same two quotient measures.

`RayWall.calculations` imposes the grade inequalities simultaneously for the finite word by `ShahidiStep.strips`. `CellReduction.reduces` uses the split or unitary rank-one models, induction in stages and the ordered product of the measured steps. Testing the forward equation on the translated source window gives the central pinning unit. Testing the return equation on the translated target window gives one. In `calculates_on_ray`, the analytic continuation of the outer integral supplied by `iterated_spec` serves as numerator with denominator one. Its diagonal value is supplied by the calculation just proved.

`toCellWall` takes a ball about zero in the intersection of the two continuation domains. `CellGallery.ofRays` constructs all the walls at the base conductor. One open subgroup on which the source height vanishes suffices for smoothness of every twist. This construction supplies the gallery used in the normalized value and endpoint comparisons.

## Scope and provenance

The reduction concerns AGIKMS v3 (arXiv:2410.13504), §§1.7–1.8, §§2.1–2.3, revised §2.6 and §2.7. The (S1′) choice enters when computing the reduction on each ray, through `IsSystem` and the opposite character for both the inverse Weyl constant and the gamma factors. The (S2′) inverse constant uses the original character. Reflected realization is used in the normalization of Appendix A.6 and the framework of Arthur (2013), §2.3, (2.3.8)–(2.3.10) and Proposition 2.3.1 under its induction hypotheses.

The result applies when the required inner chart reductions and their graded comparisons exist. It retains meromorphic continuation, the accumulating product hypotheses, signed chambers, centered decompositions, height and chamber cell data, generic representation conditions and measured convergence on the rays. It makes no claim of such rank-one reductions for arbitrary inducing representations.
