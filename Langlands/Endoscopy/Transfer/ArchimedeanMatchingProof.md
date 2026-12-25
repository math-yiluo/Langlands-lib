# Finiteness and normalization of archimedean matching

`Langlands.Endoscopy.Transfer.Archimedean.matching` proves [MatchingStatement](ArchimedeanMatching.md). The absolute value, source and target discriminants, auxiliary character and measures are those of the statement. The proof uses the full stabilizers throughout.

In the convention of Shelstad, *On geometric transfer in real twisted endoscopy*, §§2 and 5, the raw coefficient is
$$
b(\delta,p)\frac{\sqrt{|D_\alpha(p)|_F/|N.\mathrm{det}|_F}}{\sqrt{|D_\varphi(\delta)|_F}}
$$
on the matching locus, with zero extension elsewhere. The measure compatibility of §11 is carried as a hypothesis.

## Rational orbits

For $F$ with `RCLike F`, the algebraic closure $K$ is algebraic over $\mathbb R$. An embedding in $\mathbb C$ over $\mathbb R$ proves that $K/F$ has finite degree. Write $\Gamma=\operatorname{Gal}(K/F)$ and $d=|\Gamma|$.

For a torus, use split coordinates over $K$. Each coordinate admits a $d$th root and there are only finitely many choices of roots (`TorusH1.finite_roots`). Apply `TorusH1.finite_representatives` with the single power coset represented by $1$. Every representative satisfies the finite-level condition by taking the whole field $K$. For a smooth affine commutative centralizer with toric identity component, there are only finitely many functions from $\Gamma$ into the finite component group. Choose one cocycle per occurring component function. The quotient of any other cocycle by the corresponding chosen one lifts to the neutral torus. Multiply each chosen cocycle by the finite list of neutral representatives. This is the component argument of [LocalToricComponentH1](../../GroupScheme/Rational/LocalToricComponentH1.md) (`ToricComponentH1.component_cocycle_difference` and `ToricComponentH1.component_cocycle_product`), with finiteness of $\Gamma$ supplying the projection bound.

`StableRepresentatives.exists_finite_family` then covers the rational classes of each geometric class by finitely many rational orbits. For the source, `normClass` puts all points in a nonempty matching fibre in one such class. The empty fibre has the empty cover. Upstairs, the full centralizer is a torus by geometric innerness (`StableRepresentatives.full_torus`), and regularity is preserved on the geometric class (`StableRepresentatives.regular_of_geometric`). In both cases the finite cover yields a transversal, by `NormData.representatives_of_cover` and `StableRepresentatives.stableRepresentatives_of_family`.

## Comparison

`TwistedSemisimple.movingDet_ne_zero` and `NormData.nonzero` give positivity after taking absolute values and square roots. Conjugation intertwines the two adjoint differentials and preserves the moving determinant. `orbitalCharacter` on the full stabilizers with transported measures gives the inverse source character on changing representatives. This cancels the factor law at central element $1$. Upstairs the character of the conjugating group is trivial. Sum over the two sets of representatives using `Weighted.MatchingRepresentatives.sum_congr` and `StableRepresentatives.sum_translate` at central element $1$.

For a fixed row, multiply by the positive target root and distribute it over the source sum to cancel its occurrence in the denominator. This yields the normalized equation, including for the empty sum. Conversely cancel the target root and use independence to recover the equation for all representatives. These identities use the integral as defined in Lean. Absolute convergence is the separate assertion of [Archimedean.OrbitalStatement](Archimedean.md).
