# Specialization of affine dimension from local pairings

Let $P$ be a smooth commutative group of relative dimension $d$ over a
scheme $S$. Write $\delta_s$ for the dimension of the affine kernel in the
Chevalley decomposition of the neutral geometric fibre over $s$.

## Local hypothesis

Fix a prime $\ell$. At each $s$ choose an étale neighbourhood $T$ with
Noetherian underlying space and a relative identity component $H$ of
$P_T$. On that neighbourhood, `HasPolarizedTateFibers` asks for one
pro-étale coefficient module with an alternating pairing. For every
$x\in T$ take the geometric point given by an algebraic closure of its
residue field, in which $\ell$ must be nonzero. The pairing on this fibre
is specified by its values on germs. `RealizesTatePolarization` requires
a linear identification of the fibre with the rational Tate space of
$H_{\bar x}$ over $\overline{\mathbf Q}_\ell$ such that the radical
corresponds to the image of the Tate space of the affine kernel.

This sufficient condition extracts the fibre data needed from Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §7.1.4, printed pp. 111–112.
The coefficient module is existentially quantified. Identifying a
particular relative Tate sheaf with these geometric Tate spaces is a
separate geometric assertion.

## Consequences

`AffineDimensionSpecializationStatement` asserts that under this hypothesis
$\delta_s\leq\delta_t$ when $s$ specializes to $t$. If $s$ is a generic
point of $Z$, the minimum on $Z$ is therefore $\delta_s$. Moreover,
δ-regularity in terms of the affine dimension strata is equivalent to
$\min_{s\in Z}\delta_s\leq\operatorname{codim}_S Z$ for every irreducible
closed subset $Z$.

The dimension comparison uses the preservation of the pairing underlying
Ngô's Lemma 7.7.5, printed p. 130. It compares the dimensions of the
abelian quotients in the direction from the special fibre to the general
fibre. The conclusions concern specialization and the codimension condition
in §7.1.5, printed p. 112. They do not assert constructibility of the strata.
