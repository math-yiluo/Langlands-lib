# Weak chambers and convergence in matrix coordinates

This module derives sign tests for the root data in `SimilitudePrincipalSeries`
from the pairing formula of `SimilitudeRootSigns`.
The reciprocal character is trivial on the same compact level and its
parameter $\mu$ is the negative of the original parameter. Applying the
antidominant inequality to the reciprocal shows that the coordinates
$\lambda$ of a dominant character increase weakly along each block.
For a Weyl translate the new coordinates are read at the inverse permutation,
by valuation equivariance and the action on the basis cocharacters.

For a positive root $\alpha$ represented by an entry $(w,i,j)$, the pairing
identity gives

$$
4(\lambda_{w,i}-\lambda_{w,j}) =
\mu(\alpha^\vee) \sum_z \alpha(b_z)^2,
$$

where $b_z$ is the basis cocharacter of position $z$. The left endpoint of
a root entry is active, so its multiplicity in `entryPositivePart` is positive.
By `toNat_entryWeightHom_basisVector` this gives a strictly positive term in
the sum. Consequently a level parameter decreasing weakly on each block
gives an antidominant character. If the parameters increase strictly along
every inverted positive entry, the coroot parameters of the inversions are
negative. Since $q>1$, this gives the strict inequalities on $|z|$ required
for `InConvergenceCone`.
