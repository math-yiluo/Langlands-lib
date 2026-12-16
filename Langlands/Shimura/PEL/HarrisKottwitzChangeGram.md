# Gram relations for changes of virtual polarization

`GramRelated τ g x y` means that for an invertible scalar $c$ and a unit $z$
commuting with the underlying unit of the similitude $g$,
$$ y = c x (z\tau(z)). $$
The ambient algebra may be noncommutative. Common left multiplication
preserves and reflects this relation because the scalar is central.

The adjoint of any such $z$ also commutes with $g$. Indeed it commutes
with $\tau(g)$, and the similitude identity writes $g$ as its multiplier
times $\tau(g)^{-1}$. Thus when the unit centralizer is commutative,
$z\mapsto z\tau(z)$ preserves products and inverses on it. Taking
products and inverses of witnesses proves transitivity and symmetry.
The identity witness supplies reflexivity without a commutativity hypothesis.

`VirtualChange.unit` embeds a change in the ambient units. For regular
rational $\gamma$ in the division case `VirtualChange.ofUnit` goes back
from a fixed unit commuting with $\gamma$. The centralizer calculation
of `HarrisKottwitzVirtualChangeCommutantProof` puts both the unit and
its inverse in the generated field.

The formula for the relation comes from
`AlgebraInvolution.isConj_conjugateByWithGram_iff_mul_norm` in
`SimilitudeGramConjugacy`. The lemma `VirtualChange.equivalent_iff_gramRelated`
identifies `VirtualChange.Equivalent` of `HarrisKottwitzVirtualCorrection`
with this relation on the extended units over any field over the rationals.
Replacing $z$ by its adjoint switches the order of the norm factors.
`VirtualChange.equivalent_rat_iff_gramRelated` uses the left tensor unit
isomorphism to remove scalar extension at the rational field itself.
