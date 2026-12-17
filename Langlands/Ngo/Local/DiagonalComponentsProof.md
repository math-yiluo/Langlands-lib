# Proof of the geometric component description

`diagonalComponents` proves `DiagonalComponentsStatement`, the
functorial identification used for the map on components in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 3.9.7,
p. 53.

Translation by a character $\psi$ acts on the group algebra by sending
the monomial of $m$ to $\psi(m)$ times that monomial. Its continuous
map on spectra takes the evaluation ideal of $\chi$ to that of
$\psi\chi$. Translating by $\psi^{-1}$ and back reduces membership in
the same component to `diagonalPoint_neutral_iff` for $\psi^{-1}\chi$.
Thus two evaluation ideals lie in the same component exactly when the
characters have the same restriction to torsion.

Every component has such a representative. Choose a prime in it, then
a maximal ideal containing the prime. The group algebra is of finite
type because $M$ is finitely generated. By Zariski's lemma the residue
field at the maximal ideal is finite over $K$, so it embeds in $K$ as
a $K$-algebra. The resulting evaluation defines a character by the
universal property of the group algebra. The corresponding point is a
specialization of the chosen prime and belongs to its closed component.

On the other side, `imageDual` extends each character of the torsion
subgroup to the whole group over $K$. We thus have two surjections
with identical fibres. Choosing representatives gives a bijection, and
the formula on points makes it unique. For naturality, take an evaluation
ideal in the component of a given prime and apply continuity of the
map on spectra. `diagonalPoint_comap` identifies the resulting
evaluation with pullback of the original character, whose restriction
to torsion gives the required formula.
