# Restriction to the kernel of a sign character

`Langlands.Archimedean.IndexTwoSignRestrictionStatement` is a Hilbert space criterion for irreducibility on an index-two subgroup.

Let $D$ be a group, $\chi:D\to\mathbb C^\times$ a character whose kernel $H$ has index two, and $R$ an irreducible unitary representation of $D$ on a complex Hilbert space $V$. Irreducibility means that $V$ is nonzero and admits no nonzero proper closed invariant subspace. The statement is

$$R|_H\text{ is irreducible}\quad\Longleftrightarrow\quad R\not\simeq\chi\otimes R.$$

Equivalence here uses bounded complex-linear maps with bounded inverse. The operators of $R$ preserve the inner product. No topology on $D$ is required.

## Mathematical origin

This is a derived criterion from the scalar commutant and the orthogonal splitting of index-two restrictions. On the kernel, an equivalence with the twist would commute with the action. If the restriction is irreducible, `exists_eq_scalar_of_unitary_commute` forces that equivalence to be scalar, contradicting the action outside the kernel. Conversely, `map_eq_orthogonal_of_index_two` in `Langlands.Representation.Archimedean.UnitaryIndexTwoSplitting` says that a nonzero proper closed invariant subspace for the restriction is carried to its orthogonal complement by every element outside the kernel. Reflection in that subspace then implements the twist. Indeed $\chi(g)^2=1$ for all $g$, so its value outside $H$ is $-1$.

## Application

The criterion addresses containment in Kaletha and Mezo, arXiv:2605.06922v1, §5.2, pp. 32–36, especially (5.2.5), source `kaletha-mezo-2605-06922-v1-pdf`, SHA-256 `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`. In the order-two setting of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Appendix E.1, pp. 196–197, source `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, the label changes under a sign twist. If distinct labels give inequivalent representations and the correspondence respects twists, this criterion gives irreducibility of the restriction. An isometric embedding of a nonzero constituent then exhausts the restriction. These hypotheses about the correspondence are separate from the criterion.
