# Subgroup averages on smooth compact representations

`Langlands.Parahoric.avg N A` averages the distinct vectors in the
`A`-orbit of its argument. Here `N` is a complex `SmoothRep` of a compact
topological group. The subgroup `A` need not be open. Its orbits are
contained in the finite orbits for the whole group. For a closed subgroup
the formula is its normalized Haar projection, since each vector in the
orbit comes from one coset of the same open stabilizer. `avg_finite`
proves the normalized sum over all group elements of `A` by applying
`Compact.finiteMean_comp` to the orbit map. `avg_transport` shows that
passing to a quotient group through which the action factors gives the
same operator, by testing the image average on each translate and using
invariance of the source average.

`avg_range` identifies the range with `fixedVectors`. `avg_normalizer`
uses invariance on both sides to commute the operator with elements
normalizing `A`. For subgroups `A,B,C` with `C ⊆ AB`, `avg_insert`
proves `e_A e_C e_B = e_A e_B`. Each term from `C` factors, and the
outer averages absorb the respective factors. When `AB = C` this
also proves `avg_product`. No commutativity assumption is involved.

For profinite groups `avg_injective_on_product` says that `e_B` is
injective on the image of `e_A e_B` (stated as a zero-kernel test).
Use the invariant positive form supplied by
`Renard.CompactRepresentation.compactGroupSmoothRepresentation`.
If `x = e_A e_B y` and `e_B x = 0`, invariance gives
`⟨x,x⟩ = ⟨x,e_B y⟩ = 0`, hence `x = 0`.

These are elementary operator lemmas for the normalized projections
of Dat, *Finitude pour les représentations lisses de groupes p-adiques*,
arXiv v1, §1.8 and Definition 2.1, p. 4 (`dat-math-0607405-v1`, SHA256
`038dcd95dabd0c83a9e1ccd32e179e1f037a65dddbedf652a36cd5e803b6c49b`),
and Crisp–Meir–Onn, *A variant of Harish-Chandra functors*, arXiv v1,
§2.1 pp. 5–6, Definition 2.7 and its image descriptions p. 8, Proposition
2.13 p. 9 (`crisp-meir-onn-1607-04486-v1`, SHA256
`4de74d03cd00c4820952da07639e97b5d0e21ed7149022e0b69ed482ea7307ac`).
The injectivity lemma gives the needed consequence of positivity directly.
It does not construct the automorphism in Proposition 2.13.
