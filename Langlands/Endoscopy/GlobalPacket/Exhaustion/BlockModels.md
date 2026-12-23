# Localized block models and multiplicity of a label

`BlockPacket` takes a block sum, localizations, paired packets, unramified
sets, signed pair factors and integrated actions. Its `model` constructs an
`OccurrenceModel` by pulling back the local component maps along a global
homomorphism and taking a finite set of copies. The three specializations
use the full component group, the symplectic presentation and the connected
even orthogonal presentation respectively. In the last case the number of
copies is the index of the image of the determinant in $\mathbf Z/2$.

`OccurrenceModel.Counts` specifies the character criterion and copy count.
For **any** map assigning labels to restricted occurrences, the indices above
a fixed label are in bijection with a copy index and a restricted occurrence
of that label passing the criterion. The label may group equivalent
representations or outer orbits. Repetitions remain separate even then.

`BlockModelsStatement` assumes the row selection and determinant index
statements. In the full model and in the symplectic model with nonzero
central determinant the criterion is the unmodified row test, with one copy.
For a connected even orthogonal model in even degree it permits one common
determinant correction to all rows. There are two copies if every block has
even degree and one otherwise. The statement also gives the localized
products in the last two presentations under the paired remainder condition.
For a unitary embedding datum it uses the full criterion with one copy.
For split finite places with empty local index family it gives the inversion
of the two untwisting factors under exchange of primes and shows that those
places contribute no nontrivial local pairing.

This specializes the global indices motivated by Arthur, *The Endoscopic
Classification of Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and
(1.5.3)–(1.5.5), and Mok, arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2 and
(2.5.1)–(2.5.8). It counts packet indices. Identifying the actions with the
local representations, constructing the pair factors and checking the
endoscopic and spectral inputs to `GlobalAssemblyStatement` require further
arguments. The split computation concerns the character factors in the seed
and imposes no principal-character restriction.
