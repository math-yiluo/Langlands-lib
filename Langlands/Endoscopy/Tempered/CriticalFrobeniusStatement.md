# A global Frobenius test for the ordinary constituents of a critical row

Fix a critical row, its assembled seed $\phi$, a simple datum and a homomorphism $\xi$ from a group into that datum's global endoscopic subgroup. Let $a$ be a joint spectral label at an admissible level. Use the two summands $s,r$ of the inducing data as in `CriticalTransferStatement`.

`CriticalRow.FrobeniusChart` records the following data at a good finite place $v$.

* A Weil map and reindexing of the global matrix coordinates take the pullback of the global subgroup into the subgroup of the unramified embedding.
* A single element $u$ maps under $\xi$ above the image of Frobenius. Its transported matrix is semisimple. The auxiliary image has the given Frobenius lift as its matrix coordinate. Its spherical character agrees with the one-place restriction of the joint label.
* For every $w$ above $v$, take the standard submatrix of the inertia-degree power of the global matrix of $\xi(u)$ in the corresponding coordinates. `TriangularBlocks` asks that after a change of basis and reindexing it is upper block triangular with block sizes $\deg s,\deg s,\deg r$ and individual polynomials those of $s,s^\vee,r$ at $w$. The last block may have size zero.

`CriticalFrobeniusStatement` assumes the transfer criterion, ambient separation, the common projected radius for $a$, and these charts almost everywhere outside the level and transfer exceptions. It identifies the transferred class with the class of $\phi$, places $a$ in the transferred joint fibre, and puts all of its ordinary isotypic parts in the corresponding simple fibre. The charts, radius and occurrence of ordinary constituents are separate inputs in applications. The homomorphism can be the one used in `CriticalRow.Realization`.

## Mathematical origin

The result derives the `CriticalTransferStatement` test from explicit standard matrices. It uses the one-place characters of `HeckeJoint` and the definition of the simple fibre by `HeckeDiscrete.parts`. The motivation for applying this calculation at the inducing parameter in the two series comes from the following passages.

* J. Arthur, *The Endoscopic Classification of Representations*, §6.4 pp. 330–332, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, §7.4 pp. 201–204, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
