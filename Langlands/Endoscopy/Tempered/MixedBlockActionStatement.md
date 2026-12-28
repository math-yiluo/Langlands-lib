# Normalization and character products for signed GL blocks

`Langlands.Endoscopy.Tempered.MixedBlockActionStatement` formulates the GL part of the extension comparison for a signed permutation fixing an inducing class. Its origin is the pairing and twisted character conventions in AGIKMS (arXiv:2410.13504v3, §1.7 p. 24 and §1.10 pp. 29–30), the pure tensor argument in Lemma 6.3.1 (pp. 106–107) and the use of that lemma in Appendix D.2 (pp. 181–182). This is a derived finite product statement. It separates the construction from the test function calculation so that the same operator is used in both.

## Coordinates

Take a proper numerical Levi `M` of `X` and a finite family of slots whose widths belong to `M.blocks`. Membership is the only constraint on their multiplicities here. The signed permutation acts by reading slot `p k` at `k`, transporting across the equality of widths, and applying the GL twist for a nonzero sign. Assume the given continuous automorphism `η` has this formula and the twist preserves the specified subgroup and character at each width. The topology and Haar measure hypotheses are those in the Lean signature.

There are cycle coordinates with a constant width on each cycle, strictly below the degree of `X`. The change of sign starts at zero. After the measure-preserving regrouping `β`, the permutation rotates each cycle with the sum of its signs applied at the last position. The width-weighted sum of signs is preserved in `ZMod 2`. The equivalence `b₀` identifies the common group of a cycle with its initial group by transport of width.

## The extension before transfer

Use irreducible admissible representations with one-dimensional spaces of the prescribed equivariant forms and choose a nonzero form on each. Suppose their external tensor `R` admits an extension along `η`. Individual slots may have distinct models, and a single sign change between two slots need not stabilize either class.

The product form `Ω` is nonzero. There is a unique extension `A` fixing it, and `A` fixes every form with the specified equivariance on each axis. It acts on pure tensors by linear equivalences from `p k` to `k` respecting the chosen forms and intertwining with the indicated signed transport. Normalized extensions compose in the order of the automorphisms. In cycle coordinates `R` is equivalent to the product of constant tensors `Y i` built from the initial representations `τ i`. Each `τ i` is admissible, irreducible and admits the extension for the total cycle sign.

## Character criterion

Assume ECR1 for smaller tempered keys. For each cycle suppose a relation `Single i` satisfies `IsBlockCharacterSource` for `τ i`. For zero sign this uses the ordinary character. For nonzero sign it requires the quotient and twist compatibility and either the principal data or the composite data, including `Q.Identity` in the latter case, with matching existence. The resulting `CycleMatch` is total on tests. An extension equals `A` exactly when its twisted distribution on every pullback by `β` of a product of cycle tests gives the product of their matched values, for all choices of those values. There are cycle extensions fixing every cycle form whose tensor acts as `A` through **every** regrouping equivalence.

The criterion concerns the GL factors. It assumes the single-block data and supplies neither a geometric realization of the signed lift nor an identity on the residual classical factor or the induced representation.
