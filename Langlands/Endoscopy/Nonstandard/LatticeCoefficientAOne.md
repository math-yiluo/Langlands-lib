# Testing the coefficient on split type A₁

This is an internal specialization of [the coroot coefficient](LatticeCoefficient.md) from C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*, arXiv:2611.26750v1, §17.1, Definition 17.1 on p. 172 and Notation 17.8 and Theorem 17.9 on pp. 173–174 (`halleck-dube-2611-26750-v1`, SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`). The numerical examples follow from the lattice formula.

`Isogeny.homothety` takes any based datum and any nonzero rational scalar packaged as a unit. Multiplication by that scalar on both rational spaces satisfies the transpose law by bilinearity. The helper `scalar_lines` applies `Submodule.span_singleton_smul_eq` pointwise to show that every line is unchanged.

In `Langlands.Endoscopy.Nonstandard.AOne`, `datum` has $X=Y=\mathbb Z$ with the multiplication pairing. Its perfection follows by evaluation of a linear map at one. The two indices `true` and `false` correspond to $(2,1)$ and $(-2,-1)$ as root-coroot pairs. Each reflection interchanges the indices. The two-element checks verify the embeddings, Cartan value two, reflection laws and reducedness. `based` chooses the positive index. The two singleton families are independent by nonvanishing, and `in_base` verifies generation up to sign by membership of the positive generator.

For any self-isogeny $\psi$ of `based`, `action ψ` uses the trivial group and identity actions. Both scalar extensions act identically. The Levi `torus ψ` takes empty root sets, cut out by the cocharacter one since neither root vanishes on it. The empty sets are stable and their line sets match. `value ψ` applies `CommonAction.coefficient` to these terms.

`AOne.CoefficientStatement` asks for the three values below. The integral coroot span is $\mathbb Z$ and the Levi span is zero, giving denominator one. Identify $1\otimes 1$ with $1$ in the rational cocharacter line.

| Map on each side | Second lattice | Transported first | Intersection | Two finite indices in order | Expected coefficient |
|---|---|---|---|---|---|
| `Isogeny.refl based` | $\mathbb Z$ | $\mathbb Z$ | $\mathbb Z$ | $1,1$ | $1$ |
| Multiply by $2$ | $\mathbb Z$ | $2\mathbb Z$ | $2\mathbb Z$ | $2,1$ | $2$ |
| Multiply by $2/3$ | $\mathbb Z$ | $(2/3)\mathbb Z$ | $2\mathbb Z$ | $2,3$ | $2/3$ |

The last row tests non-nested lattices and distinguishes the formula from its reciprocal. These are Lean statement targets with explicit data. This module proves the input conditions for the constructions and leaves the coefficient equalities as a proposition.
