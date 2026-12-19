# The centralizer of a regular toral Lie vector

Halleck-Dubé, §16.1, p. 149 assumes that the residue characteristic is prime to the split Weyl order. The following is an internal centralizer statement for use over the splitting field in that range. It uses the toral coordinate description from `Langlands.Ngo.ToralCentralizer`.

Let $G$ be an affine group scheme over a field $k$ with a split pinning and pinned maximal torus $T$. Suppose $|W|$ is invertible in $k$. Take a Lie vector $\xi$ in $T$ and a point $x$ of the toral algebra evaluating its linear generators by the differentials of characters at $\xi$. Assume the product of the root evaluations is a unit. `WeylUnitCentralizerStatement` asserts that the given inclusion $T\to G$ represents the full stabilizer functor for the image of $\xi$ in the Lie algebra of $G$. In particular the conclusion concerns all test schemes, including nonreduced ones.

## Weyl action

`weyl_eq_one_of_root_values` adapts the orbit argument of `Langlands.Ngo.ToralWeylFreeProof`. For a nonidentity $w$, `exists_root_sum_pow_smul_eq_zero` supplies a root whose sum over the powers from $0$ to $\operatorname{ord}(w)-1$ vanishes. An invariant additive evaluation therefore kills this root after multiplication by $\operatorname{ord}(w)$. This factor divides $|W|$ and is a unit. This contradicts the required nonvanishing.

`weyl_eq_one_of_fixed` applies the argument to the evaluation of linear generators over a nonzero $k$-algebra. Splitting the torus gives a finite free character lattice. `ToralStabilizer.root_unit` gives units for the individual roots.

## Passage to coefficient points

For a Galois pinning after an extension $K/F$, `full_of_pinning` deduces `FullToralCentralizer` from the stated centralizer assertion for the split pinning. Naturality of the Lie kernel base change equivalence for the torus inclusion identifies the two vectors. This step is conditional on the centralizer assertion.
