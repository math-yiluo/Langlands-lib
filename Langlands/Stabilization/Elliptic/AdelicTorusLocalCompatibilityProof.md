# Local torus duality and the adelic product formula

`adelicTorusLocalCompatibility` proves
`AdelicTorusLocalCompatibilityStatement`, the torus comparison from
Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §2.3,
Lemma 2.4 and Corollary 2.5, pp. 376–377. The proof constructs the
local families independently of the choice of normalized global
isomorphism.

## Choosing the local pairings

For each finite or real place choose the family in `finite_family` or
`real_family` of `LocalTorusComparison`. Each family is natural in the
torus, is bijective for tori, and comes with an equivalence between its
value on a restricted global character and the relation `PairsAt` on
the transported local cohomology class. Choosing the entire family at
each place preserves its naturality.

## Multiplying classes supported at individual places

Fix a torus, a global isomorphism satisfying the `HasAdelicTorusValue`
normalization, an adelic cocycle and a globally fixed character
\(\kappa\). Write \(c_F,c_R\) for the given finite and real families
of local classes and \(z\) for the given cocycle modulo diagonal points.
By `graph_of_projection`, the triple \((c_F,c_R,[z])\) belongs to the
subgroup `TorusTransfer.graph`.

Let \(u_v\) and \(d_w\) be the values of the chosen pairings on these
classes at the components of the restrictions of \(\kappa\).
The equivalences above give `PairsAt` for those very values. Applying
`finite_comparison` at \(v\) gives a triple in the subgroup with
component \(c_F(v)\) at \(v\), all other components trivial, and
reduced class of normalized value \(u_v\). The theorem `real_comparison`
gives the corresponding triple at \(w\) with value \(d_w\).

Now `TorusTransfer.assemble` multiplies these triples over the specified
finite set \(S\) and all real places. The support hypothesis on \(c_F\)
makes the resulting local families exactly \(c_F,c_R\). By
`adelicTorusLocalization`, two triples with the same local families
have the same reduced class, so the product of the reduced classes
is \([z]\). Multiplicativity of the global isomorphism and its
normalization on the individual factors give
\[
 e([z])([\kappa]) =
 \left(\prod_{v\in S} u_v\right)\left(\prod_{w\ \mathrm{real}} d_w\right).
\]
This applies to every global isomorphism with the stated normalization.
