# Open subgroups of powers

The module `Langlands.Covering.BrylinskiDeligne.ArchimedeanCoverPowers`
proves two openness results for subgroups of \(n\)-th powers. All
declarations are in the namespace
`Langlands.Covering.BrylinskiDeligne.ArchimedeanCoverPowers`.

## Powers in a complete normed field

`isOpen_range_powMonoidHom`: let \(K\) be a complete nontrivially normed
field and \(n\) a natural number with \(n\neq0\) in \(K\). Then the subgroup
\(\{x^n : x\in K^\times\}\) is open in \(K^\times\). This covers \(K=\mathbb R\)
and \(K=\mathbb C\) for every \(n\geq1\).

Proof. The map \(f(x)=x^n\) has strict derivative \(n\cdot1^{n-1}=n\neq0\) at
\(x=1\) (`hasStrictDerivAt_pow`). By the inverse function theorem in the form
`HasStrictDerivAt.map_nhds_eq`, \(f\) maps the neighbourhood filter of \(1\)
onto the neighbourhood filter of \(f(1)=1\). So the image under \(f\) of the
open set \(K\setminus\{0\}\) is a neighbourhood of \(1\) in \(K\). Its preimage
in \(K^\times\) is a neighbourhood of \(1\) (the inclusion
\(K^\times\to K\) is continuous), and it consists of \(n\)-th powers of units.
A subgroup of a topological group that is a neighbourhood of \(1\) is open
(`Subgroup.isOpen_of_mem_nhds`).

## Powers in a split torus

`isOpen_powerSubgroup`: let \(F\) be a field with a topology making it a
topological ring, \(T\) a split torus over \(F\) whose underlying scheme is
affine, and \(e\) a natural number such that the \(e\)-th powers form an open
subset of \(F^\times\). Then the subgroup `TorusSymbol.powerSubgroup T e` of
\(e\)-th powers of \(T(F)\) is open for the topology `rationalPointTopology`
of \(T(F)\).

Proof. Choose a basis \(b\) of the cocharacter lattice of \(T\) and rational
characters \(\chi_i\) with
\(\chi_i(y(a))=a^{\langle b_i^*,y\rangle}\) for every cocharacter \(y\) and
\(a\in F^\times\) (`exists_dualCoordinates`, from the perfect pairing between
characters and cocharacters of a split torus). Every point is recovered from
its coordinates: \(t=\prod_ib_i(\chi_i(t))\) (`prod_cocharacterPoint_eval`;
both sides are homomorphisms in \(t\) that agree on the points of
cocharacters, and these points generate \(T(F)\),
`closure_cocharacterPoint_eq_top`). Let \(W\) be the set of points \(t\) with
every \(\chi_i(t)\) an \(e\)-th power. It is open, because the evaluations
\(\chi_i\) are continuous (`continuous_rationalCharacterEval`) and the
\(e\)-th powers of \(F^\times\) are open, and it contains \(1\). If
\(\chi_i(t)=c_i^e\) for all \(i\), then
\(t=\prod_ib_i(c_i^e)=\bigl(\prod_ib_i(c_i)\bigr)^e\). So \(W\) lies in the
subgroup of \(e\)-th powers, which is therefore a neighbourhood of \(1\) and
hence open.

## Origin

`isOpen_powerSubgroup` is the Library's `TorusSymbol.isOpen_powerSubgroup`
(module `Langlands.Covering.BrylinskiDeligne.LocalTorusCoverTopology`), which
assumes that \(F\) is a nonarchimedean local field and \(e\neq0\) in \(F\).
Here the openness of the \(e\)-th powers in \(F^\times\) is the hypothesis
instead, so that the result applies to \(\mathbb R\) and \(\mathbb C\) with
`isOpen_range_powMonoidHom`. The private lemmas `exists_dualCoordinates` and
`prod_cocharacterPoint_eval` are copies of the private lemmas of the same
names in `LocalTorusCoverTopology`, with the same proofs. The proof of
`isOpen_range_powMonoidHom` is the standard argument with the inverse
function theorem.
