# Proof of the cycle rank bound for numerical Picard torsion

`numericalTypePicardGraphBound` proves
`NumericalTypePicardGraphBoundStatement`. Write \(A\) for the integral
intersection matrix and \(m\) for the positive integral vector with
\(Am=0\). Multiplying rows by the constant-field degrees sends the
image of the degree matrix to the image of \(A\). Since multiplication
by the diagonal matrix of those degrees is injective over \(\mathbb Z\),
it induces an injection of \(\operatorname{Pic}(T)\) into
\(\operatorname{coker}(A)\).

Over \(\mathbb F_\ell\), let \(D\) be the incidence matrix with one row
for each ordered representative of an undirected edge. A vector
annihilated by \(D\) is constant on adjacent vertices and therefore
constant on all vertices by connectedness. Thus \(\operatorname{rk}D=n-1\).
Let \(M\) be diagonal with entries \(\overline m_i\) and let \(W\) be
diagonal on edges, with entry \(-\overline m_i\,\overline a_{ij}\,\overline m_j\)
for the edge \(i<j\). On distinct indices \(D^{\mathsf T}WD\) and
\(M\overline A M\) agree by the unique edge contribution. The diagonals
agree because both matrices have zero row sums. The hypotheses make
\(M\) and \(W\) invertible. Consequently \(D^{\mathsf T}W\) also has
rank \(n-1\) and \(D^{\mathsf T}WD\) has the rank of \(\overline A\).
The matrix rank inequality for a product yields
\(2(n-1)\le\operatorname{rk}\overline A+e\). Rank–nullity bounds
\(\dim\ker\overline A\) by \(2+e-n\).

The proof sends an element of \(\ker\overline A\) to the class of \(y\)
in \(\operatorname{coker}(A)\), choosing an integral lift \(z\) and
writing \(Az=\ell y\). Two lifts differ by \(\ell w\), and their values
of \(y\) differ by \(Aw\), so the map is well defined and additive.
Every class killed by \(\ell\) arises in this way, which also gives
finite-dimensionality. The nonzero vector \(\overline m\) is in this
map's kernel because \(Am=0\). The rank bound loses one dimension
under passage to the integral torsion, and the injection of Picard
groups transfers the resulting bound to \(\operatorname{Pic}(T)[\ell]\).

The bound and the Picard injection come from *Semistable Reduction*,
Stacks Project version `ed88ff78`, literature ID
`stacks-project-ed88ff78-semistable-reduction`, SHA-256
`4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`,
Lemma 2.6 (tag 0C6X, pp. 4–6) and Lemma 4.3 (tag 0CE7, p. 11).
The Lean proof uses the matrix rank inequality over the residue field and
the lift-and-divide map to bound the torsion. The source obtains the bound
from the integral incidence lattices and their duals.
