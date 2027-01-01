# Reading selected inducing labels with a counted residual spectrum

In Arthur, *The Endoscopic Classification of Representations*, §1.5,
pp. 45–46, (1.5.3)–(1.5.5) and Theorem 1.5.2, multiplicities belong to
discrete parameters of the given target. For unitary groups Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, pp. 34–35, (2.5.1)–(2.5.8) and Theorem 2.5.2 fixes the choice of
embedding. The following auxiliary implication addresses which inducing
labels can intervene in a comparison with those discrete sums.

`SelectedLabels` assigns data to each joint label and proper Levi pair
for which the indicated selected space index set is nonempty. A positive
degree linear sum `s` has a polynomial description `p` and an exchange
rule for the opposite block. There are two possibilities.

* The two blocks fill the degree. The squared radius is twice `square G.P s`,
  the transferred class is represented by the product of the two polynomials,
  and any prescribed determinant is trivial.
* A selected lower site `L` fills the remaining degree, contributes `L.t ^ 2`
  to the squared radius and supplies a twisted polynomial factor. Radius
  compatibility and `CountedResidual S L` are required for this same `L`.

`CountedResidual` requires a lower target with the same determinant test
and, in positive lower degree, the same parity test. The lower source has
the same seed and the two cuspidal inclusions agree after relabelling.
There must be data giving `CountedConclusion` at that lower site, with
preservation of every closed parameter fibre under the displayed change
of discrete model.

`SelectedLabelsStatement` assumes the transport and lower induction
statements, the lower rank hypotheses and the opposite rule. It deduces
`LowerInducing`, the ordinary `H.Inducing` and `ResidualInducing` on this
joint system. The selected polynomial descriptions and lower counted
comparisons are inputs. This implication does not establish their existence
for automorphic inducing spaces.
