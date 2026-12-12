# Smooth germ sections and constant-coefficient differentiation

On an open set \(U\) of a real normed space \(E\), a smooth germ section assigns
a complex-valued smooth germ to each \(x\in U\). The germs are compatible if
each is the germ of their base-point evaluations near its base. Extending
the evaluation by zero outside \(U\) gives a function on \(E\) that is smooth
at every point of \(U\).

`SmoothCartesianGerm.smoothSections` is the submodule of compatible families
for the pointwise action of \(\operatorname{Sym}_{\mathbb C}
(\mathbb C\otimes_{\mathbb R} E)\) by constant-coefficient differentiation.
For a real direction, the evaluation of the pointwise derivative agrees with
the corresponding directional derivative on \(U\). Openness gives the local
equality of functions that proves compatibility of the differentiated germs.
Complex linearity and multiplication extend this result to the symmetric
algebra.

`sectionOfFunction` takes the germs of a function smooth on \(U\).
`eq_of_eqOn_sectionEvaluation` shows that agreement of evaluations throughout
\(U\) implies equality of sections. `sectionEvaluation_smul` identifies the
evaluation of a differentiated section with the evaluation of the
corresponding germ operator, and `fderiv_sectionEvaluation` gives the
ordinary derivative formula for real generators.
