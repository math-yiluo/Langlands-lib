# The finite factors of the epsilon tensor

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.1, printed p. 1225, defines the summand with a distinguished
place. X.7.2, p. 1228, sums over places. For the **finite** places `V`
of a level we form
\[
 h_i(f)=\epsilon_{\tilde M,i}(f_i)\otimes
           \bigotimes_{j\ne i} f_{j,\tilde M},
 \qquad h_{\mathrm{fin}}(f)=\sum_{i\in V}h_i(f).
\]
The order is the index order of the tensor product, with the factor
at \(i\) replaced in its own slot. `constants` is the tensor of all
constant terms. It supplies the finite factors for a summand with an
infinite distinguished place.

The group and Levi come from `AdelicInduction.AtLevi` for one rational
inclusion. Each source factor is `Twisted.tests` for the semisimple
coordinates of the local triplet. For the special triplets the coordinates
separate the pinned exceptional classes. This is the domain of VIII.4.4,
pp. 974–977, with the geometric interpretation given by `TwistedMapStatement`
under its local hypotheses. `Twisted.epsilon` uses the endoscopic weighted
row minus the invariant row. All other factors use `SourceLevi.constant`
and the compact inclusion into the almost compact orbital quotient.
`Source` and `Target` are algebraic tensor products. The construction
does not require a choice of completion of a tensor product.

For each choice of local auxiliary rows let \(c_j\) be the transferred
constant term and \(d_j\) the transferred epsilon value. The transfer
is the product of `almostAuxiliaryValue` on pure tensors, extended
linearly. Each factor uses the X.3.5 (1) normalization, p. 1164, with
transfer factor divided by the rational component index. The first
two identities are the calculation underlying X.7.7, p. 1239,
\[
 \mathrm{trf}(\mathrm{constants}(f))=\prod_j c_j(f_j),\qquad
 \mathrm{trf}(h_i(f))=d_i(f_i)\prod_{j\ne i}c_j(f_j).
\]
Here the rows can be chosen independently. The application to a global
datum takes its localized rows. Under key hypothesis 1 with specified
multipliers \(s_i\), each summand has transfer \(s_i\) times that of
`constants` on every tensor. Summing gives the finite part of the
calculation leading to X.7.7 (1), p. 1240.

These are identities of orbital evaluations. The application of the
trace formula in X.7.2 additionally needs support on regular elements at
one place and \(\tilde M\)-cuspidality at two places. Neither application
of that formula nor the infinite-place factors are asserted here.
