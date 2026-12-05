# Regularized values at prescribed twists

`ArthurTruncation.exists_regularizedTruncatedInnerProduct_of_qRegularSet` gives a value of
Lapid's regularized integral `I_Q` at any specified twist `ω₀` belonging to each `qRegularSet`
for standard `R ⊆ Q`. Each set depends on the labels of the polynomial orbits in the two
constant terms at `R`. The truncation threshold is the maximum of the thresholds in
`RelativeTruncatedInnerProductPolyExpStatement` and `RelativeTruncationRapidDecayStatement`.

The proof uses `exists_qTerm_of_automorphicOn` to obtain a continuation for each summand.
The finite intersection of the coordinate domains of these continuations is open and dense
and contains `ω₀`. On a common negative coroot cone, each summand is integrable and agrees
with its continuation. This cone uses the sum of the nonnegative bounds for the individual
summands. Adding the continuations on the intersection gives the regularized value at `ω₀`.

This is the regularity in the twist from Lapid 2011, *On Arthur's asymptotic inner product
formula of truncated Eisenstein series*, Lemma 5 (2), p. 321. The proof uses the translated
cone formulas for its summands to specify the domain of regularity and uses formula (11) in
the calculation of the coefficients.
