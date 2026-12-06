# The volume of a product with a quotient section

Let \(G\) be a Hausdorff, locally compact, second-countable topological group
and \(H\) a closed subgroup. Equip \(G\), \(H\), and \(H\backslash G\) with
their Borel measurable structures. Assume the measures \(\mu_G\) and \(\mu_H\)
are finite on compact sets, \(\mu_H\) is right invariant, and the quotient
measure \(\nu\) satisfies `IsCompatible H μG μH ν`. Suppose \(S\) maps
injectively to \(H\backslash G\).
For measurable \(A\subseteq H\), \(AS\subseteq G\), and \(\pi(S)\subseteq H\backslash G\),
the ambient mass of \(AS\) is \(\mu_H(A)\nu(\pi(S))\).

Write \(\mu.\mathrm{real}(E)=(\mu(E)).\mathrm{toReal}\), with infinite mass
sent to zero. If \(\mu_H.\mathrm{real}(A)\ne 0\), then
\(\nu.\mathrm{real}(\pi(S))=\mu_G.\mathrm{real}(AS)/\mu_H.\mathrm{real}(A)\).

This is a consequence of the nonnegative Weil integral formula in
`QuotientNormalizingFunction`. At a representative \(s\in S\), the subgroup
fiber of \(AS\) is exactly \(A\), by the injectivity of \(S\) in the quotient and
cancellation in \(G\). Outside \(\pi(S)\) the fiber is empty. The proof applies
Weil's formula to the indicator of \(AS\) and integrates the resulting constant
multiple of the indicator of \(\pi(S)\).
