# Continuation of the complex adjacent normalization comparison

Consider an adjacent transposition on a tuple of irreducible admissible
complex singleton blocks. Write \(d_i,d_j\) for the corresponding
character data and \(z\) for the spectral difference augmented by the
exponent of \(d_i d_j^{-1}\). Let \(n\) be a positive integer and put
\(t=z+|k_i-k_j|/2\), where \(k_i,k_j\) are the weights. For a fixed
\(K\)-finite compact input in the common singleton
model and fixed evaluation point, suppose the scalar \(H\) is holomorphic
when \(\operatorname{Re}z>-1/n\) and satisfies the cleared simple
Gamma normalization there on \(\operatorname{Re}z>0\).
`kpComplexAdjacentContinuation` identifies \(H\) with the value of the
Mœglin–Waldspurger normalized presentation for the standard additive
character, times \(n/((-1)^{k_i} \mathrm{i}^{|k_i-k_j|})\), after
clearing the presentation denominator.

The proof applies `kpComplexAdjacentMWComparison` on the far right
where the Gamma factors used in the comparison are nonzero. The Gamma
recurrence gives the factor \(n\) when the argument scales from \(t\)
to \(nt\). The entire presentation numerator is evaluated on the fixed
compact input by `MeromorphicFamily.differentiable_num_eval_changeExponents`.
After clearing the denominator, both sides are holomorphic on the
convex strip and agree near a regular point, so they agree on the strip.
