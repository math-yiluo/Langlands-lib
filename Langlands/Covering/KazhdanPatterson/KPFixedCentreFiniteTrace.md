# Finite changes of local factors in a global trace

`HasKPTraceValue` records a product formula for the full central average of a test and a trace-class operator integrating its cutoff. The reference test fixes the central character and central Haar measure. When the homomorphism from the restricted product is onto, the product factors determine the full average. Under the continuity, measure and central triviality hypotheses of `HasKPTraceValue.realized`, any other representative with these data has the same integrated operator by `integral_cut_eq_of_full_eq`. Hence it has the same trace and is trace class.

`IsKPTraceChange` describes a replacement at a single place multiplying the trace by a fixed scalar independently of the factors elsewhere. `HasKPTraceValue.finite` combines these laws at a finite set of places. For the induction step it resets one changed factor to its original value, applies the induction hypothesis to the other changes and then restores the last factor. The final scalar is the product of the individual scalars.

`isKPTraceChange_corner` derives such a law from `HasKPTestProduct.level_trace` when the occurrences of an irreducible admissible local representation $\rho$ separate operators. The initial local factor is the full central average of the normalized indicator of a compact open subgroup $J$. Left convolution constructs a representative for the replacement by the central average of a Hecke corner test $a$. The multiplier is
\[
 \Theta_\rho(a) / \dim_{\mathbb C}\rho^J,
\]
with division by zero giving zero in Lean. The local calculation assumes a continuous surjection from the restricted product, two-sided Haar measures on the global and selected local groups, and a global isometric action with continuous orbits trivial on the prescribed central subgroup. The iteration starts with a trace-class realization of the initial factors.
