# Compact type bounds by interpolation at regular parameters

`SampleInterpolationStatement` is a conditional form of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4 (1)–(2), p. 461. It combines the induction by lowest types and the realization on one block in Delorme–Mezo, *A twisted invariant Paley–Wiener theorem for real reductive groups*, §7, Proposition 4 and (7.11), and §8. Here the comparison with the spectral coordinates allows pointwise limits of combinations of trace distributions.

Fix a real reductive group, a topological twisted space with basepoint, Haar measure and continuous unitary character. Use the smooth compactly supported tests in group charts. Let $\Phi$ be a linear transform into Paley–Wiener families over finitely many Levis. For each Levi choose two bases respecting the same local character blocks. The original basis in `Characters` supplies the coordinates of the families. The second basis $D_m$ carries an assignment $j\mapsto s_m(j)$ of natural number levels. Both this assignment and the map from local to ambient spectral types must have finite fibres on each Levi.

Choose an increasing exhaustion $E_n$ of compact types up to isomorphism. `SampleLevel` specifies finitely many twisted inducing blocks at level $n$, with charts, sampled points and intertwining conditions as in `RegularSlices`. Assume the following.

* The selected types of each block belong to $E_n$. In the ordinary compact representations at its samples no type of any earlier $E_m$ occurs. Nor does a selected type of any other block at level $n$ occur there.
* For each block and character there are fixed compact models `Frames` for which the required character coefficients are in the span of the ordinary scalar integrals on tests of the selected left type, as in `SmoothMatrix`.
* For each test $f$, the trace values on each sampled slice admit a restriction expansion `Samples.Expands` from $\Phi f$.
* For each $m,j$ and imaginary parameter, evaluation of $\Phi$ against $D_m(j)$ lies in `SampleLevel.closedSpan` at level $s_m(j)$. This is closure in the product of copies of $\mathbb C$ indexed by all tests, so it permits pointwise limits of finite linear combinations of sampled traces.

Then the spectrum of second-basis imaginary evaluations has `Interpolation` with left bounds $E_n$ and a `SupportLink` to the spectrum of the original coordinates at all complex parameters. For the latter, each finite two-sided compact type bound implies a uniform finite ambient spectral type bound. Conversely, each finite spectral bound gives a uniform finite two-sided compact bound for representatives of transforms of tests with that support.

If the image of $\Phi$ equals the invariant families for a given group action, then for every finite spectral set $S$ there is a single finite compact bound $\Omega$ such that **every** invariant family supported in $S$ is $\Phi g$ for some smooth test $g$ with both left and right types in $\Omega$. The image description and the construction of the sampled blocks and expansions are hypotheses of the criterion.
