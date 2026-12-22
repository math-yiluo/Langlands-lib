# Archimedean matching in fixed measure coordinates

`ArchIntegrals.matching` uses the invariant and stable orbital quotients of
`ArchQuotients`. Fix a norm datum, auxiliary extension, finite transversals
for source matching classes and target stable classes, and a factor on
matching pairs. Write $d=|\det(1-\theta^*)_{\mathrm{mov}}|_F$ for the absolute
pinned determinant in the norm datum. The source integral $I_p(f)$ uses
the connected centralizer. Write $i_p$ for its index in the full centralizer.
For each strongly regular row $\delta$ the finitely supported coefficients
`coeff` give the formula of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.2.4, pp. 34–35,

$$
  A_\delta(f)=\sqrt d\sum_{p\in R_\delta}
     \Delta(\delta,p)i_p^{-1}I_p(f).
$$

`row_apply` evaluates the linear combination of singletons, including
the zero sum for an empty transversal. `row_raw` cancels the index against
the conversion to the full-centralizer integral $O_p$. If $D_p$ denotes
the absolute moving determinant, `sourceRoot_conversion` gives
$\sqrt d\sqrt{D_p}=d\sqrt{D_p/d}$ since $d>0$. Hence

$$
  A_\delta(f)=d\sum_{p\in R_\delta}
     \Delta(\delta,p)\sqrt{D_p/d}\, O_p(f).
$$

The last root is `Transfer.Archimedean.sourceRoot`, which removes the
moving torus as in Shelstad, *On geometric transfer in real twisted
endoscopy*, §5, pp. 1936–1938. The Library uses the same expression with
the normalized absolute value for complex points.

`matches_iff` assumes `Transfer.Archimedean.MatchingStatement`, the factor
law, compatible measures, finite-dimensional real models and `SameRoots`.
The last condition identifies every projected root in a stable row with
the upstairs root of its base point. Use the transversal formula in the
matching statement, take this common root out of the stable sum and
cancel $d$. Then `Matches` for $f,g$ is equivalent to the equations
$S_\delta(dg)=A_\delta(f)$ for every row. The scalar applies in the fixed
upstairs full-stabilizer coordinates of `ArchIntegrals`. This calculation
does not identify different Haar measure choices.

`exists_matches` transports test-level existence along this equivalence.
Given existence for the rows, `unique_transfer` constructs the unique
linear map on the quotients by `transferDescent`. Indeed, when the rows
are dense and stable orbital functions are continuous on the regular
locus, their vanishing on all rows implies vanishing throughout that
locus (`determines`).

For localization as in MW I.5.9, pp. 138–140, `mem_locus` shows that
every point with nonzero coefficient belongs to the matching locus,
by expanding the sum of singletons. Suppose matching regular parameters
satisfy $r(p)=n(s(\delta))$, where $n$ is continuous and $n(Y)\subseteq X$.
Pulling a neighborhood of $X$ back by $n$ then gives a neighborhood of
$Y$ on which every contributing source parameter lies in the original
neighborhood. This proves `rows_near` for the two induced filters.
