# Central translation and stable multilinear forms

Consider the fixed archimedean matching pairs and translation characters of `ArchCentralFamily`. For each place `Local.Model` supplies convergent source and stable orbital integrals, neutral source data, representatives, the discriminant equalities `SameRoots`, a linear transfer on the orbital quotients and determination of the stable quotient by the strong rows. The stable space is the actual quotient `ArchIntegrals.SI`. These hypotheses permit stable functionals that need not be evaluations at a regular element.

For a central parameter $x$, `fromSource` transfers the class of the translated original test. `fromTarget` takes the stable class of the translated auxiliary test multiplied by `twistDet`. This last scalar comes from the conversion in `ArchRawMatching.row_transferSum`. In the stable quotient `fromTarget_eq` proves

$$Y(x)=a(x)X(x),$$

where $X$ denotes `fromSource`, $Y$ denotes `fromTarget` and $a$ is the central multiplier. Indeed the normalized evaluation of $X$ at a strong row is the source sum times `twistDet` times the target discriminant root. The choice of source representatives can be changed by comparing both translated sums to the same stable sum via `Local.target_eq` and cancelling the unit $a(x)$. Evaluating $Y$ by `stable_apply` then gives the desired equality on the determining rows. Both normalization factors are nonzero, so `raw` recovers the original unnormalized values on $X$ and $Y$.

For a finite family `translated_form` computes the effect on any complex multilinear form on the stable quotients. The multiplier is the product of the individual characters. In particular `matchesProducts_iff_forms` shows that equality for all such forms at every translate is equivalent to `MatchesProducts` on the strong rows. If any $X_i(x)$ vanishes, multilinearity makes both values zero. Otherwise each class has a nonzero evaluation on a strong row by determination. Choosing these rows gives a nonzero product, forcing the product multiplier to equal one at $x$. In the other direction take the product of the linear forms `raw`.

The argument is algebraic and uses the quotient identities of `ArchRawMatching` and `SimultaneousTransfer`. It applies to a distribution once its evaluation on the family has been identified with a multilinear form on these spaces. It does not establish that identification for arbitrary adelic orbital integrals.
