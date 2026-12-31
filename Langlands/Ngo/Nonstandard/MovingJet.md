# One moving jet condition in the presence of fixed jets

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.7.1–4.7.2 and 8.6.6, uses incidence over the curve to avoid tangencies and the singular part of the discriminant. The estimate here allows prescribed jets at other points. It concerns one geometric section on a scheme representing the space of sections.

## The local test

Let $J$ be the finite coordinate index, $N$ the jet length and $r=|J\times\mathrm{Fin}(N)|$. `MovingJet.HasFailure` asks for a geometric point of the curve such that, for every descent of that point to an algebraically closed field $K$ inside the field of the section, one can find $n+1$ discs with distinct centres and trivializations satisfying `Obstruction`.

* The first disc is centred at the descended point. Its jet, viewed as a scheme point of the affine jet space over $K$, has coheight at least two.
* Each of the other $n$ jets has all its coefficients in $K$. Their values and centres need not be specified in this test. In particular the estimate applies when the other jets are prescribed and defined over the ground field.

This formulation isolates the local input. The application to a divisor requires proving the coheight condition for the bad jets and producing the indicated charts.

## The estimate

`coheight_fixed` computes the height of the evaluation kernel of a $K$-rational block. Evaluation is onto $K$, so the quotient has dimension zero and the dimension formula gives height $r$. Embedding $K$ in the field of the section preserves that kernel. `block` computes the projection of joint evaluation by polynomial renaming. Thus `Obstruction.cost` gives joint coheight at least $nr+2$ by `blockCoheight`.

`JointFlat` asks for flat simultaneous evaluation of these jets with the field point formula for the represented section. `CameralChartData.movingThreshold` deduces this uniformly in large degree from the flatness part of `toralTwistJetInterpolation`.

On a smooth relative curve with locally noetherian parameter scheme, `HasFailure.cost` yields parameter coheight at least $nr+1$ assuming `JointFlat`. Apply `configurationField` to just the single moving point. Over the resulting field of definition the joint evaluation bound passes to the lifted parameter by flatness. Projecting to the original parameter scheme loses at most one in coheight. The proof compares the projected point with the original one by the first projection formula for the pullback.
