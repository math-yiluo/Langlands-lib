# An inducing basis adapted to Levi characters

For a parabolic with commutative adelic Levi group, `exists_leviBasis` constructs a countable Hilbert basis of the inducing space with representatives in the space of square-integrable inducing forms. It assumes the reductive, Iwasawa, maximal compact and matrix embedding hypotheses needed for parabolic finiteness, together with a continuous, compactly supported nonnegative coordinate weight of integral one. Each representative $v$ is a `LeviEigenform`. Thus for some continuous character $c$ of $M(\mathbb A)^1$ with $|c(a)|=1$, it satisfies

$$v(j(a)g)=c(a)v(g)$$

for every norm-one Levi element $a$ and every adelic $g$, where $j$ is the Levi inclusion into $G$. This choice of basis separates the inducing characters needed to analyze the spherical action on the ordinary continuous spectrum.

The finite-dimensional span of pointwise Levi translates supplied by `leviShift_finite` descends to a finite-dimensional span of classes. Choose a finite generating subset of the translates and use induction on span membership to transport linear relations to almost-everywhere restrictions. `leviIsometry_restriction` identifies the resulting translates in the weighted space and `leviShift_squareIntegrable` keeps their representatives in the inducing space. The action laws make each orbit span invariant. Apply `exists_jointBasis` to these commuting isometries, using second countability of the weighted space. Closure of the square-integrable forms under linear combinations supplies a single representative for each vector of the basis.

The eigenvalue of each shift has norm one by isometry and normalization. The faithful restriction theorem `eq_of_ae_inducedRestriction` applied to the translated form and the scalar multiple turns the almost-everywhere eigenvalue equation into equality of functions. The representative is nonzero since its class has norm one. Evaluation at a point where it does not vanish shows that the eigenvalue depends continuously on the Levi element and obeys the character laws.
