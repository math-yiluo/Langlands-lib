# Occurrence in relative cohomology from split coefficient maps

Let \(T\) be a complex algebra acting on a coefficient module
\(W\) and commuting with the group and Lie algebra actions of a
Harish-Chandra pair. `cohomologyAlgebraAction` gives the induced
algebra homomorphism to endomorphisms of \(H^q(W)\).
It applies `cohomologyMapLinear` to each coefficient operator.
Functoriality gives multiplicativity and the unit law.

Suppose a complex-linear family indexed by a \(T\)-module \(Z\)
gives coefficient intertwiners \(a_z:V\to W\) with
\(a_{tz}(v)=t\,a_z(v)\). For a class \(c\) in \(H^q(V)\),
`cohomologyEvaluation` is the \(T\)-linear map \(Z\to H^q(W)\)
sending \(z\) to \(H^q(a_z)(c)\). Linearity in \(z\) follows
from linearity of the map on cohomology in its coefficient
map. The composition law gives equivariance for \(T\).

If \(H^q(V)\) is nonzero and \(a_{z_0}\) admits a retraction
intertwining the group and Lie algebra actions,
`nontrivial_cohomologyHom_of_split_eval` gives a nonzero
\(T\)-linear map. Indeed, the value at \(z_0\) detects a nonzero
class because relative cohomology preserves the retraction.
