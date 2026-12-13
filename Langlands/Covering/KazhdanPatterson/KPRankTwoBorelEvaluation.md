# Evaluation on ordinary Borel coinvariants in rank two

`rankTwoBorelEvaluation` sends the coinvariant class of a vector of
normalized Borel induction to its value at the identity. It takes values
in the space of the inducing representation. This is the evaluation map
from the usual Jacquet module argument, here constructed for the ordinary
rank-two induction over a nonarchimedean local field. For an upper
unipotent matrix, the Levi projection is one. The covariance formula
therefore shows that evaluation is unchanged by its action. This gives the
linear map by `Jacquet.lift`.

Right translation by $g$ followed by this evaluation yields the value at
$g$. Since the Borel is proper, supercuspidality would make the coinvariant
space zero. Applying the map to every translate would then make every
induced function zero. An irreducible representation has nonzero space,
so `rankTwoLinearPrincipal_not_supercuspidal` excludes supercuspidality
for an irreducible induction of two character lines.
