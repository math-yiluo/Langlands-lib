# Characters in the chart of a twisted group

`transportCharacter_chart` computes the transport of a character in a
torsor chart. Suppose a base endomorphism $a$ carries a frame $q$ to
$q\cdot d$. If $C$ is the chart from the original group to its twist,
then the transport of $\chi\circ C^{-1}$ is the transported character
of the original group precomposed with the inverse action of $d$ and
then evaluated in the inverse chart.

To see this on points, restrict the frame to a test object before and
after changing its structure map by $a$. The two restrictions differ
by $d$, by functoriality and equivariance of restriction. The chart's
change-of-frame law then identifies the descent of the point obtained
by applying $d$ and the chart with the chart of the descended point.
Evaluating the two characters on such points by `transportCharacter_points`
and cancelling the two isomorphisms gives the formula.
