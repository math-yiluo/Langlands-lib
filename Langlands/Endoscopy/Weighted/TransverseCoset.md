# Root incidence in a translated coset of elliptic parameters

This is the counting argument at the end of Halleck-Dubé, Lemma 16.22,
pp. 164–165, following (16.4.5). It works for a prescribed node $B$ in
the ambient face $L$. In the transverse calculation $B$ adds the bad root
to the inducing subsystem.

Write $Z$ for the original fixed centre of $L$, $Y$ for that of the
original inducing Levi, $Y'$ for the fixed centre of the inducing subsystem
and $K$ for the fixed centre of $B$. Suppose $[K:Z]$ is finite.
`Retaining` selects the elliptic classes of $sY/Z$ whose induced node
contains $B$. If $s$ belongs to $KY$, `card_retaining` counts
$[Y\cap K:Z]$ such classes. In fact choose $t\in sY\cap K$. Translating
by $t^{-1}$ sends the classes bijectively to the image of $Y\cap K$ in
the quotient by $Z$. For surjectivity, a representative $tx$ with
$x\in Y\cap K$ retains $B$ even after changing it modulo $Z$. Its induced
centre lies between $Z$ and $K$, so this class is elliptic.

`incidenceTable B z` takes the value $z$ on nodes containing $B$ and
zero elsewhere. `evaluate_incidence` shows that the full coset expansion
at $L$ gives $z$ when $KY=Y'$. Indeed `CorootSystem.stable_incidence`
divides $z$ at a retaining node of centre $H$ by $[K:H]$. Its coefficient
in the coset expansion is $[Y':Y]/[H:Z]$. Thus each retaining class gives
$[Y':Y]z/[K:Z]$. By the second isomorphism theorem
$[Y':Y]=[K:Y\cap K]$, cancelling the denominator after summation.
The argument assumes the finite index and product of centres explicitly.
It does not compute orbital integrals.
