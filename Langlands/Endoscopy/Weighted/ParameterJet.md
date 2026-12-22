# Jets of rational regular parameters

Fix an unramified stage $P$ over $F$ with identification $j$ of the
separable closures. For regular parameters $b,b'$ over the lower and
upper fields, `ParameterJet` at $N$ says that for representatives $X,Y$
the vectors $X,j^{-1}Y$ agree to depth $N$ on the Levi invariant
polynomials over a given field $k$ of coefficients in the lower closure.
The valuation here is the extended lower valuation. The comparison only
uses the two orbits, so it can be made before comparing the two splitting
quotients.

`at_reps` shows that the condition holds for every choice of the two
representatives if it holds for one. Indeed, pulling back values commutes
with the Weyl action, and evaluating an invariant polynomial is constant
on each orbit by `toralValue_weylPoint`. The scalar extension parameter
satisfies the comparison at every depth since one can choose the upper
representative to be $jX$.

Suppose $k$ is finite, both parameters are integral, and the ambient Weyl
order is invertible in the lower closure. Fix $X$ representing $b$ and
choose a natural number $n$ strictly above all of its root valuations.
For $m$ the order of the Levi Weyl group, `existsUnique_match` deduces
from `ParameterJet` at $m^2 n$ that there is a unique $Y$ representing
$b'$ with `ToralMatch` at $n$.

For existence, pull back any upper representative. It remains integral
by `integral_value`. The congruence on invariants gives a common Weyl
translate by `LeviInvariantJet.exists_weylPoint`, and applying this
translate before pulling back gives the desired representative. For
uniqueness, pull both representatives back, apply `RootJetDepth.unique`
in the same orbit, and transport their equality through $j$. The depth
uses only the chosen lower data, so the same estimate applies at every
unramified stage.
