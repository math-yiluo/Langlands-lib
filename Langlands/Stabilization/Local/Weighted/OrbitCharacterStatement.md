# Character criterion for a measured generator

In the linear extension of Mœglin–Waldspurger, volume 1, II.1.5, p. 196, points carry Haar measures on their neutral centralizers. `OrbitCharacterLaws` gives a derived reduction of the relations in this construction. It applies to the ordinary generator $e_p$ of `PointMeasures`, including singular $p$.

The first assertion is

$$ e_p\ne 0 \quad\Longleftrightarrow\quad \omega|_{\{x\in M(F):x^{-1}p\alpha(x)=p\}}=1. $$

The subgroup on the right is the **full** rational stabilizer. In particular the character test includes rational components beyond the neutral subgroup used for integration.

For a row $g$, preservation of all relations among the generators is equivalent to the single covariance law for `D.form` with `OrbitTransport.factor`, for every conjugating point and transport ratio. Including the stabilizer among the conjugators forces the weighted form to vanish on every zero generator. Thus `PointMeasures.Presentation` is equivalent to this covariance for all rows together with spanning by generators from the closure of each carrying set. The equivalence leaves both spanning and the proof of weighted covariance as inputs to constructing the extension.
