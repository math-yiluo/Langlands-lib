# From punctured opens to weight bounds for subquotients

`EnoughPunctures` is a geometric sufficient condition for the relative
line step. Let \(Y=X\times\mathbb A^1\), let \(A\) be perverse on \(Y\)
and let \(y\) be a finite point of \(Y\). The condition asks for a
finite étale base change \(T\to X\), an affine open immersion
\(j:U\to V=Y\times_X T\) whose composite with \(a:V\to Y\) meets \(y\),
and a twist \(K\) on \(U\) trivialized by a surjective finite étale
cover. It requires `PhaseUpper` for
\[
  j_!\bigl(j^*a^*A\otimes K\bigr)
\]
over \(T\). The choices can depend on the point. No weight bound or
mixedness enters the geometric hypothesis.

`Tested.extend` proves that extension by zero along an affine open
immersion preserves the perverse, mixed and test conditions. The
upper perverse bound follows by the stalk description of extension
by zero. The lower bound follows by relative Artin vanishing.
Realization commutes with compact direct image, so mixedness follows
from preservation of upper weight bounds and the affine tests follow
by `onTestsAffineShriek`. Restriction of this extension recovers the
input by the unit of the extension and restriction adjunction.

`Tested.onOpen` applies `Tested.upperOfPhase` to the extended twist,
restricts the result and removes the twist by finite étale descent.
`lineStepOfPunctures` applies this argument after each chosen finite
étale base change. The criterion on \(T\) follows from the one on
\(X\) by finite pushforward. The inequalities over the opens imply
the original bound by `boundOfPieces`, using mixedness of \(A\).

`weightSubquotients_of_punctures` chooses a nontrivial additive
character of each finite field and applies `weightSubquotients_of_lineStep`.
It is conditional on `EnoughPunctures` for these characters, supplied
in its hypothesis for every nontrivial character.
