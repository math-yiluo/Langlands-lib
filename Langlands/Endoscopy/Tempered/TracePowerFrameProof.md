# Differentiating weighted trace powers

`Langlands.Endoscopy.Tempered.tracePowerFrame` proves `TracePowerFrameStatement`.

Write $X=i(x)$ and $Z=i(z)$. The strict derivative of the power of degree
$k+1$ has one summand $X^{k-a}ZX^a$ for every $0\le a\le k$. Compose it
with the continuous linear functional $A\mapsto t(u A)$. Cyclicity moves
the last power to the front, where it commutes with $u$. Every summand
then gives $t(uX^kZ)$. Combining the component derivatives yields the
stated strict derivative $q$ of the tuple.

Choose a linear left inverse of $i$. Apply it to each $v_j(w)$ and form
the sum of the rank-one operators multiplying these vectors by the
coordinate functionals. This gives a continuous family $C_w$ because all
spaces involved are finite-dimensional and the powers vary continuously.
The image identity follows since each $v_j(w)$ lies in the range of $i$.

At $x$, independence and spanning give injectivity of $C_x$ and coverage
of the centralizer. Every frame vector commutes with its base point.
By characteristic zero, vanishing of $q(z)$ forces all the individual
trace pairings to vanish, hence also the pairing with $C_x b$ for every
$b$. Testing on the coordinate vectors gives the converse. The result now
follows from `centralizerFrame`.
