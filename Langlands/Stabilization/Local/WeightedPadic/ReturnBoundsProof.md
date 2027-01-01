# Proof of the return bounds

`returnBounds` applies `levelTests` to both orders of the pair. Throughout,
$O_s J_s T=b(s)T$ and $T$ commutes with every $O_sJ_t$.

## Forward bound

Fix a test pair $f,g$ with adjunction constant $k$. Apply the adjunction
formula with $v=Tx$ and $w=J_sTx$. Conjugating the resulting identity and
also taking its absolute value gives

$$
b(s)\|fTx\|^2=\overline k\|gJ_sTx\|^2,\qquad
|b(s)|\|fTx\|^2=|k|\|gJ_sTx\|^2.
$$

For every nonzero $y$ of the target, the tests can be chosen with $gy\ne 0$.
The second equality bounds $\|gJ_sTx\|^2$ by
$(\|fT\|^2/|k|)|b(s)|\|x\|^2$. The maps from the finite dimensional spaces
are continuous.

The lemma `bound_of_tests` combines such estimates by compact induction on
subsets of the target unit sphere. Near each unit vector $y$, the corresponding
$\|gz\|^2$ is bounded below by a positive constant. Writing $J_s Tx=r z$ gives
a bound on $|r|^2$ there. On unions the larger of the two constants suffices.
Compactness gives a common bound on the sphere. Normalizing a nonzero output
and then using the defining operator norm estimate proves the forward bound.

## Reverse bound

For a nonempty parameter set fix $t$ in it and put $Z=J_t T J_t^{-1}$. Mixed
commutation gives $O_s Z=T O_s$ for all $s$. Applying $O_s$ to $J_s O_s Z$
gives $b(s)O_s Z$, so injectivity yields $J_s O_s Z=b(s)Z$. The forward bound
with the families interchanged controls $O_s Z=T O_s$. For the empty set the
bound is vacuous.

## Phase and lower bound

Choose $x$ with $Tx\ne 0$ and tests with $fTx\ne 0$. The two identities give
$b(s)=(\overline k/|k|)|b(s)|$. Squaring the inverse estimate
$\|fTx\|\le A\|gJ_sTx\|$ and using the absolute value identity gives
$1\le (A^2/|k|)|b(s)|$. Taking the maximum of the three bounding constants
and one gives a single positive constant for the conclusion.
