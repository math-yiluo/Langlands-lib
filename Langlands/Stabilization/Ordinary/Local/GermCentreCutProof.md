# The geometric dual of a clopen restriction

In `germCentreCut`, let $S$ be the semisimple fibre of `D.c`, and write
$J(S)$ for the corresponding Jordan fibre. The invariant clopen $U$ is
given with $J(O)=J(S)\cap U$. Write $L$ for the regular filter at `D.c`
and $K$ for its restriction to $U$.

The Jordan parameter and the orbit representatives of the germ centre
allow `sourceOver_eq` to replace `D.distributions` by support over the
singleton parameter. `ClopenTests.supported_eq_sum` then identifies this
space with the geometric dual for $L$.

Let $T$ be the quotient cutoff with transpose $P$. A distribution supported
over $O$ is supported over the larger fibre and fixed by $P$, since cutting
a test leaves its values on $J(O)$ unchanged. Conversely, $P$ preserves the
full local dual since $T$ preserves local vanishing. If a test vanishes on
$J(O)$, its cutoff vanishes on $J(S)$ by the assumed fibre equality. Thus
$P$ maps the full local dual onto `sourceOver M O`.

The regular orbital evaluation of $Tf$ agrees with that of $f$ inside $U$
and is zero outside. Hence $f$ vanishes along $K$ exactly when $Tf$ vanishes
along $L$. If a set of indices detects vanishing along $L$, apply detection
to $Tf$ to obtain detection for $f$ along $K$. The same equivalence puts
the image of the full local dual under $P$ in the restricted dual. Every
distribution in the restricted dual belongs to the full one, and $P$ fixes
it because $T^2=T$ makes $Tf-f$ vanish along $K$. This proves equality.

For `D.ordinary`, compose the quotient by local vanishing with its chosen
linear section. This endomorphism kills the vanishing space and differs
from the identity by a map into that space. Transposing gives `IsGerm`.
For any representative $g$ on $L$, the image equality gives the range
condition for $P\circ g$ on $K$. Applying the germ identity to $Tf$ gives
the testwise identity on $K$ by the cutoff formula.

Finally, for each test vanishing along $K$, the rows $g(\mathrm{eval}_i)$
eventually annihilate that test along $K$. The rows lie in the geometric
dual for $L$, finite dimensional by `D.finite` and annihilator duality.
`Germs.uniformGermAnnihilation` therefore gives eventual membership in the
restricted dual, on which $P$ acts as the identity.
