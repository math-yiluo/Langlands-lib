# Haar nullity of the singular projections

`kpArchRegularConull` proves `KPArchRegularConullStatement`. It uses the rank-two discriminant formula and left invariance directly on the covering group.

For a matrix $A$ with diagonal entries $a,d$ and determinant $D$, set
\[
P_A(t)=(ta+d)^2-4tD.
\]
By `weylDiscriminant_fin_two`, `det_ordinaryWeylDifferential` and `kpRegular_of_discriminant`, regular semisimplicity is equivalent to $P_A(1)\ne0$. This is an open condition. Multiplying the first row by a nonzero $t$ replaces $P_A(1)$ by $P_A(t)$. The polynomial cannot vanish identically. Evaluation at zero would give $d=0$, and then evaluation at $1$ and $-1$ would give $8D=0$, contradicting invertibility in characteristic zero.

Let $q$ be a continuous surjective group homomorphism to the local linear group. For each $x$, the finitely many zeros of $P_{q(x)}$ have additive Haar measure zero. The joint nonvanishing set is measurable by continuity. `Measure.ae_ae_comm` therefore gives a single nonzero $t$ with $P_{q(x)}(t)\ne0$ for almost every $x$. Choose $g$ with $q(g)=\operatorname{diag}(t,1)$. Left translation by $g^{-1}$ now gives regularity of $q(x)$ almost everywhere.

At each infinite place, `infiniteCoordinates` and the surjectivity in `kpPureArchimedeanCover` give the required homomorphism. The completion has the topology of a finite-dimensional real normed space by `exists_normedSpace_real_infiniteCompletion`, so its additive Haar measure has null singletons. The cover is locally compact and second countable, giving the measure finiteness conditions for Fubini. The finite intersection over the infinite places is open and conull.
