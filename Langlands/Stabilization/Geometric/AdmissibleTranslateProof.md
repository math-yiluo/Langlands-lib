# Coefficient detection by the left regular action

`Langlands.Stabilization.Geometric.admissibleTranslate` proves
[`AdmissibleTranslateStatement`](AdmissibleTranslate.md). The key is to
fix a test $f\in X$ before choosing the separating operators. This allows
both the operators and the orders of annihilation to depend on $f$.

## Pullback to the multiplier algebra

The evaluation map $W\mapsto\rho(W)f$ from $A$ to $E$ is complex linear.
Pulling back each translate gives the linear form
$$
 d_y(W)=D_y(\rho(W)f).
$$
Apply the isolation clause of [`centralTranslate`](CentralTranslateProof.md)
with test space $A$ and operator algebra the image of left multiplication
$L\colon A\to\operatorname{End}_{\mathbb C}(A)$. At each $y$ take the
single form $d_y$ indexed by `Unit` with coefficient $1$, so the sole index
belongs to the support.

For every $W\in A$ and $Q\in\operatorname{im}L$, a nonzero value
$d_y(Q(W))$ makes $Q(W)\in A$ a witness that $y$ belongs to the finite
set in the hypothesis at $f$. This proves the required finiteness for the
entire orbit of each $W$.

For each pair of distinct translates choose $T,a,b,m,n$ as in the
separation hypothesis at $f$. Since $L$ is an algebra homomorphism,
$L(T)$ commutes with every $L(U)$ and
$$
 (L(T)-a\,\mathrm{id})^m(W)=(T-a\cdot 1)^m W.
$$
The analogous identity holds for $b,n$. The given power identities
therefore annihilate the respective pullbacks on all of $A$.

## Isolation and independence

For the chosen $z$, isolation at $1\in A$ gives an operator $Q$ with
$d_z(Q(1))=d_z(1)=D_z(f)$ and $d_y(Q(1))=0$ whenever $y\ne z$. By
preservation of $X$ we can apply the vanishing sum to $\rho(Q(1))f$.
Using `finsum_eq_single` gives
$$
 0=\sum_y^{\mathrm{fin}}D_y(\rho(Q(1))f)=d_z(Q(1))=D_z(f).
$$

Varying $f$ proves vanishing on $X$. Thus an expansion of $D_z|_X$ in a
family $B_j\colon X\to\mathbb C$ represents the zero function. Linear
independence makes `Finsupp.linearCombination` injective, so its coefficient
vector is zero. This step allows a different family for each $z$ and uses
no additive closure of $X$.

The motivating sums are (9.3) and (9.4) of Arthur, *A stable trace formula
III. Proof of the main theorems* (`arthur-stable-trace-formula-III`, §9,
pp. 129–131). Applying the criterion to admissible tests or admissible
unstable tests requires verifying its hypotheses on the respective set.
