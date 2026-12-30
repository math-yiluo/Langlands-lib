# Comparing stable coefficients across a central projection

`stableRestrictionLaws` proves `StableRestrictionLaws`. For one lattice
class $J$, let $R$ be the original row for $G$ and $T$ the restricted row
for $G_J$. Write $L$ for `StableRestriction.map`, which includes the space
of logarithmic germs and projects the ordinary induction quotient. Given
the comparison data and the induction hypothesis `Smaller` at $v$, the
formula is

$$
  \sigma^G_J(v)=[Z_J:Z]^{-1}L\bigl(\sigma^{G_J}_J(v)\bigr).
$$

Here $Z$ and $Z_J$ represent the Galois-fixed centres of the two dual
groups. The formula also carries stable representability from $T$ to $R$.

The source is Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, III.1.2(i) and the first deduction towards (ii), printed
pp. 315–317 (PDF pp. 342–344), `moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
The source treats the unipotent fibre. In Lean the rows share a given
fibre and `StableRestriction` supplies the geometric identifications,
including the root subsystems and the representatives of central parameters.

## Counting lifts and comparing weights

Write $\pi$ for `project`. For a fixed downstairs index $j$ with base
representative $b$, `ClassFibres.card` sends $i$ in its fibre to the class
of $b^{-1}u_i$ in $Z_J/(Z\cap Z_J)$, where $u_i$ represents $i$.
The condition `modulo` puts $b^{-1}u_i$ in $Z_J$. Equality of classes
implies $u_i^{-1}u_k\in Z$, hence $i=k$ by `distinct`. For $z\in Z_J$,
`complete` gives a lift representing $bz$ modulo $Z$. This proves
surjectivity and gives the relative index as the fibre cardinality even
without an inclusion $Z\subseteq Z_J$.

For the two rows, an active parameter is elliptic and carries $J$.
By `subsystem` the projected roots are the original parameter's roots
restricted to $J$, as in (4) on p. 316. The ranks agree, so
`mem_classes_rootsIn` with $J\subseteq J$ retains the class. Together
with the supplied ellipticity this proves that $\pi$ sends active
parameters to active parameters.

Put $Z=P_1$, $Z_J=Q_1$, where $1$ denotes `none`. The identity is active
and $\pi(1)=1$, so `upper` at the identity gives $Z\subseteq Z_J$.
Write $k=[Z_J:Z]$, $w_R,w_T$ for the endoscopic weights and
$d_i=[Q_{\pi(i)}:P_i]^{-1}$ for `factor`. For active $i$, `compare` uses
multiplicativity along both chains

$$
  Z\subseteq P_i\subseteq Q_{\pi(i)},\qquad
  Z\subseteq Z_J\subseteq Q_{\pi(i)}.
$$

Taking reciprocals of the equal products gives
$w_R(i)d_i=k^{-1}w_T(\pi(i))$, with $d_1=k^{-1}$.

## Comparing the two sums

`ordinary` proves $L(\rho^T_J(v))=\rho^R_J(v)$ as in II.3.3(i), p. 283.
Each original orbital basis vector occurs in the restricted basis.
`basesIn_restrict` identifies the sets of root bases spanning $J$, and
`basis` matches the weights on that set. Thus the logarithmic sums agree
term by term. On the distribution factor, `ann` allows projection of the
class of the same vector. Equality on the orbital basis gives equality
of linear maps, which the proof evaluates at `forgetStable p s v`.

Let $e_R(i)$ and $e_T(j)$ denote the row entries at $J,v$. In `total`,
`rhoIdentityJ_eq` gives (1) on p. 315 for each row. The identity entry
is $\sigma_J(v)$ with weight one. Inactive parameters contribute zero.
For the second equality below, `regroup` groups the original parameters
by their projection and applies the weight comparison.

$$
\begin{aligned}
  \sum_{i\text{ active}} w_R(i)e_R(i)
     &= \rho^R_J(v) = L(\rho^T_J(v)), \\
  \sum_{i\text{ active}} w_R(i)d_i L(e_T(\pi(i)))
     &= \sum_{j\text{ active}} k k^{-1} w_T(j)L(e_T(j))
      = L(\rho^T_J(v)).
\end{aligned}
$$

Each fibre has exactly $k$ terms, and `finite` gives $k\ne0$. Thus the
two sums over the original parameters agree before using `Smaller`.
In `restrict` this hypothesis identifies their summands for $i\ne1$,
including any such $i$ with $\pi(i)=1$. Cancelling those terms leaves
exactly the asserted identity of stable coefficients.

## Stable representatives

Suppose $\sigma^{G_J}_J(v)$ lies in the range of `stableCoefficient` for
$T$. In `lifted` take a preimage and use induction on tensors. On a pure
tensor $u\otimes [z]_T$, choose a stable representative $z$ in the common
fibre. After applying `stableCoefficient` and $L$, the result is the image
under the original `stableCoefficient` of $\iota(u)\otimes [z]_R$, where
$\iota$ is the inclusion given by `logs`. The range is closed under addition
and under multiplication by $k^{-1}$. This proves the implication used on
p. 317 when induction supplies the stable lift for a nonmaximal class.
