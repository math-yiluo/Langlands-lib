# From a local lattice to a Schwartz function

Arthur, *A stable trace formula III. Proof of the main theorems*, §4,
proof of Lemma 4.3(a), pp. 55–58, and its stable counterpart, pp. 59–60.
On p. 56 one factor has a discrete height variable. The remaining factors
supply smooth compactly supported data. The following estimates justify
the smoothing step when a term of the height expansion is expressed as a
sum of translates of a Schwartz function.

Let $L$ be a discrete $\mathbb Z$-submodule of a finite dimensional real
normed space $E$. `Rapid a` says that for every natural number $k$,
$|a_i|(1+\|i\|)^k$ is bounded on $L$. Finite support suffices, and addition
and finite linear combinations preserve the condition. For any continuous
linear $P:E\to V$ and Schwartz function $g:V\to\mathbb C$,
`Rapid.smooth` produces a Schwartz function whose value at $x$ is
$$
 \sum_{i\in L} a_i g(x-Pi).
$$
The map $P$ need not be injective. `schwartz_translates` also applies to
arbitrary translation vectors $z_i$ with all absolute moments finite.

## Estimates

Choose $n$ larger than the rank of $L$. Away from zero, the bound of
order $k+n$ gives $|a_i|(1+\|i\|)^k\le C\|i\|^{-n}$. The majorant is
summable by `ZLattice.summable_norm_pow_inv`. This proves `Rapid.moments`.
Since $1+\|Pi\|\le(1+\|P\|)(1+\|i\|)$, the moments at the images are
also finite.

For a derivative of order $r$, use
$\|x\|\le(1+\|z_i\|)(1+\|x-z_i\|)$. A Schwartz bound on the derivative
of $g$ then gives
$$
 \|x\|^k\|D^r(a_i g(\cdot-z_i))(x)\|
 \le C_{k,r}|a_i|(1+\|z_i\|)^k.
$$
At $k=0$ the summable uniform bounds give smoothness and termwise
differentiation by `contDiff_tsum` and `iteratedFDeriv_tsum_apply`.
The general bounds give all Schwartz estimates by the triangle inequality.

The formula expressing the height integral in this form and rapid decay
of the local coefficients are separate inputs. In particular the argument
does not establish an estimate for local endoscopic weighted characters.
