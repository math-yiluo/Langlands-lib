# Finite evaluations and a density on a parabolic component

James Arthur, *A stable trace formula III. Proof of the main theorems*,
`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`,
§5, Lemma 5.1, printed p. 63, reduces the local comparison to (5.2)
on p. 67 and (5.5) on p. 70. The passage to a finite Fourier series on the
torus is on pp. 67–69 and 71. `Torus.peak` is an internal construction for
the last step of both comparisons.

## The identity

`Torus.sum_eq_zero_of_integral` takes the equality
$$
  \sum_{i\in I} c_i f(a_i)=\int_T D(t) f(e(t))\,d\mu(t)
  \qquad(f\in P)
$$
and proves that the sum is zero for every $f\in P$ for which $D(f\circ e)$
is integrable. The indexing type $I$ is finite. In §5 one takes the
complexified component upstairs for $X$, the compact torus for $T$, a
parametrization of its real locus in $X$ for $e$, and the finite group
$W(\Omega_{L_v})$ for $W$. The points $a_i$ can be chosen lifts of the
finitely many classes contributing on the left. Their coefficients use
the same representatives, including the inverse central twist of (5.1),
p. 65. There is no unitarity requirement on $a_i$.

The measure is inner regular Haar measure. When the measure downstairs is
the pushforward of Haar measure, the density in the displayed identity
is just pulled back. Any constant in the measure convention multiplies
$D$. The argument keeps invariant tests, so it does not require a change
to the stabilizer weights of (5.3).

The family $P$ is closed under multiplication by the $W$-invariants of
a complex function algebra $B$ on $X$. In the Fourier description on p. 68,
$P$ consists of invariant finite Fourier series of the prescribed central
weight $X_v$, and $B$ consists of finite Fourier series of weight zero.
The hypotheses require a function $\chi$ whose translates $\chi(w x)$
and their pointwise inverses lie in $B$. Each $t\mapsto\chi(w e(t))$
must be a circle constant times a continuous nontrivial circle character
(`Torus.AffineCharacters`). In the lattice description this uses a nonzero
frequency in $\Lambda_v^0$, the kernel for the central weight. The constant
allows for the choice of origin. The analytic result works for any
connected locally compact group $T$ with these hypotheses.

## Why the sum vanishes

Put $z_i=\chi(a_i)$ and form the invariant multiplier
$$
 p(x)=1-\prod_{w\in W}\prod_{i\in I}
 \frac{(\chi(w x)-z_i)(\chi(w x)^{-1}-\overline{z_i})}{(1+|z_i|)^2}.
$$
The inverse variable makes this a Laurent expression. `peak_mem` uses the
algebra operations in $B$, and `peak_invariant` reindexes by right
multiplication. At $a_i$ the identity translate gives a zero factor, so
$p(a_i)=1$. On the unit circle `factor_on_circle` identifies each factor
with a normalized squared distance in $[0,1]$. Every zero of such a factor
lies in a single character level. By Steinhaus, a level of positive Haar
measure would make the character kernel open, hence the whole connected
group (`ae_character_ne`). Thus $|p(e(t))|<1$ almost everywhere.

Testing with $fp^n$ leaves every summand unchanged. The integrals tend
to zero by `integral_mul_pow_tendsto_zero`, with majorant $|D(f\circ e)|$.
This proves vanishing directly, without a decay estimate for Fourier
coefficients. It uses no induction hypothesis. The component description,
Paley–Wiener image, finite expansion of the trace and orbital integral
formula that supply this identity are separate representation-theoretic
inputs. This module proves the analytic comparison within Lemma 5.1.
