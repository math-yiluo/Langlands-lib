# Proof of the relative invariance of the square root density

`raoCovariance` proves
[`RaoCovarianceStatement`](RaoCovariance.md). Let $F$ be a
nonarchimedean local field, $dx$ an additive Haar measure on $F^\alpha$
for a finite index set $\alpha$, $O\subseteq F^\alpha$ open, $P$ a
polynomial with $P(x_0)\neq 0$ for some $x_0\in O$, and
$\xi:F^\alpha\to Y$ a measurable map to a topological twisted space of a
locally compact group $M$ with closed subgroup $Q$. Put
$$
 d(x)=1_O(x)\sqrt{|P(x)|_F},\qquad \nu=d(x)\,dx
$$
(`raoDensity`), with $|\cdot|_F$ the residue-normalized absolute value.
Under `RaoLinearAction`, the measure $\nu$ is sigma finite, finite on
compact sets, nonzero and concentrated on $O$, and $\xi_*\nu$ satisfies
`OrbitCovariance`. The proof follows the outline on the
[statement page](RaoCovariance.md).

## Auxiliary results

In the namespace `RaoCovariance`:

- `sqrtAbs P x` is $\sqrt{|P(x)|_F}$, so $d=1_O\cdot\sqrt{|P|_F}$
  (`raoDensity_eq`, `raoDensity_of_mem`, `raoDensity_of_notMem`).
- `continuous_sqrtAbs`: $x\mapsto\sqrt{|P(x)|_F}$ is continuous, since
  evaluation of a polynomial is continuous (`MvPolynomial.continuous_eval`)
  and so is the absolute value
  (`Langlands.Plancherel.continuous_residueNormalizedAbsoluteValue`).
- `raoDensity_ne_top`: $d$ takes finite values.
  `mem_of_raoDensity_ne_zero`: $d(x)\neq 0$ implies $x\in O$.
- `map_withDensity_comp`: for a measurable map $e$ and a measurable
  density $f$ on a measurable space,
  $e_*\big((f\circ e)\,\mu\big)=f\,e_*\mu$. Both sides give
  $\int_{e^{-1}S}f(e(x))\,d\mu(x)=\int_S f\,d(e_*\mu)$ on a measurable set
  $S$ (`setLIntegral_map`).

The proof gives $F$ its Borel $\sigma$-algebra, as the statement does.
$F$ is second countable (`GeneralLocalField.secondCountableTopology`),
so continuous maps on $F^\alpha$ are measurable and $d$ is measurable.

## Measure-theoretic properties

- *Concentration on $O$.* Almost everywhere for $\nu$ is almost everywhere
  for $dx$ on $\{d\neq 0\}$ (`ae_withDensity_iff`), and $\{d\neq0\}\subseteq O$.
- *Sigma finiteness.* $dx$ is sigma finite and $d$ is finite everywhere
  (`SigmaFinite.withDensity_of_ne_top'`).
- *Finiteness on compact sets.* $d\le\sqrt{|P|_F}$, so
  $\nu\le\sqrt{|P(x)|_F}\,dx$ (`withDensity_mono`). The latter measure is
  locally finite because its density is continuous
  (`IsLocallyFiniteMeasure.withDensity_ofReal`), hence finite on compact
  sets.
- *Nonvanishing.* If $\nu=0$, then $d=0$ almost everywhere for $dx$
  (`withDensity_eq_zero_iff`). But $U=O\cap\{P\neq0\}$ is open, contains
  $x_0$, and $d>0$ on $U$. Haar measure is positive on nonempty open sets,
  so $dx(U)>0$, a contradiction.

## Covariance

Fix $q\in Q$ and take $b$, $T$ and $W$ from `RaoLinearAction`. Write
$\Delta=\Delta_Q(q)$ (`Measure.modularCharacter`) and
$a=|\det T|_F$, taken as Mathlib's modulus
`distribHaarChar F (LinearEquiv.det T)`. The modulus equals the
residue-normalized absolute value of $\det T$ by
`Langlands.HarmonicAnalysis.haarAbsoluteValueComparison` and
`LinearHaarScaling.Internal.absE_units`. The hypothesis of
`RaoLinearAction` then reads $|\det W|_F=\Delta a$, and $a\neq 0$.

1. *The density.* For $x\in O$ also $Tx\in O$, because $T(O)=O$. Taking
   determinants in $W^tb(Tx)W=b(x)$ (`Matrix.det_mul`,
   `Matrix.det_transpose`) gives
   $P(x)=(\det W)^2P(Tx)$, hence
   $\sqrt{|P(x)|_F}=|\det W|_F\sqrt{|P(Tx)|_F}$. For $x\notin O$ also
   $Tx\notin O$: if $Tx\in O=T(O)$, then $Tx=Ty$ with $y\in O$, and $x=y$
   by injectivity. So both sides vanish, and for all $x$
   $$
   d(x)=\Delta a\,d(Tx).
   $$
2. *The pushforward by $T$.* $T$ is continuous
   (`LinearMap.continuous_on_pi`), hence measurable. By step 1,
   `withDensity_smul` and `map_withDensity_comp`,
   $T_*\nu=\Delta a\,T_*\big((d\circ T)\,dx\big)=\Delta a\,d\,(T_*dx)$.
   By `Langlands.HarmonicAnalysis.map_linearEquiv_addHaar`,
   $T_*dx=a^{-1}dx$, so $T_*\nu=\Delta a\cdot a^{-1}\,\nu$.
3. *The pushforward to $Y$.* Conjugation $y\mapsto q^{-1}yq$ is continuous
   on the topological twisted space, hence measurable. On $O$, which
   carries $\nu$, it satisfies $q^{-1}\xi(x)q=\xi(Tx)$. Hence
   (`Measure.map_map`, `Measure.map_congr`, `Measure.map_smul`)
   $$
   (q^{-1}\cdot q)_*\xi_*\nu=(\xi\circ T)_*\nu=\xi_*T_*\nu
   =\Delta a\,a^{-1}\,\xi_*\nu=\Delta\,\xi_*\nu,
   $$
   which is `OrbitCovariance` at $q$.

The empty index set needs no separate treatment: $F^\alpha$ is then a
point, and the same argument applies.
