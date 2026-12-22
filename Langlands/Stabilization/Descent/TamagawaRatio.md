# The parameter-to-orbit ratio

`Langlands.Stabilization.Descent.TamagawaRatioStatement` gives the calculation of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.7.10 (p. 900) and VII.7.15 (p. 915), with the hypotheses below. Fix the
local class and let $D$ index the chosen representatives in $\dot D_F[d_V]$.
For every $d\in D$ the conclusion is

$$
\frac{|P_0|}{|D|}= C(\tilde G)^{-1}\tau(G_{\eta[d]})
 [I_{\eta[d]}(F):G_{\eta[d]}(F)]^{-1}
 [I_{\eta[d]}(F_V):G_{\eta[d]}(F_V)]
 \operatorname{covol}(\mathcal A_{G_{\eta[d]},\mathbb Z})^{-1}.
$$

## Hypotheses and notation

* The hypotheses through `τ ≠ 0` are those of `TamagawaIndexStatement`
  (VII.7.14, pp. 910–915). In particular `R` is a torus resolution over the
  number field, `R.d` is the degree-one cokernel order, `τ` denotes $\tau(G)$,
  and `r` restricts invariant characters to the connected group. The factor
  $x$ is the order of its kernel divided by the index of its image. `C` is
  `Tamagawa.descentConstant` of VII.5.8 with the split determinant, the
  ambient lattice `LG` and the two component orders. `LH` is the lattice for
  $\bar G^\star$ in the same measured real space.
* The hypotheses on `f`, `g`, `K`, the measures `m` and `ν`, the map `π`
  and the orders of `P` and `Y` are the integral subgroup, fibre and volume
  hypotheses of `TamagawaVolumeStatement` (VII.7.12, pp. 904–907). Here `P`
  represents $P_0$, `Ω` represents $U$, `S` indexes the places of $V$,
  and `Q v` is the local component group $(I^\star/\bar G^\star)(F_v)$.
  The total mass equation uses the same `R.d` and `τ` as the first calculation.
* The rational group `I₀` has normal subgroup `H` and auxiliary subgroup
  `L₀` representing $\bar G^\star(F)$ and $\Xi_{I^\star}$. On the local
  group `J` the map `c` takes values in the full product of `Q v`.
  Its kernel represents $\bar G^\star(F_V)$. The fundamental domain,
  translation and mass assumptions on `X`, `μ₀`, `q`, `t`, `κ` and `vH`
  are those of `TamagawaComparisonStatement` (VII.7.13, pp. 907–910), with
  the same $x$ and $\tau(I^\star)$ as above. Surjectivity of `c` is unnecessary.
* The equivalence `Ω ≃ D` supplies the identification of VII.7.5. In
  particular `D` is nonempty. For each `d`, `e d` and `eV d` identify the
  rational and local groups and carry the respective subgroups to `H' d`
  and `K' d`. The lattice identification `eL d` respects the embeddings in
  the common real space, and `τ' d` equals $\tau(\bar G^\star)$. These are
  the consequences of VII.7.3(1) used on p. 915.

The calculation is conditional on these inputs. In particular it does not
construct the pairings, exponential presentation or relative index of
VII.7.14, realize the measured groups from the resolution, or prove the
geometric identifications of the representatives.

## Normalization of the constant

Write $q=\prod_{v\in V}|Q_v|$, $h=[I^\star(F):\bar G^\star(F)]$,
$j=[I^\star(F_V):\bar G^\star(F_V)]$ and $v=\operatorname{covol}(L_H)$.
The three lemmas on pp. 904, 908 and 910 give respectively

$$
\frac{|P_0|}{|U|}=\frac{\tau(I^\star)}{\tau(G)}d(I^\star,G)q,\qquad
\tau(I^\star)=\tau(\bar G^\star)x h^{-1}j q^{-1},\qquad
d(I^\star,G)=x^{-1}\tau(G)C(\tilde G)^{-1}v^{-1}.
$$

Thus the factors $x$, $\tau(G)$ and $q$ cancel and the exponent of $C$ stays
$-1$. The displayed intermediate identity in VII.7.15 on p. 915 prints $C$
with exponent $+1$. We follow Proposition VII.7.10 and Corollary VII.7.16,
which both print the inverse. This also gives precisely the cancellation
with the factor $C$ of VII.5.9(2) described in VII.8.1 on p. 916.
