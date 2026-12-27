# Signed regular slices from a covered fiber of traces

Work over a complete nonarchimedean local field $F$ of characteristic zero with a finite normed extension $E/F$ and an involutive $F$-automorphism $\sigma$. The group $H$ embeds onto the full fixed group of the signed twist, and $i$ identifies $T$ with all skew matrices of size $n+1$. The action is conjugation, $i(z)$ is the opposite unit shift and $e$ is a local exponential chart centered at the identity. Take a character germ $\Gamma$ with `SignedGermData` for the given Haar measure and distinguished index $r_0$.

`SignedPowerSlicesStatement` represents each regular distribution by an orbit term $N_r$ at $x_r$, with $x_{r_0}=z$ and distinct orbits. For each $t\in F^\times$ one can conjugate $x_r$ to $t^{-2}x_r$. The statement supplies nonzero $u_j\in E$, natural numbers $k_j\le n$ with $\sum_j2k_j=\Gamma.\mathrm{dim}$, and continuous linear maps $C_y:F^m\to T$ varying continuously in $y$, given by
$$
 i(C_y b)=\sum_j b_j\cdot(u_j i(y)^{k_j}).
$$
Near each $x_r$ these maps are injective with image the Lie centralizer of $y$. For any additive Haar measure on $F^m$, the regular stabilizers have positive masses $c_r$ in these coordinates, in the sense of `OrbitTerm.FrameMass`.

Consider a nonempty separated finite row $A$ whose orbits cover exactly a fiber of
$$
 \chi_j(y)=\operatorname{Tr}_{E/F}\operatorname{tr}(u_j i(y)^{k_j+1}).
$$
At each row point $X_l$, assume $C_{X_l}$ is injective with image the Lie centralizer. Then positive stabilizer masses $a_l$ exist for the same coordinate measure. For $s\in F^\times$ with $\lVert s\rVert<1$, suppose that whenever $x_r$ belongs to the closure of the union of the orbits of $s^{2d} X_l$ for $d\ge 0$, the weight satisfies
$$
 w_l=\Delta_r a_l/c_r.
$$
Then $\chi$ is continuous and invariant, and `OrbitRow.RegularSlices` holds with coefficients $\Delta$ for the row reweighted by $w$. This includes the eventual exclusion of other row terms in each isolating patch.

The construction combines the signed nilpotence-index and degree calculations with `Tempered.TracePowerFrameStatement`, `Tempered.StabilizerFrameStatement` and `Tempered.TracePowerSlicesStatement`. The result leaves fiber coverage, the row centralizer condition and the displayed incidence relation for any prescribed weights as explicit inputs. It does not identify the masses with self-dual or transfer normalizations.
