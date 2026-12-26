# Repeated cycle models for a fixed signed class: proof

`Langlands.Endoscopy.Tempered.signedCycleModels` proves
[`SignedCycleModelsStatement`](SignedCycleModelsStatement.md), the reduction
to one representative per cycle for the fixed inducing classes of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§1.7, §1.10 and Appendix D.2. The chart comes from
[`blockRegrouping`](BlockRegroupingProof.md). The representation-theoretic
part uses only irreducibility, admissibility and the detection of
irreducible factors in a finite external tensor product.

Write $p(j,k)$ for `C.pos` at $(j,k)$, $c_{jk}$ for `C.change`, $t_j$ for
`C.sign`, $h_{jk}:d_{p(j,k)}=n_j$ for the width equalities and $h_*x$ for
transport of a group element along an equality of widths. For
$e\in\mathbb Z/2$, $T^e$ is the identity if $e=0$ and $T$ otherwise
(`flipBy`).

## The chart and its data

Apply `blockRegrouping` to $d$, $\sigma$ and $\epsilon$. It supplies the
cycle coordinates $C$, the widths $n_j$ with the equalities $h_{jk}$,
$c_{j0}=0$ and $t_j=\sum_k\epsilon_{p(j,k)}$, the rotation of positions
under $\sigma$ and the width-weighted parity. Its group part, applied to the
continuous involutions $T_r$, supplies the chart
$\beta(a)_{jk}=T_{n_j}^{c_{jk}}((h_{jk})_*a_{p(j,k)})$, the formula
$\beta(Sa)_{jk}=\beta(a)_{j,k+1}$ for $k<m_j$ and
$\beta(Sa)_{j,m_j}=T_{n_j}^{t_j}(\beta(a)_{j,0})$, the identity of product
Haar measures and the character-preserving axes. These conclusions are
returned unchanged.

The rotation $\theta_j$ is the private `rotate`: reindex the cycle by
`finRotate` with `FiniteTensor.reindexGroup` and then apply $u_j$ at the last
output, where $u_j$ is the identity if $t_j=0$ and $T_{n_j}$ otherwise. It is
a group isomorphism because each step is. Its value at the last output is
$T_{n_j}^{t_j}(a(\operatorname{finRotate}(m_j))) = T_{n_j}^{t_j}(a_0)$ and
elsewhere $a(\operatorname{finRotate}(k))=a_{k+1}$, which is the stated
formula for $\theta_j$ and, with the rotation formula of the chart, gives
$\beta(Sa)_j=\theta_j(\beta(a)_j)$.

The private `coord` inverts one coordinate of the chart. For $h:r=s$ and
$e\in\mathbb Z/2$, eliminating $h$ defines it as the identity if $e=0$ and
$T_r^{-1}$ otherwise, so that $\operatorname{coord}(h,e)(T_s^e(h_*a))=a$
(`coord_apply`). Put $\kappa_j=\operatorname{coord}(h_{j0},c_{j0})$. Since
$c_{j0}=0$, transport of $\kappa_j(x)$ along $h_{j0}$ is $x$ (`coord_zero`).

For subgroups $N_r$ with characters preserved by $T_r$, each coordinate
$T^{c_{jk}}_{n_j}((h_{jk})_*a_{p(j,k)})$ of an element $a$ of the subgroup
product lies in $N_{n_j}$, because `PreservesCharacter` gives
$T_r^{-1}(N_r)=N_r$ (`flip_mem`). Hence $\beta(a)_j$ lies in the cycle
subgroup, whose membership is coordinatewise.

## Regrouping the representation

Let $Q_{jk}=\rho_{p(j,k)}\circ\operatorname{coord}(h_{jk},c_{jk})$, a
representation of $H_{n_j}$, and $P_j=\bigotimes_k Q_{jk}$. The tensor
regrouping `FiniteTensor.regroupEquiv` along $p$ intertwines
$\bigotimes_i\rho_i$ at $x$ with
$\bigotimes_j\bigotimes_k\rho_{p(j,k)}$ at the regrouped tuple
$x_{p(j,k)}$. By `coord_apply` this tuple is
$\operatorname{coord}(h_{jk},c_{jk})(\beta(x)_{jk})$, so the same linear
equivalence intertwines $(\bigotimes_i\rho_i)\circ\alpha$ with
$(\bigotimes_jP_j)\circ\beta\alpha$ (`regroup`). Composed with the given
equivalence this gives $f:\pi\simeq(\bigotimes_jP_j)\circ\beta\alpha$.

Pullback along a continuous group isomorphism preserves admissibility
(`isAdmissible_comp_continuousMulEquiv`) and along a surjection preserves
irreducibility (`Induction.isIrreducible_comp_of_surjective`), so every
$Q_{jk}$ is admissible and irreducible. Schur's lemma for admissible
irreducibles, `admissibleSchur_scalarEndomorphism`, gives the scalar
endomorphisms needed by `FiniteTensor.isIrreducible_external`, so each
$P_j$ is irreducible.

## An extension on each cycle

Put $b=\beta\alpha$, so $b(sz)_j=\theta_j(b(z)_j)$ by the transport
hypothesis on $\alpha$ and the action formula of $\beta$. The private
`fixedFactors` proves that a fixed class of an external product of
irreducible factors extends to each factor; this is the argument behind the
first conclusion of `MixedLeviCycleStatement`. The equivalence
$\pi\circ s^{-1}\simeq\pi$ is a linear isomorphism $A$ with
$A\,\pi(z)=\pi(sz)\,A$. Conjugating $A$ by $f$ gives an equivalence of
$\bigotimes_jP_j$ with $\bigotimes_jP'_j$, where $P'_j=P_j\circ\theta_j$,
because $\bigotimes_jP'_j$ at $b(z)$ equals $\bigotimes_jP_j$ at $b(sz)$ and
$b$ is surjective. The factors $P'_j$ are irreducible, so
`FiniteTensor.isSubquotient_factor_of_external` makes $P'_j$ a subquotient
of $P_j$, and `CuspidalInductionJacquetConstituent.nonempty_equiv_of_isSubquotient`
turns this into an equivalence $P_j\simeq P_j\circ\theta_j$, that is, an
`Extension` of $P_j$ for $\theta_j$.

## Repetition within a cycle

Fix a cycle and write $m=m_j$, $R_k=Q_{jk}$, $u=u_j$; let $\delta_k$ be $u$
for $k=m$ and the identity otherwise. In `arrows`, compose the inverse of
the tensor reindexing `FiniteTensor.reindexEquiv` along `finRotate` with
the extension. Since $\operatorname{rotate}(u)$ undoes the reindexing up to
$\delta$, the result is an equivalence
$\bigotimes_kR_{k+1}\simeq\bigotimes_kR_k\circ\delta_k$ (indices modulo
$m+1$). Detection of irreducible factors as above gives
$R_{k+1}\simeq R_k\circ\delta_k$ for every $k$.

In `repeated`, the untwisted arrows $k<m$ give $R_{k+1}\simeq R_k$, and
induction on $k$ (`Fin.induction`) gives $R_k\simeq R_0$ for all $k$.
`FiniteTensorFiltration.externalCongr` turns these into
$\bigotimes_kR_k\simeq\bigotimes_kR_0$. The last arrow is
$R_0\simeq R_m\circ u$; following it by $R_m\simeq R_0$, which also
intertwines after pullback by $u$, gives $R_0\simeq R_0\circ u$, an
extension of $R_0$ for $u$. A one-slot cycle is the case $m=0$, where the
last arrow starts and ends at slot zero.

## Assembly

The representative $\tau_j=\rho_{p(j,0)}\circ\kappa_j$ is $Q_{j0}$. Applying
`repeated` to each cycle gives $P_j\simeq\bigotimes_k\tau_j$ and an
extension of $\tau_j$ for $u_j$, which is the twist
`if C.sign j = 0 then MulEquiv.refl _ else (T (n j)).toMulEquiv` of the
statement. `FiniteTensorFiltration.externalCongr` across the cycles,
composed with $f$, gives $\pi\simeq(\bigotimes_j\bigotimes_k\tau_j)\circ\beta\alpha$.
The representative is admissible and irreducible as a $Q_{jk}$, and its
repeated product is admissible by `FiniteTensor.isAdmissible_external` and
irreducible by `FiniteTensor.isIrreducible_external` with Schur's lemma.

Finally, $c_{j0}=0$ makes $\kappa_j$ the identity once the width equality
$h_{j0}$ is eliminated. After this substitution the character functional
spaces of $\tau_j$ and $\rho_{p(j,0)}$ coincide for every family of
subgroups and characters, which proves the equality of their
`Module.finrank` (`coord_rank`).
