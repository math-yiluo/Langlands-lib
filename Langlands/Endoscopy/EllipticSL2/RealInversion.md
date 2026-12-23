# Recovering the two real rational orbital integrals

Fix a real nonsquare $d$, write $z=x+b\eta$ with $\eta^2=d$ and $b\ne 0$, and let $u$ be any non-norm. For nonzero $a,t\in\mathbb R$ let $T$ be `realTransfer a μ dt t`, with the group and torus Haar measures $\mu,dt$. Write $\kappa$ for the norm character. Define
$$
 C(z)=\kappa(t)\,\kappa(a)\,i\,2\sqrt{-d}\, b.
$$
The normalization is the explicit real form of `baseFactor` times $\kappa(t)$ in `RealNormalizedTransfer`. The orbit difference and the two normalizations are discussed in Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, §2.2, pp. 52–53, (2.5.1), pp. 58–59, and Example 3.37, pp. 74–75. The prescription and image results are derived from these formulas.

For any compatible pair of quotient measures, `realTransfer_eq_difference` gives $Tf(z)=C(z)(O_0(f)-O_1(f))$, where the first representative is `embed d z` and the second is its dilation by $u$. To prove this, first choose compatible measures over the entire regular locus. Each of the two integrals there and its counterpart in the given pair equal the corresponding group integral divided by the torus mass. By `realTransfer_eq_pairing`, the difference also equals the geometric sum weighted by the real Tate pairing for any embedding of the quadratic algebra into $\mathbb C$. This uses `Geometric.realTateIntegral_eq` and `real_baseFactor`.

`AllRealTransfers` imposes ordinary transfer, transfer on the root cover and transfer with every auxiliary datum satisfying the character and parameter identities. It quantifies over all non-norm representatives and all compatible regular families. Each identity holds for $g=Tf$ by `RealNormalizedTransfer`. Conversely, the ordinary identity for a family with $u=-1$ gives $g=Tf$. This proves `allRealTransfers_iff`.

For a reference group test $f_0$, put $S=SO_z(f_0)$, the geometric stable integral with the given quotient measures. `PrescribesRealOrbits` imposes
$$
 O_0(f)=\tfrac12(S+g(z)/C(z)),\qquad O_1(f)=\tfrac12(S-g(z)/C(z))
$$
for all regular points, algebraic closures, non-norm representatives and compatible quotient measures. The coefficient is nonzero since the real lambda constant squares to $-1$ and $b\ne 0$. The two-character calculation `Geometric.orbitFromTransfer_iff` therefore recovers the transfer identity from the prescription, giving `PrescribesRealOrbits.transfers`. When `SameRealRegularIntegrals μ f f₀` holds, the same calculation in reverse gives the converse in `prescribesRealOrbits_iff`.

Finally `exists_prescribesRealOrbits_iff` proves that a single smooth compactly supported $f$ with all the prescribed values and unchanged regular stable integrals exists exactly when $g$ is invariant under inversion. This follows from the preceding equivalences and `exists_realTransfer_fixed_regular_iff`. The stable integral constraint includes the split regular orbits. The prescription divides by $C(z)$ only on the regular locus.
