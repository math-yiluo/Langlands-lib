# Proof of the spectral projection comparison

`Langlands.Stabilization.Conventions.projectedHeight` proves
`ProjectedHeightStatement`. See `ProjectedHeight.md` for the conventions
and sources. Use $R=\delta^*$ on rational characters, $T$ on the real
dual, inclusion $i$ and projection $q$ as there.

1. `pullback_eq` realizes any functional $L$ as an adelic logarithm using
   `positiveCentreLogEquiv`. The logarithm transformation law of the
   datum and `characterLog_map` give $(TL)(\chi)=L(R\chi)$. By
   `rationalCharacterLattice` the integral character group is free.
   Composing the coordinates in a basis with $\mathbb Z\to\mathbb R$
   gives enough real functionals to distinguish characters (`dual_detects`).
   Thus $T^n=1$ implies $R^n=1$ for the same positive period.
2. `cycle_fixed` shifts the indices in the sum over one period to show
   it is fixed. `cycle_eval` computes the image of this sum under any
   invariant additive map as $n$ times the image of the initial term.
   Apply this to $s=\sum_{j=0}^{n-1}T^jL$. Since $s$ is fixed it lies
   in the image of $i$, so $s=iqs=n\,iqL$. Evaluation at an invariant
   character gives $n(iqL)(\chi)=nL(\chi)$, and $n$ cancels in the reals.
3. For the converse in `project_iff`, evaluate $iY$ and $iqL$ on
   $\sum_{j=0}^{n-1}R^j\chi$ for arbitrary $\chi$. This character is
   invariant, and both functionals are fixed. Cancelling $n$ now gives
   equality on all characters. Applying $q$ yields $Y=qL$.
4. Unfolding `Datum.height` and using additivity of `characterLog`
   (`characterLog_mul`) writes `B.height m` as $q(H_M(ma))$. The clause
   of `leviHeight` identifying `mwLeviLog δ x χ` with
   `characterLog k M x χ` for invariant $\chi$, applied at $x=ma$, turns
   the first equivalence into the second.
   `IsIwasawaCompact.realCharacterDualMap_height_eq` shows that the
   parabolic height of the factorized point, mapped to $D$ by $r$, is
   $H_M(ma)$, so its projection is again `B.height m`. At the identity
   automorphism `characterRestrict_id` makes every character invariant,
   so the first equivalence gives $i(\texttt{B.height}(m))=H_M(ma)$ on
   all characters; for $a=1$ this is $H_M(m)$.
5. `Datum.theta_lift` gives the inclusion of the lifted points in the
   fixed subgroup under the preservation hypothesis. Conversely a fixed
   central point has fixed logarithm by `Datum.log_θ`, so its logarithm
   lies in the range of $i$. Use `Datum.log_lift` and injectivity of
   `positiveCentreLogEquiv` to recover the point itself.
