# Equivariance of leading terms under the full fixer

`Langlands.Endoscopy.Weighted.Facet.originEquivariant` proves
[`OriginEquivariantStatement`](FacetOriginReduction.md). Write $K=F^{\rm sep}$,
$p=\operatorname{char} k$, $H=\texttt{C.point}\ h$, and $\ell(X)=\texttt{f.leading}\ v\ d\ X$.
For a point $g$ of the full fixer, suppose $X$ and $Y=g\cdot X$ lie in
`f.lattice v d` and both leading terms belong to `t.grade v d`. Then
\[
 S.\mathrm{expand}(\ell(Y)) =
 \operatorname{Ad}(\texttt{M.fixerReduction}\ h\ \texttt{hle}\ g)
    \bigl(S.\mathrm{expand}(\ell(X))\bigr).
\]
The [origin model](FacetOriginModel.md) $M$, the shift condition `C.Shift v h`
and the inclusion `hle` of the full fixer in `M.integral h` are hypotheses.

## Coordinates at the origin

For a rational number $q$ with denominator prime to $p$, write $\varpi^q$
for `B.power q`. Suppose first that $d$ has this property. Extend $X$ to
$X_K$ and form
\[
 U(X)=(\varpi^d)^{-1}\operatorname{Ad}(H)X_K.
\]
The lemma `reduces_leading` shows that `C.expand.symm` of $U(X)$ has integral
coordinates with residues $\ell(X)$. Indeed, `f.spec` expresses $X_K$ in the
chart and [`Chart.adjoint_point_expand`](FacetRadicalProof.md) computes the
action of $H$ there.

* The toral component is fixed by $H$. Each coefficient $x$ of that
  component lies in the piece at depth $d$. By `TameGrading.reduce_eq`,
  $x/\varpi^d$ is integral and its residue is the image of the graded
  reduction under `B.residue.symm` followed by `fixedFieldResidueInclusion`.
  The map `B.integerResidue` takes the residue in the frame coordinates,
  undoing these two identifications. This proves `reduces_scaled`.
* For a root $a$, put $s=v(\alpha_a)$. The shift condition gives both the
  prime-to-$p$ denominator of $s$ and the multiplier $\varpi^s$ on the root
  line. The original coefficient $x$ lies in the piece at depth $d-s$.
  This depth also has denominator prime to $p$ by `not_dvd_den_add` applied
  to $d$ and $-s$. By [`TameFrame.power_add`](FacetFixedGradeProof.md),
  $\varpi^d=\varpi^s\varpi^{d-s}$. Cancelling the nonzero $\varpi^s$ gives
  $(\varpi^d)^{-1}(\varpi^s x)=x/\varpi^{d-s}$. Thus `reduces_shifted`
  follows from `reduces_scaled` at the root depth.

## Reduction of the action

Let $g_K$ denote the geometric point of $g$. By `hle`, the section
corresponding to $H g_K H^{-1}$ belongs to `M.model.integralPoints`.
The lemma `exists_fixer_section` takes its inverse image under the injective
integral point map, using the same inverse on the range as `M.pointReduction`.
Consequently its reduction, transported by `M.special`, is precisely
`M.fixerReduction h hle g`.

The adjoint action is linear and multiplicative. Cancelling $H^{-1}H$ and
using `Chart.extend_smul` yields
\[
 \operatorname{Ad}(H g_K H^{-1})U(X)
 = (\varpi^d)^{-1}\operatorname{Ad}(H)\operatorname{Ad}(g_K)X_K = U(Y).
\]
Now `M.adjoint` applies to this integral section and $U(X)$, with the two
coordinate reductions given by `reduces_leading` for $X$ and $Y$.

## Depths outside the tame value group

If $p$ divides the denominator of $d$, it divides the denominator of every
$d-v(\alpha_a)$ as well. Otherwise adding back $v(\alpha_a)$ would give $d$
with denominator prime to $p$. The first two conditions of `Transport.grade`
therefore force all toral and root coordinates to vanish (`grade_eq_zero`).
Both leading terms are zero, and the claimed equality follows by linearity.

## Source and scope

Waldspurger, *Endoscopie et changement de caractéristique*, §2.3, pp. 19–20,
defines the maps $\pi_v$ and $\pi_{v,r}$ before Lemmas 2.3.1 and 2.3.2
(`waldspurger-endoscopie-changement-caracteristique-preprint`, SHA-256
`17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`).
Here $H$ plays the role of $t_{F,v}^{-1}$ in those maps, as seen from the
root depth $d-v(\alpha_a)$. The proof establishes compatibility of the two
maps with the adjoint action on the supplied data. Waldspurger uses tame
depths for the Lie reduction. The zero case above accounts for all remaining
rational depths in the Lean statement. The image and quotient identifications
of the two lemmas are separate assertions.
