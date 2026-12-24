# A central pair acting on archimedean matching rows

The formulas follow from the relative factor and regular transfer of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.2–4, pp. 29–35, in the archimedean charts of `ArchCentralTranslation`. Write $b$ for the factor without discriminants. Use $P_z f(x)=f(zx)$.

For central points $z$ on the source and $w$ on the auxiliary group, `Central.Compatible N b z w a` asks that $w$ send strong rows to strong rows, that $p\mapsto zp$ identify the matching loci, and that $b(w\delta,zp)=a b(\delta,p)$ on matching pairs. The unit $a$ may be nontrivial. `exists_compatible` derives the last condition for some $a$ from invariance of the ratio of two factors under simultaneous translation. A single pair computes $a$ by `scalar_eq`. If there is no pair at all, the existence proof uses $1$.

The row and pair maps are `Compatible.row` and `Compatible.pair`. The factor identity extends by zero. Centrality intertwines twisted conjugation, so `Compatible.translateReps` maps each source transversal to one for the new row. Coverage uses inverse translation and uniqueness uses left cancellation. Both discriminants remain unchanged. Thus `rawFactor_pull` and `transferSum_pull` give

$$
  \operatorname{transferSum}_{w\delta,zR}(f)
  = a\operatorname{transferSum}_{\delta,R}(P_z f)
$$

when the source measures are aligned. In particular this works on an empty row. Together with `Central.raw_stable_pull` this compares raw matching for fixed tests evaluated at translated points to matching after pulling back both tests. The multiplier is retained.

For the normalized version `Compatible.row_pull`, assume `FactorLaw` and `CompatibleMeasures` as well. Replace the representatives at the translated index by the translated representatives, using `row_independent`. The comparison `row_transferSum` inserts the same twist determinant and target discriminant on both sides. This proves the same formula for normalized rows with any given system of representatives. No assertion of triviality of $a$ on a split centre is made.
