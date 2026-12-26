# Compact subgroups of a stabilizer at unit discriminant

Let $A$ be a `LocalLevi.ToralModel`, and let $x$ be in the Lie lattice of
its Levi, with discriminant of order zero. Suppose that over a local field
extension $E/F$ the given torus splits and a conjugate of $x_E$ has that
torus as its full schematic centralizer. The field inclusion is continuous
and respects the valuations. Then `LocalLevi.ToralModel.compact_le` proves
`RationalLie.IntegralCompactSubgroups` for $A$'s Levi model at $x$.
This means that every compact subgroup of the rational stabilizer of $x$
lies inside the integral points of that model over $F$.

This is the compact subgroup bound used when evaluating the single
integral orbit in Halleck-Dubé, Lemma 16.17(1), pp. 155–156. It accounts
for the maximal compact normalization of the stabilizer measure. The
argument assumes a diagonalization over $E$ and places no unramifiedness
condition on the extension.

1. `SplitToralTarget.compact_le_integral` handles a vector whose centralizer
   is the split torus itself. The inverse image of a compact stabilizer
   subgroup is compact because the torus inclusion gives a closed embedding
   on points. The torus model is reductive. Its integral points are maximal
   compact and commute with that inverse image. The lemma
   `le_integralPoints_of_isCompact_of_commute` gives containment, which
   passes through the morphism of integral models.
2. `ToralModel.improve_levi` uses `ToralModel.improve` from
   `SplitToralTransport` to reach the same diagonal target by an integral
   element. The closed inclusion into the ambient model stays closed after
   extension, so integrality holds in the Levi itself.
3. `RationalLie.extend_action` identifies the extended adjoint action on the
   dual-number kernel. In `RationalLie.compact_le_of_toral`, extend a compact
   stabilizer subgroup continuously and conjugate by the integral element.
   Step 1 puts the image in the upper integral group. Undo the integral
   conjugation and apply `mem_integralPoints_rationalExtend_iff` using
   $F\cap\mathcal O_E=\mathcal O_F$. This descends containment to $F$.
