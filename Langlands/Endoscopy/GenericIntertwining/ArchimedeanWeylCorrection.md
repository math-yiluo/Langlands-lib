# Obtaining the reflection correction of a Weyl representative

This is a criterion for using the special-group integral on a stable
pair of parabolics in AGIKMS (arXiv:2410.13504v3, §§1.2–1.3 and 1.7).
Write $i$ for the inclusion of the special group and $u$ for a
special-group Weyl representative. Let $\tau$ be conjugation by the
chosen reflection $\epsilon$. `Realized.inc_correction` computes

$$
i(u^{-1}\tau(u))=i(u)^{-1}\epsilon i(u)\epsilon.
$$

Each of the following constructions produces `WeylReflection` using
`selfOuter` on the two pairs. In each case the work is to show that
$m=u^{-1}\tau(u)$ belongs to the source zero Levi.

* `Realized.reflectionOfCompact` assumes $u$ compact and that on the
  source split part $\operatorname{Ad}(i(u))$ intertwines the actions
  of the two reflections. The displayed product then fixes this part
  pointwise and lies in the compact subgroup. It belongs to the ambient
  zero Levi, whose preimage is the special zero Levi.
* `Realized.reflectionOfLevi` assumes $u$ compact and that the pullback
  of the target reflection belongs to the enlarged source Levi. After
  multiplying by the source reflection the product belongs to the
  special Levi by the two-coset description. Compactness puts it in the
  zero Levi. Both compact criteria allow a nontrivial action on the
  split part, as in a split residual plane.
* `Realized.reflectionOfFixed` assumes that $u$ carries the source split
  part to the target one and that the reflection fixes both pointwise.
  Thus the reflection belongs to both ambient zero Levis. Conjugation
  carries the target zero Levi back into the source one, so their product
  lies there as well. This proof allows noncompact representatives.

Finally, for any `WeylReflection`, the identity $\tau(m)=m^{-1}$
gives `WeylReflection.pull_epsilon`, namely
$i(u)^{-1}\epsilon i(u)=\epsilon i(m^{-1})$. This explains the order
of the coefficient actions in `WeylReflection.transfer`.
