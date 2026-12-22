# Matching for a finite family of source components

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.11 and I.2.3–8 motivate the sum over real source components with a single target datum. The support condition is useful when transposing as in I.5.7. Here the components are arbitrary `ArchOrbital` spaces with matching equations to a common target and the sum is taken in fixed measure coordinates.

`common A M` consists of target indices at which every component equation is defined. `matching A m M` extends the finitely supported coefficient vectors along the injections into the disjoint union and adds them. At a tagged point all terms from other components vanish, which gives `coeff_apply`. The linear combination formula for a vector extended along an injection gives `row`, the sum of the corresponding component rows. Thus sums of matching tests are matching tests. Given determination on the common indices, `unique_transfer` applies descent to the quotient. `determines` supplies this hypothesis if one determining component uses only common indices.

For given continuous component maps, `transfer` composes them with the continuous component projections and adds the results. `transfer_inject` recovers each input map by extension by zero, and `isTransfer` uses the row formula to prove the matching equations for this continuous sum.

`indices` combines the source filters by taking the supremum of their images under the injections. A set belongs to this filter precisely when its preimage in each component belongs to the corresponding filter. For `rows_near`, intersect the finitely many eventual bounds on the component supports in the target filter, then apply `coeff_apply`. This gives the corresponding bound on the combined support.
