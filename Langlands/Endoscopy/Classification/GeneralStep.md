# From isolated and induced rows to all local relations

`GeneralStepStatement` is a conditional implication for the same nonarchimedean `LocalSystem` throughout. The example is the [sum of the two planes](MixedPlane.md) in standard degree four. Its two nontrivial $\mathrm{SL}_2$ actions exclude both special ranges.

## Construction before unitarity

`MixedInput` has access to the smaller packet relations, the restricted comparison, and the tempered and co-tempered relations at the given index. At a remaining parameter write $x=G.\mathrm{key}(\psi)$. `MixedRow` splits according to `DistinctGood`, a criterion on the specified block decomposition.

* If the bad half is empty and the good labels are distinct, the spectral input is an [isolation](ProvisionalPacket.md). Its normalized function $F$ uses the component quotient and the Arthur shift. Its packet must match the table by an equivalence of occurrences preserving both labels and characters. The motivating identities are Arthur, §7.4, (7.4.16), p. 424 and Mok, §8.4, (8.4.10), p. 241. The passage to full component data remains an input.
* Otherwise [pair removal](PairRemoval.md) must be available. For each resulting one-factor proper presentation, given the residual relations, the construction requires a normalized parabolic model, a finite [component action](ComponentInduction.md) with unmarked splittings on the inducing classes, and agreement of the table with the packet from each marking. The proposed function $F$ is the normalized trace of the action. The residual standard degree drops by twice the dimension of the removed block. The block need not be conjugate self-dual. The models are motivated by Arthur, Prop. 2.4.3, pp. 102–105 and Mok, Prop. 3.4.4, pp. 74–76.

The construction uses admissible classes. It imposes neither multiplicity one nor nonemptiness of every character fibre. `Assigned` and the analogous requirement for markings specify how the single table is to be filled. They give no trace comparison with transfer or intertwining operators.

## Tests and consequences

`MixedTests` uses the normalization of AGIKMS §§1.5–1.6 and 1.10, pp. 19–22 and 29–33. The principal extended character must equal $F(0,h)$ for each matching connected test. At each full representative $s$, on its allowed component, the sum of the ordered endoscopic values for a matching finite tensor sum must equal $F(s,f)$. Both factor packets, the twists and the embedding come from the table's `choice` at this very representative. This includes the single tensor and the empty sum. The assertion for arbitrary finite sums is an explicit additional hypothesis.

For each self-dual presentation, including the whole group, require `Descent` and unmarked `Lists`. In particular the operator on a repeated residual class must give the specified residual scalars for all its occurrences. For each word $z$ and supported test at $s=s_z+s_\psi$, require some matching finite sum whose value is the normalized intertwining trace `R.value`. For an even orthogonal target require positive degree, regular Haar measure, determinant zero on the central vector and vanishing of both proposed values and intertwining traces on the opposite component. The intertwining support can be written with $s_z$ because $s_\psi$ has determinant zero.

For a table packet realizing $F$ the conclusions are ECR1, ECR2, the full ALIR, and the determinant twist on models and occurrences in the even case. Any packet realizing another function passing the same tests for the same data agrees up to a label- and character-preserving equivalence. This is independence for those data. It does not identify arbitrary changes of embeddings or normalizations.

## Induction

`LocalSystem.General` gives the exact `Steps.general` field at one index. A second implication only needs `SmallerPackets` and the three earlier comparisons in `MixedInput`. It gives `AllParameters`, the even action on the mixed rows and normalized induction on the mixed rows outside `DistinctGood`. The specialization to the mixed plane uses the original tempered stage. Finally the induction applies with `Claims.OtherSteps` for any replacement of the `temperedMembers` predicate, leaving all distributional predicates unchanged. This allows a component criterion for tempered membership. The late and final inputs enter through the other steps only.

The concrete block catalog, proper models and actions, isolated counts, assignment, transfer identities, vanishing and operator descent are outstanding inputs. In particular, occurrences and comparison functions for ordered factors must be provided coherently even if one factor has the same degree. The implication supplies no global comparison or auxiliary calculation for constructing those inputs.
