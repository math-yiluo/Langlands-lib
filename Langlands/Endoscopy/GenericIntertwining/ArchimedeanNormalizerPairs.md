# Compact normalizers and the Weyl action on parabolic pairs

The representative convention of AGIKMS §1.7 uses conjugation to
transport parabolic data and inverse conjugation to pull back inducing
data. This module derives the group action for compact representatives
from `ParabolicPair.compactConjugate` and `WeylLift.compact`.

Fix a real parabolic pair \(P\) with split part \(\mathfrak a\).
`SmoothModel.PairsOver P` consists of all parabolic pairs with this same
split subspace. Each retains its regular element, so two choices within
one chamber can still give different pairs.

The regular element determines the pair by `Grading.ofPair_pair`.
Consequently the identity and product laws for compact conjugation
follow from the corresponding adjoint identities. For
\(w\in N_K(\mathfrak a)\), the defining inclusions for both \(w\) and
\(w^{-1}\) show that the split subspace maps onto itself. This gives
`PairsOver.move` on the stated set and a homomorphism `PairsOver.action`
to its permutation group. The regular element \(H\) goes to
\(\operatorname{Ad}(w)H\).

The subgroup `compactLevi` is \(Z_K(\mathfrak a)\) inside the normalizer.
Normality follows from `ParabolicPair.conj_mem_leviSubgroup`. Every
regular element under consideration lies in \(\mathfrak a\), hence the
compact Levi fixes each pair. `PairsOver.weylAction` therefore descends
the action to \(N_K(\mathfrak a)/Z_K(\mathfrak a)\).

For a specified representative, `PairsOver.lift` has the transported
pair as target. `lift_rep` identifies its representative, `lift_split`
gives the inverse adjoint on the split part, and `lift_carries` gives
the radical and half-sum compatibilities via `WeylLift.carries_compact`.
The descent assertion concerns the action on pairs. The lift retains
the actual group element for the pullback on the zero Levi.
