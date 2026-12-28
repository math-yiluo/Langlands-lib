# Invertible pro-order

`Langlands.Compact.InvertibleProOrder k P` means that for every continuous
surjective homomorphism from `P` to a finite discrete group `Q`, the image
of `Nat.card Q` in `k` is a unit. The field and the group have independent
universes. The predicate makes sense without a profiniteness assumption.
For a compact topological group, `isUnit_card_of_surjective` allows any target
universe and any discrete target. Indeed the quotient by the open kernel has
finite index and is isomorphic to that target. Thus restricting the targets in
the definition to the universe of `P` loses no finite quotients.

This is the finite-quotient interpretation of the hypothesis on the compact
open subgroup in G. Henniart and M.-F. Vignéras, *Representations of a
reductive p-adic group in characteristic distinct from p*, arXiv:2010.06462v3,
§3.1, p. 7, opening paragraph, and §3.3, p. 8, last paragraph, introducing
its canonical projector. The registered source is `henniart-vigneras-2010-06462-v3`,
PDF SHA-256 `053dbcb326e41488e7951f789a1c02e4da1247c64d0264888d48c913b007938f`.
The following tests and permanence properties are elementary deductions.

* For a finite discrete group the test is precisely invertibility of its own
  order (`isUnit_card`, `of_isUnit_card`), by the identity quotient and
  divisibility. In characteristic zero `of_charZero` gives the condition on
  every group since a finite group has positive order.
* `iff_openNormal` tests the indices of all open normal subgroups of a compact
  topological group. These are orders of finite discrete quotients, and every
  finite continuous quotient has this form by the first isomorphism theorem.
  `isUnit_card_quotient` gives the test for a specified normal subgroup.
* An open subgroup is clopen, so it contains an open normal subgroup by
  compactness. The former index divides the latter. This proves `isUnit_index`
  and `iff_open`. By orbit-stabilizer, `isUnit_card_orbit` then applies to
  any point with open stabilizer.
* Composing surjections proves `of_surjective`, in particular
  `of_continuousMulEquiv` and `quotient`. For `subgroup`, let `H` be any
  subgroup of a Hausdorff profinite group `P`. An open subgroup `U` of `H`
  contains `H ∩ N` for some open normal `N` of `P`, by the induced topology
  and the open normal neighborhood basis. Then `[H : U]` divides `[H : H ∩ N]`,
  which divides `[P : N]` by normality. This proves the condition even if `H`
  is not closed. For closed `H`, the group is itself profinite.
* For `of_extension`, take a compact normal subgroup `K` of a compact
  topological group `P` with the condition on both `K` and `P/K`. For every
  open normal `N` in `P`, the index `[P : N]` factors as `[K : N ∩ K]` times
  `[P/K : NK/K]`. The first subgroup is open by restriction and the second
  by openness of the quotient map. Both factors are units. In particular this
  covers extensions of profinite groups with closed kernel.
