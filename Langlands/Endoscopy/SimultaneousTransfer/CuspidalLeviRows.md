# Cuspidal solutions for a representative Levi

Fix `L : Z.LeviRows d A p M`. Its source equivalence identifies the
prescribed subspace at $p$ with the invariant cuspidal subspace for `M`.
Its map `orbit` sends the elliptic list of `M` onto the pair coordinates
labelled by $p$. The comparisons below use the individual row equations,
so the domain can be smaller than the full source of `M`.

`FixedDomain` asks that every invariant cuspidal class admit elliptic
solutions. `StableDomain` asks that the cuspidal classes admitting such
solutions remain in that domain under the group `L.W`. By
`domains_of_cuspidal`, existence for all cuspidal classes implies both.
The two conditions enter different parts of the argument.

* For `detect_generic`, assume `FixedDomain`, stable local constancy and
  elliptic inversion for `M`. Choose solutions for the invariant class.
  `solves_fixed` uses the full comparison on receiving rows and invariance
  to carry them to solutions in the pair coordinates. If zero solves the
  generic lower equations, uniqueness on dense open subsets makes each
  aligned solution zero. Invertibility of the alignments then gives zero
  in every elliptic coordinate of `M`. The lemma
  `Diagram.EllipticInversion.eq_of_onClass` compares two cuspidal classes
  by applying the inversion formula to their difference. Here it shows
  that the original class is zero.
* For `lift_fixed`, assume `StableDomain`, elliptic inversion and local
  comparison for `M`. Expand a fixed stable cuspidal family along `orbit`
  using the inverse alignments. Cuspidal gluing realizes the expanded
  tuple by a cuspidal class. For each group translate, domain stability
  supplies solutions, so the separating rows of `L.permute` suffice to
  compare them with the original solutions. The pair automorphisms fix
  the given coordinates. Thus all row functionals are unchanged, and
  inversion proves invariance of the source class. `solves_fixed` and
  surjectivity of `orbit` now give **full** lower solutions on the fiber.

This isolates the cuspidal part of the proper Levi comparison in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.11(i)–I.4.12, pp. 95–97. It gives conditional detection and
lifting without constructing total transfer maps on proper Levis.
