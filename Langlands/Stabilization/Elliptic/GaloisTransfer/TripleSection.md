# A section of the elliptic triples and the regular coefficient

This module shows that equivalence of elliptic triples
(`GaloisEllipticTriple.Equivalent`, Kottwitz (1984), §7) is an equivalence
relation, chooses one representative in each class, and derives
[`RegularCoefficientStatement`](RegularCoefficient.md) from the agreement of the
relative Tamagawa factors of the quasi-split inner form `S.J` and of `G`.

## Main results

- `equivalent_refl`, `equivalent_symm`, `equivalent_trans`, and the setoid
  `tripleSetoid`.
- `tripleSection`: given coordinates for every triple, the representatives
  `Quotient.out` of the classes form a `TripleSection`;
  `nonempty_tripleSection` takes the coordinates from `triple_coefficient` in
  [`CentreModels`](CentreModels.md), for a dual model of some connected reductive
  group with L-group `L`.
- `regularCoefficient_of_groupTau`: if `groupTau b = groupTau S.a` for every
  `S : RegularSetting F G` and every maximal torus `b` of `S.J`, then
  `RegularCoefficientStatement` holds.
- `regularCoefficient_of_regularInnerForm`:
  `RegularInnerFormStatement → RegularCoefficientStatement`, since that equality
  is the second component of the first clause for `S` in
  [`RegularInnerFormStatement`](../RegularInnerForm.md).

## Proofs

A triple `A` is equivalent to `B` when there are an isomorphism `e : A.H ≅ B.H` and
a matrix `x` that realizes it (`GaloisEllipticTriple.Realizes`). Here `x` is an
isomorphism of the endoscopic data: it lies in `L.dual`, conjugates `A.D.group`
onto `B.D.group`, and carries `A.D.s` to `B.D.s` up to the centre. Moreover, for
every maximal torus `b` of `A.H` there are a torus `c` of `B.H` and an isomorphism
`f : b.torus ≅ c.torus` compatible with `e`, and some `y ∈ B.D.dual` with which
`x` carries the dual torus embedding at `b`, pulled back along `f`, to that at `c`.

**Reflexivity** uses `e = 𝟙`, `x = 1`, `c = b`, `f = 𝟙` and `y = 1`, with
`DualRealization.dualPullback_id`.

**Transitivity.** For `(e, x)` from `A` to `B` and `(e', x')` from `B` to `C`, take
`e ≪≫ e'` and `x' x`. The centre factors multiply, because `x'` commutes with the
centre of `L` (`commute_of_mem_center`). At a torus `b`, compose the tori and
isomorphisms given by the two realizations and take
`y'' = y' · (x' y x'⁻¹)`. This lies in `C.D.dual` because conjugation by `x'`
carries `B.D.dual` into `C.D.dual` (`conj_mem_dual_iff`). Pullback along a
composite is the composite of pullbacks (`DualRealization.dualPullback_comp`), and the two
conjugation identities combine into the third.

**Symmetry.** Take `e.symm` and `x⁻¹`. The datum conditions invert directly: the
centre factor `z` becomes `z⁻¹`, because `x` commutes with `z`. For the tori, the
realization is needed at one torus only: `DualRealization.torusRealization_of_comparison`
extends a single comparison to all maximal tori of the connected reductive group
`B.H`. Choose a maximal torus `a'` of `A.H` (`nonempty_choice`), and let `c`, `f`
and `y` be given by the realization at `a'`. Then the torus `c` of `B.H`, the
isomorphism `f.symm`, and the matrix `(y x)⁻¹` satisfy the hypotheses of that
theorem for `e.symm` and `x⁻¹`. The compatibility of `f.symm` with `e.symm` comes
from that of `f` with `e`. The coset condition holds because `(y x)⁻¹ x` is the
conjugate of `y⁻¹ ∈ B.D.dual` by `x⁻¹`. The conjugation identity is the inverse of
the one at `a'`, after `DualRealization.dualPullback_comp` and `DualRealization.dualPullback_id`.
The dual groups of
the L-groups `A.galoisL` and `B.galoisL` are `A.D.dual` and `B.D.dual`
(`dual_eq`).

**The section.** For `A`, the representative of its class is equivalent to `A` by
`Quotient.mk_out` and symmetry. If `A` is equivalent to the representative
`q.out` of a class `q`, then `q = ⟦q.out⟧ = ⟦A⟧` (`Quotient.out_eq`,
`Quotient.sound`), so the representative is unique.

**The coefficient.** Given a dual model `M` of `S.J` with L-group `L`, the group
`S.J` is connected reductive because it is quasi-split, and it has a maximal torus
`a_J` (`nonempty_choice`). `triple_coefficient M _ a_J` gives the coordinates, the
factors `groupTau a_J` and `groupTau b`, their positivity, and the value formula,
for every triple, all coordinates and every maximal torus `b` of `A.H`. The
hypothesis `groupTau a_J = groupTau S.a` replaces `a_J` by `S.a`, and
`nonempty_tripleSection` gives the section.
