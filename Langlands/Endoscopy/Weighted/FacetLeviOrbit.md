# Levi components of carrying points and the Levi orbit comparison

The module splits `Facet.CellOrbitComparisonStatement` (module
`FacetCellCovering`) into two parts:

- a result in one field, `Inherited.Parabolic.carries_levi`, which the module
  proves;
- a statement comparing two fields for points of the Levi,
  `Facet.LeviOrbitComparisonStatement`, which the module states and does not
  prove.

It then proves the reduction `cellOrbitComparison_of_leviOrbitComparison`:
`Facet.LeviOrbitComparisonStatement` implies `Facet.CellOrbitComparisonStatement`.
Both statements are about Waldspurger's proof of Lemma 3.11 in *Endoscopie et
changement de caractéristique : intégrales orbitales pondérées*, Ann. Inst.
Fourier 59 (2009), p. 1775, which compares fields with the map
\(n\mapsto n_F\) of §§3.8–3.9 (pp. 1772–1774).

## Setting

`J : Y.Parabolic T q` is a parabolic of the chart `Y.C`. It has a Levi chart
`J.L` with map `J.l : J.L.G ⟶ Y.C.G`, and a radical `J.U` whose rational points
map into \(G(F)\) by `J.unipotent`. For toral points \(w_1,w_2\), the predicate
`Y.C.Carries w₁ w₂ g` (module `FacetMotion`) says that \(g\in G(F)\) moves
\(w_1\) to \(w_2\). It has two parts:

- `height`: for every rational character \(\chi\), the valuation height of
  \(\chi\) at \(g\) is \((w_2-w_1)\) evaluated on the restriction of \(\chi\);
- `bounds`: for every \(d\), the adjoint action of \(g\) on the Lie algebra over
  the separable closure \(K\) of \(F\) sends a vector \(X\) into the filtration
  `splitBound w₂ d` exactly when \(X\) lies in `splitBound w₁ d`.

## The Levi component of a carrying point

`Inherited.Parabolic.carries_levi`: if \(l\,b\) carries \(w_1\) to \(w_2\),
with \(l\) a rational point of the Levi `J.L.G` and \(b\) one of the radical
`J.U`, then \(l\) alone carries \(w_1\) to \(w_2\). This is the argument of
`Inherited.Parabolic.projects` (module `FacetProjectionProof`), run with two
toral points instead of one.

`exists_cocharacter` gives a cocharacter \(\nu\). The image of `J.l` is the
centralizer of \(\nu\), and the radical lies in the unipotent subgroup of
\(\nu\). Let \(\pi_n\) be the weight projections `weightPart K ν n` of the Lie
algebra over \(K\), with \(n\) running over a finite set of weights. They
satisfy:

- \(\sum_n \pi_n = 1\) (`sum_weightPart`);
- every \(\pi_n\) commutes with \(\mathrm{Ad}(z)\) for \(z\) in the Levi
  (`weightPart_mul_adjoint_of_mem_centralizer`);
- \(\pi_n\,\mathrm{Ad}(c)\,\pi_n=\pi_n\) for \(c\) in the radical
  (`weightPart_mul_adjoint_mul_of_mem_unipotent`).

So \(\sum_n \pi_n\,\mathrm{Ad}(l\,b)\,\pi_n=\mathrm{Ad}(l)\)
(`sum_mul_mul_right_eq`). In the same way,
\(\sum_n \pi_n\,\mathrm{Ad}(b^{-1}l^{-1})\,\pi_n=\mathrm{Ad}(l^{-1})\)
(`sum_mul_mul_left_eq`).

Every filtration `splitBound z d` is preserved by every \(\pi_n\)
(`splitBound_weightPart`). It contains zero (`Chart.splitBound_zero`) and is
closed under addition (`Chart.splitBound_add`). The module's helper
`sum_mul_mul_apply_mem_of` (the version of `sum_mul_mul_apply_mem` with two
properties) then gives:

- \(\mathrm{Ad}(l)\) sends `splitBound w₁ d` into `splitBound w₂ d`, because
  \(\mathrm{Ad}(l\,b)\) does;
- \(\mathrm{Ad}(l^{-1})\) sends `splitBound w₂ d` into `splitBound w₁ d`,
  because \((l\,b)^{-1}=b^{-1}l^{-1}\) carries \(w_2\) to \(w_1\)
  (`Carries.symm`).

Since \(\mathrm{Ad}(l^{-1})\,\mathrm{Ad}(l)=1\), these two inclusions give the
`bounds` part for \(l\). For the `height` part, the valuation height is
additive (`valuationHeight_mul`) and vanishes on the radical
(`valuationHeight_unipotent`). So the heights at \(l\,b\) and at \(l\) agree.

## The Levi orbit comparison

`Facet.LeviOrbitComparisonStatement` takes two nonarchimedean local fields
\(F\) and \(F'\) with frames over the same finite field \(k\). It takes the
hypotheses of `Facet.CellOrbitComparisonStatement` on the transport `t`: the
bound `WaldspurgerGood N (ringChar k)`, the rank bound, `t.Invariant e` and
`t.Position v₀`. Then for inherited charts `Y` over \(F\) and `Y'` over \(F'\),
parabolics `J : Y.Parabolic T q` and `J' : Y'.Parabolic T q` with the same
data, and toral points \(w_1,w_2\) with `t.Position w₁` and `t.Position w₂`,
it asserts:

> some rational point of the Levi `J.L.G` carries \(w_1\) to \(w_2\) in `Y.C`
> if and only if some rational point of the Levi `J'.L.G` carries \(w_1\) to
> \(w_2\) in `Y'.C`.

The statement isolates the following step of Waldspurger's argument, applied
to the Levi.

1. Bruhat–Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41
   (1972), Prop. 7.4.8, p. 172, applied to the Levi: two points of the
   apartment of a maximal split torus that are conjugate under the rational
   points are conjugate under the normalizer of the torus. So whether a Levi
   point carries \(w_1\) to \(w_2\) depends only on how the normalizer of the
   torus in the Levi acts on the apartment.
2. Waldspurger, Prop. 3.8 (pp. 1772–1773): the injective homomorphism
   \(N_d/T_{d,+}\to N_{d,F}/R_{d,c,+}\) is bijective.
3. Waldspurger, §3.9 (pp. 1773–1774): this identifies the normalizer quotients
   for all fields of the family with one group that does not depend on the
   field. The map \(n\mapsto n_F\) is compatible with the actions on the
   apartment \(V_d\).

Hence the normalizers in the two fields move \(w_1\) to the same points.

## Reduction to the Levi comparison

`cellOrbitComparison_of_leviOrbitComparison` proves
`Facet.CellOrbitComparisonStatement` from `Facet.LeviOrbitComparisonStatement`,
with the same universe parameters. Take cell targets \(c_1,c_2\). Apply the
Levi comparison to their targets, which are positions of `t` by
`CellTarget.position`. Suppose \(l\,b\) carries \(c_1\)'s target to \(c_2\)'s
target in one field. Then by `carries_levi`, \(l\) does. The comparison gives
a Levi point \(l'\) in the other field that does the same, and \(l'\cdot 1\) is
a point of the parabolic. The realizations of the targets are not used.
