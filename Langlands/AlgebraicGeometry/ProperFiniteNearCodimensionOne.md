# Finiteness near points of codimension at most one

`ProperFiniteNearCodimensionOneStatement` asserts that a proper morphism
`f : X ⟶ Y` of schemes is finite over an affine neighbourhood of `y : Y`
if the local ring at `y` is Noetherian of Krull dimension at most one and
the residue field extensions at the generic points of `X` are finite.
This is the finite-extension case of condition (1) of
[Stacks Project, Lemma 33.17.2 (0AB7)](https://stacks.math.columbia.edu/tag/0AB7),
with the neighbourhood chosen inside the affine basis.

The proof pulls back `f` to the spectrum of the local ring at `y` and
works on an affine chart `Spec B` over this local base. The maps from the
stalk base change are flat preimmersions, so they induce isomorphisms on
stalks and residue fields. Flatness also sends generic points of the
chart to generic points of `X`. Thus the finite residue field hypothesis
holds at each minimal prime `P` of `B`. If its contraction is `p`, the
fraction field of `B/P` is finite over that of `A/p`, where `A` is the
local ring at `y`. Krull–Akizuki gives finitely many primes over the
closed point in each quotient. Since `B` is Noetherian, there are
finitely many minimal primes and hence finitely many points in the
closed fibre of the chart. The fibre is Jacobson by local finite type
over a field, so its finite underlying space is discrete. This proves
quasi-finiteness in the original fibre, using the stalk isomorphisms to
transport the result.

Finally `exists_isFinite_morphismRestrict_of_quasiFiniteAt_fibre`
spreads finiteness to an affine neighbourhood by properness. The
quasi-finiteness step gives the conclusion of
[Stacks Project, Lemma 33.17.1 (0AB6)](https://stacks.math.columbia.edu/tag/0AB6)
under condition (1), using
[Lemma 10.119.10 (031F)](https://stacks.math.columbia.edu/tag/031F)
in its Library form
`Ideal.isMaximal_and_finite_primesOver_and_module_finite_quotient`.

The retained source `stacks-schematic-locus-in-codimension-one`
(SHA-256 `45c360da0d8cfd2cef9e4c8f1bfd82c8820ba50813ffcb9a9c73e6667a733694`)
contains `0AB7.html`, `0AB6.html`, and `031F.html`.
