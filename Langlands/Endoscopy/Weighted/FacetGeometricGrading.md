# The geometric cyclic grading of the common Lie grades

The module `Langlands.Endoscopy.Weighted.FacetGeometricGrading` defines the
geometric model of the residual cyclic gradings of the weighted facet model.
The model is a split reductive group over the residue field `k`, together with
an automorphism `θ` of finite order of its base change to the algebraic
closure `k̄`, whose graded Lie pieces are identified with the inertia-fixed
common grades. It also proves the periodicity of the grades and the
Frobenius-fixedness of the rational grades. It defines the
descent relation between a residual grading over `k` and a geometric model.
It states the existence of the model as the proposition
`GeometricGradingStatement`. The file does not prove that proposition.

## Source

The construction follows the tamely ramified case of the global Vinberg–Levy
description of Moy–Prasad quotients: J. Fintzen, *On the Moy–Prasad
filtration*, J. Eur. Math. Soc. 23 (2021), 4009–4063, Theorem 4.1.1 (p. 4048)
and its proof (pp. 4049–4050). There `G` splits over a tame extension `E` of
degree `e`, the depth is `r = d/M` with `0 ≤ d < M`, and there are a split
reductive group `𝒢` over `ℤ[1/e]` and an action `θ : μ_M → Aut 𝒢` such that the
reductive quotient `H` of Theorem 3.4.1 is isomorphic to the neutral fixed
component `𝒢^{θ,0}`, the Moy–Prasad quotient `V` is isomorphic to the graded
piece `Lie(𝒢)_{M−d}`, and the action of `H` on `V` is the adjoint action. On
geometric fibres this is the statement over `𝔽̄_q` used here.

## Periodicity

* `TameOperator.multiplier_add_intCast`, `TameOperator.onGrade_add_intCast`:
  the inertia multiplier `ζ_e^{num}` at a depth `s` and the semilinear action
  on a graded line depend only on `s` modulo `ℤ`. The proof writes
  `(s + n).num = s.num + n·s.den` and uses `ζ_e^e = 1` for the component of
  the tame roots of unity at `e = s.den`.
* `Facet.rootDepth_add_intCast`: `rootDepth v (d + n) a = rootDepth v d a + n`.
* `Facet.Transport.grade_add_intCast`: `t.grade v (d + n) = t.grade v d`. Both
  the vanishing conditions (which see only denominators) and the descent
  equations (which see the depths through the multiplier) are unchanged.
* `Facet.Transport.geometricGrade_add_intCast`: the same for the inertia-fixed
  grades.

## Inertia-fixed grades

`Facet.Transport.geometricGrade t v d` is the `k̄`-submodule of
`Residues R k = ToralPoint D k̄ × (R → k̄)` cut out by the vanishing
conditions of `Transport.grade` at depth `d` and by its descent equations for
those tame operators whose Galois part `τ.gamma` is trivial. These are the
coordinates of the Moy–Prasad quotient over the maximal unramified extension,
the quotients `V_{x,r}` over `𝔽̄_q` in Fintzen's theorem. The equations are
`k̄`-linear because `τ.gamma = 1`. `Facet.Transport.grade_le_geometricGrade`
gives the inclusion of the common grade `t.grade v d` (all tame operators) in
the inertia-fixed grade.

## Frobenius

* `arithmeticFrobenius k` is the arithmetic Frobenius `z ↦ z^q` of `k̄` over the
  finite field `k`. `frobeniusOperator k` is the tame operator with Galois part
  the arithmetic Frobenius and trivial inertia part.
* `Facet.Transport.frobenius t τ` is the semilinear action of a tame operator
  on all graded coordinates. The character coordinate `X` becomes
  `τ.gamma ∘ X ∘ (t.weight τ)⁻¹`. The root coordinate `z` becomes
  `b ↦ t.residue τ a · τ.gamma (z a)` with `a = (t.index τ)⁻¹ b`.
* `TameOperator.multiplier_eq_one_of_zeta`: with trivial inertia part the
  multiplier is `1` at every depth.
* `Facet.Transport.frobenius_eq_of_mem_grade`: every vector of `t.grade v d` is
  fixed by `t.frobenius τ` when `τ.zeta = 1`. The descent equations of the
  common grade for such `τ` are exactly the fixed-point equations.

## The geometric model

`SplitChart.autPoints` and `SplitChart.autLie` let an automorphism of the base
change `S.G_{k̄}` act on the geometric points `S.G(k̄)` and on the geometric Lie
algebra. They transport through the base-change identifications
`Lie.affineBaseChangeEquiv` and `Lie.kernelBaseChangeLinearEquiv`.

`Facet.GeometricGrading t v w` (for a finite residue field `k`) consists of:

* `S : SplitChart R k`, a split reductive group over `k` with split Lie
  coordinates (`Langlands.Endoscopy.Weighted.FacetSplitChart`). It is
  normalized by the words `w` (`norm`), its coordinates are `k`-rational
  (`rational`), and its split rank over `k̄` is at most the rank of `D.X`
  (`rank`).
* `m` with `m ≠ 0` in `k` (`unit`), a primitive `m`-th root of unity `ζ ∈ k̄`,
  and `θ ∈ Aut(S.G_{k̄})` with `θ^m = 1` (`order`). The action of the `m`-th
  roots of unity through `θ` is `GeometricGrading.action`, built with
  `FiniteOrderAction.rootsAction`.
* the full fixed group `C` of this action, smooth and affine over `k̄`, with its
  closed inclusion `j : C ⟶ S.G_{k̄}` (`fixed`, `closed`).
* `grade`: for `d * m = n`, the geometric Lie vector with coordinates `z` lies
  in the graded piece `GradedNilpotent.grade action (n mod m)` if and only if
  `z ∈ t.geometricGrade v d`.
* `support`: a nonzero inertia-fixed vector of depth `d` forces `d * m ∈ ℤ`.
  Every depth at which a grade is nonzero is therefore one of the indexed
  depths.
* `torus`: every integral direction `w : D.X →ₗ[ℤ] ℤ` invariant under the
  inertia weights gives a cocharacter `ν : 𝔾_m ⟶ C`. The coordinate vector
  `z` has `ν`-weight `n` exactly when its torus part vanishes for `n ≠ 0` and
  its root coordinates vanish off the roots `a` with `w(a) = n`. This is the
  geometric origin of the split torus condition `Residual.Grading.Split`:
  there the invariant directions come from cocharacters of a maximal split
  torus of the neutral fixed group over `k`, and weights `2` and `≥ 3` give
  `weightTwo` and `higher`.
* the Frobenius twist `φ = ϑ ∘ Ad(g)`, where `ϑ` (`twist`) is an automorphism of
  finite order of the based root datum, lifted to `S.G` by
  `SplitPinning.basedRootDatumAutLift`, and `g` is a point `conj` of `S.G(k̄)`.
  `frobeniusLie` says that `Lie(φ) ∘ Frob` acts on the coordinates through
  `t.frobenius (frobeniusOperator k)`. `frobeniusPoints` says that
  `φ ∘ Frob` conjugates `θ` to `θ^q`, with `q = Nat.card k`. These are the
  semilinear data along which the `k̄`-objects descend to the residual grading
  over `k`, whose Frobenius is the `φ`-twisted Frobenius of `S.G`.

`GeometricGrading.expand_mem_grade` composes `grade` with
`grade_le_geometricGrade`: a common grade at depth `d` lands in the graded
piece `d * m`. `GeometricGrading.twistPoints` is `φ` on geometric points.

### Indexing and sign

The model indexes the graded piece of `θ` by `n = d·m`. In Fintzen's
Theorem 4.1.1 the quotient of depth `r = d/M` is the piece `Lie(𝒢)_{M−d}`,
that is, of index `−d` modulo `M`. The `i`-th graded piece of an action is
the `(−i)`-th piece of the inverse action. So the piece of index `n` of the
model's `θ` is Fintzen's piece of index `M − n` for `θ_F = θ⁻¹`. This
convention agrees with `Residual.Grading`, where `μ_m` acts on the depth-`d`
grade through the weight `m·d`, as the tame operators act on a graded line by
`z ↦ ζ_e^{num} · γ(z)` (`TameOperator.onGrade`). This paragraph explains the
convention. The file states no theorem comparing it with Fintzen's grading.

### Fixed group

Fintzen's theorem identifies the reductive quotient with the neutral component
`𝒢^{θ,0}`. The model records the full fixed group `C` of the `μ_m`-action,
because `Residual.Grading` requires the full fixed group with its inclusion.
Comparing the component groups of the two fixed groups is not part of this
file.

## Descent

`Facet.Residual.Grading.Descends L Γ` says that a residual grading `L` over
`k` descends from the geometric model `Γ`. There are isomorphisms
`ψ : L.G_{k̄} ≅ S.G_{k̄}` and `ψ_C : L.C_{k̄} ≅ C` with `L.m = Γ.m`. The map
`Lie(ψ)` sends the image of each common grade vector `X ∈ t.grade v d`
under `L.lie d` to the coordinate vector `S.expand X`. `ψ` and `ψ_C` carry
`L.j` to `j`. On geometric points `ψ ∘ Frob_L = φ ∘ Frob ∘ ψ`.

## Existence statement

`Facet.GeometricGradingStatement` quantifies over both field universes. It
assumes a chart `C` normalized by words `w` that realizes the transport `t`,
a position `v` of `t` with `¬ p ∣ den v(a)` for every root `a` (`p` the
residual characteristic), `WaldspurgerGood N p` and `rank D.X ≤ N`. It
concludes that `Facet.GeometricGrading t v w` is nonempty. The intended proof
follows Fintzen's proof of Theorem 4.1.1. `S.G` is the split group of the
based root datum, `θ = ϑ ∘ Ad(λ(ζ))` with `ϑ` the pinned automorphism given by
the inertia weights and `λ` the cocharacter of `v`, and the graded pieces are
the eigenspaces of `Lie(θ)` on the torus and root lines. This file states
the proposition and does not prove it.
