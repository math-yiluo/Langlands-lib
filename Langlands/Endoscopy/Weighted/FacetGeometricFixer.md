# The full fixer and the fixed group of a geometric grading

The module `Langlands.Endoscopy.Weighted.FacetGeometricFixer` states the
reduction of the full fixer of a chart through the fixed group `Γ.C` of a
standard geometric grading, `Facet.GeometricFixerReductionStatement`, and
proves that it implies `Facet.GeometricReductionStatement` of the module
`FacetTameDescentModel` (theorem `Facet.geometricReduction_of_fixer`). The
module does not prove `GeometricFixerReductionStatement`.

## Mathematical origin

In Waldspurger, *Endoscopie et changement de caractéristique*, §2.7.1, the
full fixer of a point `v` of the apartment reduces onto the rational points of
the residual group `G_{d,v}` over the residue field `k`. Over the algebraic
closure `k̄`, `G_{d,v}` is the fixed group of the automorphism `θ` of the split
group (§2.2), and its `k`-structure is given by the Frobenius twist of §2.6.
The rational points of `G_{d,v}` are therefore the `k̄`-points of the fixed
group that are fixed by the twisted Frobenius `φ ∘ Frob`, and the reduction
can be stated directly on `k̄`-points of the fixed group, without choosing a
form over `k`. `GeometricFixerReductionStatement` is this form of §2.7.1.
`GeometricReductionStatement` asks for the reduction onto a residual group
`M` whose grading `L` descends the geometric grading; the theorem
`geometricReduction_of_fixer` transports the reduction to `M` along the
descent data.

## The statement

`GeometricFixerReductionStatement.{i,x,y,r,u}` has the hypotheses of
`GeometricReductionStatement`: a based datum `D`, sets of indices `W` and `R`,
a finite residue field `k` of a nonarchimedean local field `F` with tame frame
and grading, a chart `C : Chart R P`, words `w : Words W`, a transport
`t : Transport R k` and a toral point `v`, with `WaldspurgerGood N (ringChar k)`,
`Module.finrank ℤ D.X ≤ N`, `C.NormalizedBy w`, `C.Realizes t`,
`t.Position v`, and root values `v (D.datum.root a)` of denominator prime to
the residue characteristic for all `a : R`. For coordinates `f : C.Coordinates`
and every standard geometric grading `Γ : GeometricGrading t v w` it asserts
a monoid homomorphism

`ρ : C.fixer v →* Lie.AffinePoints Γ.C (AlgebraicClosure k)`

such that

- the range of `ρ` is exactly the set of points `c` with `Γ.TwistFixed c`;
- the kernel of `ρ`, as a set of rational points of `C.G`, is open in the
  topology `rationalPointTopology F C.G.X` (a local instance of the module);
- for each depth `d`, each `g` in the full fixer and lattice elements `X`,
  `Y` with `Y = g • X` whose leading terms lie in the common grade
  `t.grade v d`, the expansion of the leading term of `Y` in the split group
  is the adjoint action of `Γ.fixedPoint (ρ g)` on the expansion of the
  leading term of `X`.

Two definitions in the namespace `GeometricGrading` enter the statement.
`Γ.fixedPoint` maps a `k̄`-point of `Γ.C` to the corresponding geometric point
of the split group `Γ.S.G`: compose with the inclusion `Γ.j` and identify
`k̄`-points of the base change with geometric points
(`Lie.affineBaseChangeEquiv`). `Γ.TwistFixed c` says that
`Γ.twistPoints (Frob • Γ.fixedPoint c) = Γ.fixedPoint c`, where `Frob` is the
arithmetic Frobenius of `k̄` over `k`.

## Proof of `geometricReduction_of_fixer`

Given the reduction `ρ` through `Γ.C` and a grading `L` of a residual group `M`
that descends `Γ`, the descent `L.Descends Γ` provides isomorphisms
`ψ : (L.G)_k̄ ≅ (Γ.S.G)_k̄` and `ψC : (L.C)_k̄ ≅ Γ.C`, compatible with the
inclusions `L.j` and `Γ.j` (`hj`), with the Lie algebra maps of the common
grades (`hlie`), and carrying the Frobenius of `L.G` to the twisted Frobenius
(`hfrob`). The proof is
`Chart.Coordinates.nonempty_reduction_of_fixer`, in these steps.

1. *Descent map.* `GeometricFixer.descentMap L Γ ψC` sends a rational point of
   `L.C` to its geometric point, through the base change identification and
   then `ψC`. It is injective (`descentMap_injective`), since extension of
   scalars from `k` to `k̄` is injective on points of an affine scheme
   (`GaloisPoint.extend_injective`).
2. *Its range.* `GeometricFixer.mem_range_descentMap_iff`: a point `c` of
   `Γ.C(k̄)` is in the range of the descent map if and only if
   `Γ.TwistFixed c`. Rational points are fixed by the Frobenius
   (`frobenius_extendPoint`), and `hfrob` with `hj` turns this into the twisted
   Frobenius condition (`pointTransfer_comp_j`). Conversely, transport `c`
   back to a geometric point `z` of `L.C`; by `hfrob` and the injectivity of
   the transport `pointTransfer`, the point `z ≫ L.j` is Frobenius fixed;
   since `L.j` represents a subgroup functor, composition with `L.j` is
   injective on points (`comp_j_injective`), so `z` is Frobenius fixed; and a
   Frobenius-fixed `k̄`-point of an affine `k`-scheme is rational
   (`exists_extendPoint_of_frobenius`: its coordinates satisfy `a ^ q = a`, so
   they lie in `k`, by `FiniteFieldTorsorPoint.mem_range_algebraMap_of_pow_card_eq`).
3. *The reduction.* The range of `ρ` lies in the range of the descent map, so
   `red = L.groupEquiv⁻¹ ∘ (descentMap)⁻¹ ∘ ρ` is a homomorphism from the full
   fixer to `M.H`, with `descentMap (L.groupEquiv (red g)) = ρ g`. It is onto
   because the range of `ρ` is all of the twisted-Frobenius-fixed points; its
   kernel is the kernel of `ρ`, hence open.
4. *Equivariance.* `GeometricFixer.lieTransfer ψ` maps the rational Lie algebra
   of `L.G` into the geometric Lie algebra of `Γ.S.G` (extend scalars, then
   apply the tangent map of `ψ`). It is injective (`lieTransfer_injective`),
   it sends `L.lie d X` to `Γ.S.expand X` (`lieTransfer_lie`, from `hlie`),
   and it carries the adjoint action of a rational point `g` of `L.G` to the
   adjoint action of the transported point (`lieTransfer_smul`, by naturality
   of the adjoint representation under base change and under `ψ`). By
   injectivity of `L.lie d` and of `lieTransfer ψ`, the equivariance clause
   of the reduction becomes the third clause of the statement.

The theorem `geometricReduction_of_fixer` applies
`nonempty_reduction_of_fixer` to the homomorphism given by
`GeometricFixerReductionStatement`.

## Auxiliary declarations

The namespace `GeometricFixer` contains the point maps used above:
`pointComp` (composition with a homomorphism of group schemes on affine
points), `comp_hom_inv` and `comp_inv_hom` (for an isomorphism),
`extendPoint` (a rational point as a geometric point, with
`extendPoint_injective` and `extendPoint_map`), `frobenius_comp`,
`frobenius_extendPoint` and `exists_extendPoint_of_frobenius` (the Frobenius
on geometric points), and `pointTransfer` (geometric points of `L.G`
transported along `ψ` to geometric points of `Γ.S.G`, injective by
`pointTransfer_injective`).
