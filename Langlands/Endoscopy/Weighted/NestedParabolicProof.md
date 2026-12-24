# Nested rational parabolics of inherited data

The module `Langlands.Endoscopy.Weighted.NestedParabolicProof` proves
`Langlands.Endoscopy.Weighted.Facet.NestedParabolicStatement` (module
`Langlands.Endoscopy.Weighted.LeadingFaceProjection`) as the theorem
`Langlands.Endoscopy.Weighted.Facet.nestedParabolic`.

## Statement

Let `Y : Inherited t S W v₀ e P` be inherited data over a nonarchimedean local field `F`, and
let `J₁ : Y.Parabolic T₁ q₁` and `J₂ : Y.Parabolic T₂ q₂` be rational parabolics of `Y` with
parabolic roots `q₁ ⊆ q₂`. Suppose the inner product on `V` is invariant (`t.Invariant e`).
Then

1. the rational points of the parabolic `J₁.Q.P` lie, inside `Y.C.G(F)`, in those of `J₂.Q.P`;
2. for every `g ∈ Y.C.G(F)`, the height vector `J₂.heightVector g` is the orthogonal projection
   of `J₁.heightVector g` onto the flat `t.flat e T₂`.

These are the nested parabolics of Waldspurger 2009, §6.9, (15)–(16), with the heights of
Arthur 1988, §1. The statement also assumes `T₁ ⊆ T₂`. The proof below does not use that
hypothesis: the inclusion of parabolic roots alone gives both conclusions.

## Proof

The proof has five steps, each a lemma of the module.

**A common maximal torus** (`Inherited.exists_maximalTorus`). A maximal torus `s` of the
common Levi `Y.M.G` exists by `maximalTorusExistence`. It stays maximal in the first listed
parabolic with Levi `Y.i`, which is `Y.parabolics.chart 0`, because `Y.M.G` is a rational Levi
subgroup of that parabolic (`isMaximalTorus_comp_rationalLevi`, which uses
`IsMaximalTorus.comp_of_radical_complement`). A parabolic of a connected reductive group
contains maximal tori of the group (`IsMaximalTorus.comp_parabolic`), so `s ≫ Y.i` is a
maximal torus of `Y.C.G`. Its image lies in every rational parabolic of `Y`, since
`Y.i = J.j ≫ J.Q.l ≫ J.Q.p` (`Inherited.Parabolic.range_le`).

**Nested Lie algebras** (`Inherited.Parabolic.lie_le`). Let `x` be in the Lie algebra over `F`
of the image of `J₁.Q.p`. Its image over the separable closure `K` lies in the range of the
tangent map of `J₁.Q.p`. Write it as `Y.C.expand (X, z)`. By the field `lie` of `J₁`, the root
coordinates `z a` vanish for `a ∉ q₁`, and so for `a ∉ q₂`. By the field `lie` of `J₂`, the
vector lies in the range of the tangent map of `J₂.Q.p`. Over `K` this Lie algebra is the
scalar extension of the one over `F` (`SubgroupFunctor.lie_eq_map_baseChange`). The image of
`x` is the image of `1 ⊗ x` (`Lie.kernelScalarExtension_tmul`), and the scalar extension map is
injective. So `1 ⊗ x` is in the base change of the Lie algebra over `F`, and `x` is in that
Lie algebra (`Lie.AdBaseChange.mem_of_one_tmul_mem_baseChange`).

**Containment of the parabolics** (`Inherited.Parabolic.exists_containment`). Both parabolics
contain the maximal torus `s ≫ Y.i`, and their Lie algebras over `F` are nested. So
`RelativeLevi.parabolicContainmentHomOfLieLE` gives `f : J₁.Q.P ⟶ J₂.Q.P` with
`f ≫ J₂.Q.p = J₁.Q.p`. This gives the first conclusion.

**Comparison of heights** (`Inherited.Parabolic.height_eq_comp`). Let `λ` be the Levi map
`(J₁.Q.l ≫ f) ≫ J₂.Q.retract : J₁.L.G ⟶ J₂.L.G`. Then `J₂.Q.height g` is `J₁.Q.height g`
restricted to characters along `λ`. To see this, write `g = p(b) k` with `b ∈ J₁.Q.P(F)` and
`k` integral, using the Iwasawa covering of `J₁.Q`. Then `p(f(b)) = p(b)`, so both heights are
valuation heights of Levi components of `b` (`LocalParabolic.height_eq`). The two maps
`f ≫ J₂.Q.retract` and `J₁.Q.retract ≫ λ` from `J₁.Q.P` agree on the Levi `J₁.Q.l`, because
`J₁.Q.l ≫ J₁.Q.retract = 𝟙`. Maps to the split torus `Gm` that agree on a Levi subgroup are
equal (`hom_eq_to_splitTorus_of_levi`), so every rational character of `J₂.L.G` pulls back to
the same character of `J₁.Q.P` along both maps.

**Projection of height vectors** (the theorem `nestedParabolic`). Since the evaluation
`J₂.L.eval t e` is injective (the field `height` of `J₂`), it suffices to compare evaluations
at each rational character `χ` of `J₂.L.G`. Three lemmas do this.

- `Chart.restrict_characterRestrict`: the restriction of `χ ∘ λ` to the split torus of `J₁.L`
  is the restriction of `χ` to the split torus of `J₂.L`. The proof compares the two at points
  of the geometric tori. A point `b` of the torus of `J₁.L` and a point `c` of the torus of
  `J₂.L` with the same image in `Y.C.G` (`Chart.Restricts.torus_reverse`,
  `Chart.Restricts.torus`) satisfy `c = b ≫ λ`. This holds because `J₂.Q.p` is a monomorphism
  and `J₂.Q.l ≫ J₂.Q.retract = 𝟙`. The values are then compared by `Chart.character_point`.
- `Chart.Restricts.weight_restrict`: the restriction `μ` of a rational character of a chart
  restricted from `Y.C` is fixed by every descent operator `t.weight τ`. Take a Galois
  automorphism `σ` realizing `τ` (`WeightImage.exists_realizer`). The field `realizes` of `Y`
  says that `σ` carries the value of `μ` at a torus point `a` to the value of `t.weight τ μ` at
  a point `a'`. Along the restricted chart, `σ` also carries the value of `μ` at `a` to the
  value of `μ` at `a'`. The Galois conjugate of a point of the restricted chart is computed
  through the closed embedding (`GroupScheme.affinePointsTarget_naturality`), and `σ` acts on
  values in `Gm` as on the field (`CoordinateWeights.characterValue_affineMap`). Since `σ` is
  injective, the characters `(t.weight τ)⁻¹ μ` and `μ` agree at every point
  (`WeightImage.character_ext`).
- `Transport.eval_orthogonalProjection`: let `μ ∈ D.X` be fixed by the reflections in the
  roots of `T₂` and by the descent. Then evaluation `v ↦ e v μ` does not change under the
  orthogonal projection onto `t.flat e T₂`. The Riesz vector `z` of this functional lies in
  the geometric flat of `T₂`, because the Weyl reflections are isometries (field `weyl` of
  `t.Invariant e`). It is also descent-fixed, because the descent operators are isometries
  (field `descent`). The private lemma `dual_mem` of [FacetProjection](FacetProjection.md)
  proves the first fact, and `dual_fixed` proves the second. Thus `z ∈ t.flat e T₂`,
  so `⟪z, x⟫ = ⟪z, proj x⟫`.

The restriction of a rational character of `J₂.L.G` is fixed by the reflections in the roots
of `T₂` (`Chart.reflection_character`). By the second lemma, applied to the field `restricts`
of `J₂`, it is also fixed by the descent. So the third lemma applies, and the evaluations of
`J₂.heightVector g` and of the projection of `J₁.heightVector g` agree at every `χ`.

The proof does not use `Chart.eval_projection` or `Inherited.Parabolic.heightVector_projection`
of the module `FacetProjection`. Those need a transport restricted to the Levi roots
(`t.Restricts s _`) and a map of Levi subgroups compatible with the parabolics. The proof here
gets the needed descent invariance from the Galois realization of the ambient chart instead.

## References

- J.-L. Waldspurger, *Endoscopie et changement de caractéristique : intégrales orbitales
  pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.9, proof of Proposition 6.9.
- J. Arthur, *The local behaviour of weighted orbital integrals*, Duke Math. J. 56 (1988), §1.
