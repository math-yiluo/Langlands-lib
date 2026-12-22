import Langlands.Endoscopy.TransferFactor.ChoiceCentralizer
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

section Points

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- `basePoints` is precomposition with the identification of the test scheme followed by the
pullback point comparison. -/
theorem basePoints_apply (G : GroupScheme (Spec (CommRingCat.of F)))
    (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X) :
    basePoints F K G t = Lie.affineBaseChangeEquiv F K G K
      ((Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso K).hom ≫ t) := rfl

/-- `basePoints` turns the base change `f_K` of a homomorphism `f : H → G` into `f` on
`K`-points. -/
theorem basePoints_comp_baseChange {G H : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ G)
    (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X) :
    basePoints F K G (t ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map f).hom.hom) =
      affinePointsTarget H f (CommAlgCat.of F K) (basePoints F K H t) := by
  rw [basePoints_apply, basePoints_apply, affinePointsTarget_apply, ← Category.assoc,
    Lie.affineBaseChangeEquiv_target]

/-- `basePoints` turns the inner automorphism of `G_K` by a `K`-point `n` into conjugation by the
corresponding point of `G(K)`. -/
theorem basePoints_comp_innerIso {G : GroupScheme (Spec (CommRingCat.of F))}
    (n y : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X) :
    basePoints F K G
        (y ≫ (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso n).hom.hom.hom) =
      basePoints F K G n * basePoints F K G y * (basePoints F K G n)⁻¹ := by
  rw [comp_innerIso_hom]
  have hc : ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).constantPoint n
      (Over.mk (𝟙 (Spec (CommRingCat.of K)))) = n := rfl
  rw [hc, map_mul, map_mul, map_inv]

end Points

section Conjugation

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- `basePoints` turns the base change `f_K` of a homomorphism `f : H → G`, followed by the inner
automorphism of `G_K` by the point corresponding to `x ∈ G(K)`, into `q ↦ x f(q) x⁻¹` on
`K`-points. -/
theorem basePoints_comp_baseChange_innerIso {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : H ⟶ G) (x : affinePoints G (CommAlgCat.of F K))
    (s : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X) :
    basePoints F K G (s ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map f ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          ((basePoints F K G).symm x)).hom).hom.hom) =
      x * affinePointsTarget H f (CommAlgCat.of F K) (basePoints F K H s) * x⁻¹ := by
  rw [Grp.comp_hom_hom, ← Category.assoc, basePoints_comp_innerIso, basePoints_comp_baseChange,
    MulEquiv.apply_symm_apply]

end Conjugation

section Centralizer

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- Let `i : T → G` and `i'' : T'' → G` be maximal tori of a smooth affine group over `F`, `K` a
separable closure of `F` and `x ∈ G(K)`. If `i(T(K)) ⊆ x i''(T''(K)) x⁻¹`, then the subgroup
functor of `G_K` cut out by `i_K` equals the one cut out by `Int(x) ∘ i''_K`. -/
theorem range_baseChange_eq_conj {G : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth G.X.hom] [IsAffineHom G.X.hom]
    {T T'' : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (hi : IsMaximalTorus i) (i'' : T''.toGrp ⟶ G) (hi'' : IsMaximalTorus i'')
    (x : affinePoints G (CommAlgCat.of F K))
    (hle : ∀ p : affinePoints T.toGrp (CommAlgCat.of F K),
      ∃ q : affinePoints T''.toGrp (CommAlgCat.of F K),
        affinePointsTarget T.toGrp i (CommAlgCat.of F K) p =
          x * affinePointsTarget T''.toGrp i'' (CommAlgCat.of F K) q * x⁻¹) :
    SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map i) =
      SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map i'' ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          ((basePoints F K G).symm x)).hom) := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hiK : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i) :=
    (maximalTorusBaseChange F K G T i hi.1 hi.2.1).1 hi
  have hiK'' : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T'')
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i'') :=
    (maximalTorusBaseChange F K G T'' i'' hi''.1 hi''.2.1).1 hi''
  have hιclosed : IsClosedSubgroup ((GroupScheme.baseChange (algebraBaseMap F K)).map i'' ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
        ((basePoints F K G).symm x)).hom) :=
    hiK''.2.1.comp_iso _
  -- the `K`-points of `T_K` lie in the conjugated torus
  have hpts : (SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map i)).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of K)))) ≤
      (SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map i'' ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          ((basePoints F K G).symm x)).hom)).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
    intro y hy
    rw [SubgroupFunctor.mem_range] at hy ⊢
    obtain ⟨t, rfl⟩ := hy
    obtain ⟨q, hq⟩ := hle (basePoints F K T.toGrp t)
    refine ⟨(basePoints F K T''.toGrp).symm q, ?_⟩
    apply (basePoints F K G).injective
    rw [basePoints_comp_baseChange_innerIso, MulEquiv.apply_symm_apply, ← hq,
      basePoints_comp_baseChange]
  -- density of `K`-points and maximality of `T_K`
  have : Smooth ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp.X.hom :=
    hiK.1.smooth
  have : IsReduced ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp.X.hom
  have hrange := SubgroupFunctor.range_le_of_dense_rationalPoints
    (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed K
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp.X) hιclosed hpts
  have : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap F K)).map i'' ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
        ((basePoints F K G).symm x)).hom).hom.hom.left := hιclosed
  have hr : (SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map i'' ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
        ((basePoints F K G).symm x)).hom)).IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i'' ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          ((basePoints F K G).symm x)).hom) :=
    ⟨Over.mono_of_mono_left _, rfl⟩
  have hf := SubgroupFunctor.IsRepresentedBy.factorHom_comp hr _ hrange
  have hfiso : IsIso (hr.factorHom _ hrange) :=
    hiK.2.2 ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T'') _ _ hiK''.1 hιclosed hf
  rw [← hf]
  exact SubgroupFunctor.range_iso_comp (asIso (hr.factorHom _ hrange)) _

/-- Under the hypotheses of `range_baseChange_eq_conj`, `i(T(K)) = x i''(T''(K)) x⁻¹`: a point
`g ∈ G(K)` lies in `i(T(K))` exactly when `x⁻¹ g x` lies in `i''(T''(K))`. -/
theorem mem_torusPoints_iff_conj {G : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth G.X.hom] [IsAffineHom G.X.hom]
    {T T'' : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (hi : IsMaximalTorus i) (i'' : T''.toGrp ⟶ G) (hi'' : IsMaximalTorus i'')
    (x : affinePoints G (CommAlgCat.of F K))
    (hle : ∀ p : affinePoints T.toGrp (CommAlgCat.of F K),
      ∃ q : affinePoints T''.toGrp (CommAlgCat.of F K),
        affinePointsTarget T.toGrp i (CommAlgCat.of F K) p =
          x * affinePointsTarget T''.toGrp i'' (CommAlgCat.of F K) q * x⁻¹)
    (g : affinePoints G (CommAlgCat.of F K)) :
    g ∈ (affinePointsTarget T.toGrp i (CommAlgCat.of F K)).range ↔
      x⁻¹ * g * x ∈ (affinePointsTarget T''.toGrp i'' (CommAlgCat.of F K)).range := by
  have heq := range_baseChange_eq_conj i hi i'' hi'' x hle
  constructor
  · rintro ⟨p, rfl⟩
    have hmem : (basePoints F K T.toGrp).symm p ≫
        ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom ∈
        (SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map i'' ≫
          (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
            ((basePoints F K G).symm x)).hom)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
      rw [← heq, SubgroupFunctor.mem_range]
      exact ⟨_, rfl⟩
    rw [SubgroupFunctor.mem_range] at hmem
    obtain ⟨s, hs⟩ := hmem
    have h := congrArg (basePoints F K G) hs
    rw [basePoints_comp_baseChange_innerIso, basePoints_comp_baseChange,
      MulEquiv.apply_symm_apply] at h
    refine ⟨basePoints F K T''.toGrp s, ?_⟩
    rw [← h]
    group
  · rintro ⟨q, hq⟩
    have hmem : (basePoints F K T''.toGrp).symm q ≫
        ((GroupScheme.baseChange (algebraBaseMap F K)).map i'' ≫
          (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
            ((basePoints F K G).symm x)).hom).hom.hom ∈
        (SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map i)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
      rw [heq, SubgroupFunctor.mem_range]
      exact ⟨_, rfl⟩
    rw [SubgroupFunctor.mem_range] at hmem
    obtain ⟨t, ht⟩ := hmem
    have h := congrArg (basePoints F K G) ht
    rw [basePoints_comp_baseChange_innerIso, basePoints_comp_baseChange,
      MulEquiv.apply_symm_apply, hq] at h
    refine ⟨basePoints F K T.toGrp t, ?_⟩
    rw [h]
    group

/-- Let `i : T → G` and `i'' : T'' → G` be maximal tori of a smooth affine group over `F`, and
`K` a separable closure of `F`. If the centralizer of `y ∈ G(K)` is `i''(T''(K))` and
`x y x⁻¹ = i(p)` with `p ∈ T(K)`, then the centralizer of `i(p)` in `G(K)` lies in `i(T(K))`. -/
theorem centralizer_le_torusPoints_of_conj {G : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth G.X.hom] [IsAffineHom G.X.hom]
    {T T'' : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (hi : IsMaximalTorus i) (i'' : T''.toGrp ⟶ G) (hi'' : IsMaximalTorus i'')
    (x y : affinePoints G (CommAlgCat.of F K)) (p : affinePoints T.toGrp (CommAlgCat.of F K))
    (hcent : ∀ g : affinePoints G (CommAlgCat.of F K), g * y = y * g ↔
      g ∈ (affinePointsTarget T''.toGrp i'' (CommAlgCat.of F K)).range)
    (hx : x * y * x⁻¹ = affinePointsTarget T.toGrp i (CommAlgCat.of F K) p) :
    ∀ g : affinePoints G (CommAlgCat.of F K),
      g * affinePointsTarget T.toGrp i (CommAlgCat.of F K) p =
          affinePointsTarget T.toGrp i (CommAlgCat.of F K) p * g →
        g ∈ (affinePointsTarget T.toGrp i (CommAlgCat.of F K)).range := by
  have hy : y = x⁻¹ * affinePointsTarget T.toGrp i (CommAlgCat.of F K) p * x := by
    rw [← hx]; group
  subst hy
  -- conjugating a point commuting with `i(p)` by `x⁻¹` lands in `i''(T''(K))`
  have hconj : ∀ g : affinePoints G (CommAlgCat.of F K),
      g * affinePointsTarget T.toGrp i (CommAlgCat.of F K) p =
          affinePointsTarget T.toGrp i (CommAlgCat.of F K) p * g →
        x⁻¹ * g * x ∈ (affinePointsTarget T''.toGrp i'' (CommAlgCat.of F K)).range := by
    intro g hg
    rw [← hcent]
    calc x⁻¹ * g * x * (x⁻¹ * affinePointsTarget T.toGrp i (CommAlgCat.of F K) p * x)
        = x⁻¹ * (g * affinePointsTarget T.toGrp i (CommAlgCat.of F K) p) * x := by group
      _ = x⁻¹ * (affinePointsTarget T.toGrp i (CommAlgCat.of F K) p * g) * x := by rw [hg]
      _ = x⁻¹ * affinePointsTarget T.toGrp i (CommAlgCat.of F K) p * x * (x⁻¹ * g * x) := by
        group
  -- points of `T(K)` commute with `i(p)`, so `i(T(K)) ⊆ x i''(T''(K)) x⁻¹`
  have hle : ∀ p' : affinePoints T.toGrp (CommAlgCat.of F K),
      ∃ q : affinePoints T''.toGrp (CommAlgCat.of F K),
        affinePointsTarget T.toGrp i (CommAlgCat.of F K) p' =
          x * affinePointsTarget T''.toGrp i'' (CommAlgCat.of F K) q * x⁻¹ := by
    intro p'
    obtain ⟨q, hq⟩ := hconj (affinePointsTarget T.toGrp i (CommAlgCat.of F K) p')
      (by rw [← map_mul, ← map_mul, mul_comm])
    refine ⟨q, ?_⟩
    rw [hq]
    group
  intro g hg
  exact (mem_torusPoints_iff_conj i hi i'' hi'' x hle g).2 (hconj g hg)

end Centralizer

/-- Proof of `ChoiceCentralizerLeTorusStatement`. -/
theorem choiceCentralizerLeTorus : ChoiceCentralizerLeTorusStatement.{u} := by
  intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH hdata
    γH γG c hreg hc
  obtain ⟨T'', i'', hi'', hcent⟩ := hreg
  obtain ⟨v, cls, κ, ⟨z, hz, ⟨h, hh, -⟩, -⟩, -, -⟩ := hc.deltaIIIOne
  have : Smooth G.X.hom := hdata.reductive.smooth
  exact centralizer_le_torusPoints_of_conj c.inclusion c.isMaximal i'' hi'' _ _ _ hcent hh

end Langlands.Endoscopy.TransferFactor
