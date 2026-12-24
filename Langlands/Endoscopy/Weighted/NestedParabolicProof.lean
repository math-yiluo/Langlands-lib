import Langlands.Endoscopy.Weighted.LeadingFaceProjection
import Langlands.Endoscopy.Weighted.FacetProjection
import Langlands.Endoscopy.Weighted.FacetNestedChart
import Langlands.Endoscopy.Weighted.FacetUnramified
import Langlands.GroupScheme.RelativeLevi.FieldLieContainment
import Langlands.GroupScheme.RelativeLevi.ParabolicMaximalTori
import Langlands.GroupScheme.RelativeLevi.MaximalTori
import Langlands.GroupScheme.Lie.SubgroupLieBaseChange
import Langlands.GroupScheme.Lie.AdRangeBaseChange
import Langlands.GroupScheme.Rational.SplitTorusLeviProjection
import Langlands.Endoscopy.Weighted.FacetChartDirection
import Langlands.Endoscopy.Weighted.FacetWeightImageProof

/-! # Nested rational parabolics of inherited data -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RealInnerProductSpace

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 160000

section Torus

variable {F : Type u} [Field F]

/-- A maximal torus of a rational Levi subgroup is maximal in the ambient parabolic. -/
theorem isMaximalTorus_comp_rationalLevi {P L : GroupScheme (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType L.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {t : T.toGrp ⟶ L} (ht : IsMaximalTorus t) {l : L ⟶ P} (hl : IsRationalLeviSubgroup l) :
    IsMaximalTorus (t ≫ l) := by
  have : IsAffineHom P.X.hom := hl.isAffineHom
  obtain ⟨U, r, hr, hmul⟩ := hl.exists_unipotentRadical
  have : IsIso (subgroupMultiplication l r) := hmul
  exact ht.comp_of_radical_complement l r hl.isClosedSubgroup hr.1

end Torus

section Chart

variable {D : BasedDatum.{i,x,y}} {R S T₁ T₂ : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F

/-- The restriction to the split torus of a rational character of a restricted chart is
fixed by the descent of a transport realized by the ambient chart. -/
theorem Chart.Restricts.weight_restrict {C : Chart R P} {E : Chart S P} {h : S ⊆ R}
    {j : E.G ⟶ C.G} {t : Transport R k} (ht : C.Realizes t) (hE : C.Restricts E h j)
    (ψ : rationalCharacters E.G) (τ : TameOperator k) :
    t.weight τ (LeviHeight.restrict E.p E.L ψ) = LeviHeight.restrict E.p E.L ψ := by
  obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B τ
  have : Mono j.hom.hom := hE.closed.mono_overHom
  have key (a a' : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
      (haa : σ • C.point a = C.point a') :
      σ (Lie.characterValue (C.L.weight (LeviHeight.restrict E.p E.L ψ)) a : K) =
        Lie.characterValue (C.L.weight (LeviHeight.restrict E.p E.L ψ)) a' := by
    obtain ⟨b, hb, hbv⟩ := hE.torus a
    obtain ⟨b', hb', hbv'⟩ := hE.torus a'
    rw [← hbv, ← hbv', E.character_point, E.character_point]
    have hbb : GaloisPoint.conjugate F K E.G σ (E.point b) = E.point b' := by
      apply (cancel_mono j.hom.hom).mp
      have hn : σ • (E.point b ≫ j.hom.hom) =
          GaloisPoint.conjugate F K E.G σ (E.point b) ≫ j.hom.hom :=
        DFunLike.congr_fun (GroupScheme.affinePointsTarget_naturality _ j
          (CommAlgCat.ofHom σ.toAlgHom)) (E.point b)
      rw [← hn, hb, haa, hb']
    have hn : GaloisPoint.conjugate F K (Gm (Spec (CommRingCat.of F))).toGrp σ
        (E.point b ≫ ψ.toMul.hom.hom) =
          GaloisPoint.conjugate F K E.G σ (E.point b) ≫ ψ.toMul.hom.hom :=
      DFunLike.congr_fun (GroupScheme.affinePointsTarget_naturality _ ψ.toMul
        (CommAlgCat.ofHom σ.toAlgHom)) (E.point b)
    have hσX : Lie.characterValue (𝟙 (Gm (Spec (CommRingCat.of F))))
        (GaloisPoint.conjugate F K (Gm (Spec (CommRingCat.of F))).toGrp σ
          (E.point b ≫ ψ.toMul.hom.hom)) =
        Units.map σ.toAlgHom.toRingHom.toMonoidHom
          (Lie.characterValue (𝟙 (Gm (Spec (CommRingCat.of F)))) (E.point b ≫ ψ.toMul.hom.hom)) :=
      CoordinateWeights.characterValue_affineMap σ.toAlgHom _ _
    rw [← hbb, ← hn, hσX]
    rfl
  have hν : (t.weight τ).symm (LeviHeight.restrict E.p E.L ψ) = LeviHeight.restrict E.p E.L ψ := by
    apply WeightImage.character_ext C
    intro a
    obtain ⟨a', ha', hv⟩ := ht.torus τ σ hσ a
    have h₁ := hv ((t.weight τ).symm (LeviHeight.restrict E.p E.L ψ))
    rw [LinearEquiv.apply_symm_apply] at h₁
    exact σ.injective (h₁.trans (key a a' ha').symm)
  conv_lhs => rw [← hν]
  exact LinearEquiv.apply_symm_apply _ _

/-- Restricting a character along a map of Levi charts that is compatible, inside a closed
subgroup of the ambient group, with both embeddings does not change its restriction to the
split torus. -/
theorem Chart.restrict_characterRestrict {C : Chart R P} {L₁ : Chart T₁ P} {L₂ : Chart T₂ P}
    {h₁ : T₁ ⊆ R} {h₂ : T₂ ⊆ R} {l₁ : L₁.G ⟶ C.G} {l₂ : L₂.G ⟶ C.G}
    (s₁ : C.Restricts L₁ h₁ l₁) (s₂ : C.Restricts L₂ h₂ l₂) {Q : GroupScheme (Spec (CommRingCat.of F))}
    {m : L₁.G ⟶ Q} {n : L₂.G ⟶ Q} {p : Q ⟶ C.G} {ρ : Q ⟶ L₂.G} (hp : IsClosedSubgroup p)
    (hm : m ≫ p = l₁) (hn : n ≫ p = l₂) (hρ : n ≫ ρ = 𝟙 L₂.G) (χ : rationalCharacters L₂.G) :
    LeviHeight.restrict L₁.p L₁.L (characterRestrict (m ≫ ρ) χ) =
      LeviHeight.restrict L₂.p L₂.L χ := by
  have : Mono p.hom.hom := hp.mono_overHom
  apply L₁.L.weight.injective
  apply character_ext L₁.p.isSplitTorus
  intro b
  obtain ⟨a, ha, hav⟩ := s₁.torus_reverse b
  obtain ⟨c, hc, hcv⟩ := s₂.torus a
  rw [← hav (LeviHeight.restrict L₂.p L₂.L χ), ← hcv, L₁.character_point, L₂.character_point]
  have hbc : L₁.point b ≫ m.hom.hom = L₂.point c ≫ n.hom.hom := by
    apply (cancel_mono p.hom.hom).mp
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hm, hn, ha, hc]
  have hc' : L₂.point c = L₁.point b ≫ (m ≫ ρ).hom.hom := by
    rw [Grp.comp_hom_hom, ← Category.assoc, hbc, Category.assoc, ← Grp.comp_hom_hom, hρ]
    rfl
  rw [hc', Category.assoc]
  rfl

end Chart

namespace Transport

variable {D : BasedDatum.{i,x,y}} {R T : Set D.I} {k : Type r} [Field k] {t : Transport R k}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}

open private act act_eval dual_mem from Langlands.Endoscopy.Weighted.FacetProjection

/-- The vector representing evaluation at a descent-fixed character is descent-fixed. -/
private theorem dual_fixed (he : t.Invariant e) (χ : D.X) (hχ : ∀ τ, t.weight τ χ = χ)
    {z : V} (hz : ∀ v, ⟪z, v⟫ = e v (ratMap D.X χ)) (τ : TameOperator k) (y : D.XQ) :
    e z ((t.weight τ).baseChange ℤ ℚ _ _ y) = e z y := by
  let u : V ≃ₗᵢ[ℝ] V := ⟨act e (t.weight τ), he.descent τ⟩
  have hu : u z = z := by
    apply ext_inner_right ℝ
    intro v
    obtain ⟨v, rfl⟩ := u.surjective v
    rw [u.inner_map_map, hz, hz]
    have heval : e (u v) (ratMap D.X (t.weight τ χ)) = e v (ratMap D.X χ) :=
      act_eval (e := e) (t.weight τ) v (ratMap D.X χ)
    rw [hχ τ] at heval
    exact heval.symm
  have heval := act_eval (e := e) (t.weight τ) z y
  change e (u z) _ = _ at heval
  rwa [hu] at heval

/-- Evaluation at a character fixed by the reflections of `T` and by the descent does not see
the orthogonal projection onto the flat of `T`. -/
theorem eval_orthogonalProjection [FiniteDimensional ℝ V] (he : t.Invariant e) (h : T ⊆ R) (χ : D.X)
    (hχ : ∀ a : T, D.datum.reflection a χ = χ) (hτ : ∀ τ, t.weight τ χ = χ) (x : V) :
    e ((t.flat e T).orthogonalProjectionOnto x : V) (ratMap D.X χ) = e x (ratMap D.X χ) := by
  let f : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => e v (ratMap D.X χ)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let z := (InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap f)
  have hz (v : V) : ⟪z, v⟫ = e v (ratMap D.X χ) := InnerProductSpace.toDual_symm_apply
  have hm : z ∈ t.flat e T := ⟨dual_mem he h χ hχ hz, dual_fixed he χ hτ hz⟩
  have hzero := Submodule.sub_starProjection_mem_orthogonal (K := t.flat e T) x z hm
  rw [inner_sub_right, hz, hz, sub_eq_zero] at hzero
  exact hzero.symm

end Transport

section Nested

variable {D : BasedDatum.{i,x,y}} {I R S T₁ T₂ q₁ q₂ : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k} {v₀ : ToralPoint D ℚ}

local notation "K" => SeparableClosure F

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem map_comp {G H L : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (g : H ⟶ L) (x : rationalPoints G) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

namespace Inherited

/-- A maximal torus of the common Levi is a maximal torus of the ambient group. -/
theorem exists_maximalTorus (Y : Inherited t S W v₀ e P) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (s : T.toGrp ⟶ Y.M.G),
      IsMaximalTorus (s ≫ Y.i) := by
  obtain ⟨T, s, hs⟩ := maximalTorusExistence F Y.M.G
  refine ⟨T, s, ?_⟩
  have h := (isMaximalTorus_comp_rationalLevi hs (Y.parabolics.chart 0).levi).comp_parabolic
    (Y.parabolics.chart 0).p (Y.parabolics.chart 0).parabolic Y.C.redG
  rwa [Category.assoc, (Y.parabolics.chart 0).inclusion] at h

namespace Parabolic

variable {Y : Inherited t S W v₀ e P}

/-- The common Levi, and so each of its subgroups, lies in every rational parabolic. -/
theorem range_le (J : Y.Parabolic T₁ q₁) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (s : T.toGrp ⟶ Y.M.G) :
    SubgroupFunctor.range (s ≫ Y.i) ≤ SubgroupFunctor.range J.Q.p := by
  have h : s ≫ Y.i = (s ≫ J.j ≫ J.Q.l) ≫ J.Q.p := by
    simp only [Category.assoc, J.Q.inclusion, J.inclusion]
  rw [h]
  exact SubgroupFunctor.range_comp_le _ _

/-- Nested parabolic roots give nested Lie algebras of the rational parabolics: over the
separable closure both are cut out in the chart by the vanishing of root coordinates, and
membership descends from the separable closure. -/
theorem lie_le (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂) (hq : q₁ ⊆ q₂) :
    (SubgroupFunctor.range J₁.Q.p).lie F ≤ (SubgroupFunctor.range J₂.Q.p).lie F := by
  have := J₁.affineQ
  have := J₂.affineQ
  have : Smooth J₂.Q.P.X.hom := J₂.Q.parabolic.smooth
  have h₁ : (SubgroupFunctor.range J₁.Q.p).IsRepresentedBy J₁.Q.p :=
    ⟨J₁.Q.parabolic.isClosedSubgroup.mono_overHom, rfl⟩
  have h₂ : (SubgroupFunctor.range J₂.Q.p).IsRepresentedBy J₂.Q.p :=
    ⟨J₂.Q.parabolic.isClosedSubgroup.mono_overHom, rfl⟩
  intro x hx
  have hK := SubgroupFunctor.lie_map_mem _ F (Algebra.ofId F K) hx
  rw [SubgroupFunctor.lie_eq_range _ K J₁.Q.p h₁] at hK
  obtain ⟨⟨X, z⟩, hXz⟩ := Y.C.expand.surjective (Y.C.G.lieKernelMapLinear (Algebra.ofId F K) x)
  rw [← hXz, J₁.lie] at hK
  have hK₂ : Y.C.expand (X, z) ∈ LinearMap.range (Lie.targetMapLinear J₂.Q.p K) :=
    (J₂.lie X z).mpr (fun a ha => hK a (fun h => ha (hq h)))
  rw [← SubgroupFunctor.lie_eq_range _ K J₂.Q.p h₂,
    SubgroupFunctor.lie_eq_map_baseChange _ K J₂.Q.p h₂, hXz] at hK₂
  obtain ⟨y, hy, hyx⟩ := hK₂
  have hy' : y = (1 : K) ⊗ₜ[F] x := by
    apply (Lie.kernelScalarExtension Y.C.G K).injective
    rw [Lie.kernelScalarExtension_tmul, one_smul]
    exact hyx
  rw [hy'] at hy
  exact Lie.AdBaseChange.mem_of_one_tmul_mem_baseChange K hy

/-- With nested parabolic roots, the parabolic of `J₁` maps into that of `J₂` over the
ambient group. -/
theorem exists_containment (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂) (hq : q₁ ⊆ q₂) :
    ∃ f : J₁.Q.P ⟶ J₂.Q.P, f ≫ J₂.Q.p = J₁.Q.p := by
  obtain ⟨T, s, hs⟩ := Y.exists_maximalTorus
  exact ⟨_, RelativeLevi.parabolicContainmentHomOfLieLE_comp Y.C.redG J₂.Q.p J₁.Q.p
    J₂.Q.parabolic J₁.Q.parabolic (s ≫ Y.i) hs (range_le J₂ s) (range_le J₁ s)
    (lie_le J₁ J₂ hq)⟩

/-- If the parabolic of `J₁` maps into that of `J₂`, the height of `J₂` is the height of `J₁`
restricted along the induced map of Levi subgroups. -/
theorem height_eq_comp (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂)
    {f : J₁.Q.P ⟶ J₂.Q.P} (hf : f ≫ J₂.Q.p = J₁.Q.p) (g : rationalPoints Y.C.G) :
    J₂.Q.height g =
      (J₁.Q.height g).comp (characterRestrict ((J₁.Q.l ≫ f) ≫ J₂.Q.retract)) := by
  obtain ⟨_, ⟨b, rfl⟩, c, hc, hg⟩ := Set.eq_univ_iff_forall.mp J₁.Q.covering g
  have ha : (rationalPoints.map J₁.Q.p b)⁻¹ * g ∈ Y.base.model.integralPoints := by
    rw [← hg, inv_mul_cancel_left]
    exact hc
  have hb : rationalPoints.map J₂.Q.p (rationalPoints.map f b) =
      rationalPoints.map J₁.Q.p b := by
    rw [← map_comp, hf]
  rw [J₁.Q.height_eq g b ha, J₂.Q.height_eq g (rationalPoints.map f b) (by rw [hb]; exact ha),
    ← valuationHeight_map, ← map_comp, ← map_comp]
  unfold valuationHeight
  congr 2
  apply AddMonoidHom.ext
  intro χ
  rw [← Plancherel.rationalCharacterValuation_characterRestrict,
    ← Plancherel.rationalCharacterValuation_characterRestrict]
  congr 1
  apply congrArg Additive.ofMul
  obtain ⟨U, r, _, hr, hmul, _, _⟩ := J₁.Q.levi.exists_unipotentRadical_retraction
  apply hom_eq_to_splitTorus_of_levi J₁.Q.l r hr.1.isUnipotent hmul isSplitTorus_gm
  simp only [Category.assoc]
  rw [← Category.assoc J₁.Q.l J₁.Q.retract, J₁.Q.retract_spec, Category.id_comp]

end Parabolic
end Inherited

end Nested

/-- **Nested rational parabolics.** -/
theorem nestedParabolic : NestedParabolicStatement.{i,x,y,r,u,w} := by
  intro D I R S T₁ T₂ q₁ q₂ k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ Y J₁ J₂ he _ hq
  obtain ⟨f, hf⟩ := Inherited.Parabolic.exists_containment J₁ J₂ hq
  refine ⟨?_, fun g => ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact ⟨rationalPoints.map f b, by rw [← map_comp, hf]⟩
  · apply J₂.height.1
    rw [J₂.eval_heightVector, Inherited.Parabolic.height_eq_comp J₁ J₂ hf g,
      ← J₁.eval_heightVector]
    apply AddMonoidHom.ext
    intro χ
    change e (J₁.heightVector g : V) (ratMap D.X (LeviHeight.restrict J₁.L.p J₁.L.L
        (characterRestrict ((J₁.Q.l ≫ f) ≫ J₂.Q.retract) χ))) =
      e ((t.flat e T₂).orthogonalProjectionOnto (J₁.heightVector g : V) : V)
        (ratMap D.X (LeviHeight.restrict J₂.L.p J₂.L.L χ))
    rw [Chart.restrict_characterRestrict J₁.restricts J₂.restricts
      J₂.Q.parabolic.isClosedSubgroup (by rw [Category.assoc, hf, J₁.Q.inclusion])
      J₂.Q.inclusion J₂.Q.retract_spec χ]
    exact (Transport.eval_orthogonalProjection he J₂.sub _
      (fun a => J₂.L.reflection_character a χ)
      (fun τ => Chart.Restricts.weight_restrict Y.realizes J₂.restricts χ τ) _).symm

end Langlands.Endoscopy.Weighted.Facet
