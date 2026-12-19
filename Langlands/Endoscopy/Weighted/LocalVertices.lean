import Langlands.Group.LeftQuotient
import Langlands.Endoscopy.Weighted.WeightTransportProof
import Langlands.GroupScheme.IntegralModel.IwasawaCellDynamic
import Langlands.GroupScheme.Rational.LeviRetraction
import Langlands.GroupScheme.Rational.LeviParabolicFiniteProof
import Langlands.GroupScheme.Rational.SplitTorusLeviProjection
import Langlands.Representation.Plancherel.RationalCharacterTopology

/-! # Rational parabolics and local vertices on the centralizer quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open scoped ValuativeRel CategoryTheory.MonObj Pointwise NNReal

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G}

/-- A rational parabolic with the specified embedded Levi and Iwasawa covering. -/
structure LocalParabolic (B : IntegralModel ↥𝒪[F] F G) (i : M ⟶ G) where
  P : GroupScheme (Spec (CommRingCat.of F))
  p : P ⟶ G
  l : M ⟶ P
  parabolic : IsParabolicSubgroup p
  levi : IsRationalLeviSubgroup l
  inclusion : l ≫ p = i
  covering : Set.range (rationalPoints.map p) * (B.integralPoints : Set (rationalPoints G)) = Set.univ

namespace LocalParabolic

/-- An integral cocharacter cutting out the given parabolic supplies the covering. -/
def ofCocharacter (B : IntegralModel ↥𝒪[F] F G) (hG : IsConnectedReductive G)
    (hs : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj B.group))
    {P : GroupScheme (Spec (CommRingCat.of F))} (p : P ⟶ G) (l : M ⟶ P)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l) (hi : l ≫ p = i)
    (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ B.group)
    (hχ : SubgroupFunctor.range (p ≫ B.genericIso.inv) =
      Dynamic.parabolic (Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F) χ)) :
    LocalParabolic B i :=
  ⟨P, p, l, hp, hl, hi, B.range_mul_integralPoints_eq_univ_of_cocharacter hG hs χ p
    hp.isClosedSubgroup hχ⟩

variable (D : LocalParabolic B i)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem retract_exists : ∃ r : D.P ⟶ M, D.l ≫ r = 𝟙 M := by
  obtain ⟨_, _, r, _, _, hr, _⟩ := D.levi.exists_unipotentRadical_retraction
  exact ⟨r, hr⟩

/-- A Levi projection. Only its effect on rational characters is used. -/
def retract : D.P ⟶ M := D.retract_exists.choose

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem retract_spec : D.l ≫ D.retract = 𝟙 M := D.retract_exists.choose_spec

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem factor_exists (g : rationalPoints G) :
    ∃ b : rationalPoints D.P, (rationalPoints.map D.p b)⁻¹ * g ∈ B.integralPoints := by
  obtain ⟨_, ⟨b, rfl⟩, k, hk, rfl⟩ := Set.eq_univ_iff_forall.mp D.covering g
  exact ⟨b, by rwa [inv_mul_cancel_left]⟩

/-- The valuation height of the Levi component of a parabolic factor. -/
def height (g : rationalPoints G) : rationalCharacters M →+ ℝ :=
  valuationHeight M (rationalPoints.map D.retract (D.factor_exists g).choose)

variable [IsAffineHom G.X.hom]

private theorem trivial_on_compact (b : rationalPoints D.P)
    (hb : rationalPoints.map D.p b ∈ B.integralPoints) :
    rationalCharacterValuation M (rationalPoints.map D.retract b) = 1 := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffineHom D.P.X.hom := D.parabolic.isClosedSubgroup.isAffineHom
  let : IsAffine D.P.X.left := isAffine_of_isAffineHom D.P.X.hom
  let : Smooth D.P.X.hom := D.parabolic.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : TopologicalSpace (rationalPoints D.P) := rationalPointTopology F D.P.X
  have : IsClosedImmersion D.p.hom.hom.left := D.parabolic.isClosedSubgroup
  have he : Topology.IsClosedEmbedding (rationalPoints.map D.p) := isClosedEmbedding_rationalPointMap F D.p.hom.hom
  have hK := compactSubgroup_le_rationalCommonNormKernel D.P
    (B.integralPoints.comap (rationalPoints.map D.p))
    (he.isCompact_preimage B.isCompact_integralPoints_localField)
  apply Multiplicative.toAdd.injective
  apply AddMonoidHom.ext
  intro χ
  rw [← rationalCharacterValuation_characterRestrict]
  exact (mem_rationalCommonNormKernel_iff_valuation D.P b).mp (hK hb) _

/-- The value is independent of the chosen Iwasawa factorization. -/
theorem height_eq (g : rationalPoints G) (b : rationalPoints D.P)
    (hb : (rationalPoints.map D.p b)⁻¹ * g ∈ B.integralPoints) :
    D.height g = valuationHeight M (rationalPoints.map D.retract b) := by
  let a := (D.factor_exists g).choose
  have ha : (rationalPoints.map D.p a)⁻¹ * g ∈ B.integralPoints := (D.factor_exists g).choose_spec
  have hc := D.trivial_on_compact (a⁻¹ * b) (by
    rw [map_mul, map_inv]
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using
      B.integralPoints.mul_mem ha (B.integralPoints.inv_mem hb))
  rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one] at hc
  unfold height valuationHeight
  rw [show (D.factor_exists g).choose = a from rfl, hc]

/-- The left Levi translates all heights by the same vector. -/
theorem height_mul (m : rationalPoints M) (g : rationalPoints G) :
    D.height (rationalPoints.map i m * g) = valuationHeight M m + D.height g := by
  let b := (D.factor_exists g).choose
  have hl : rationalPoints.map D.p (rationalPoints.map D.l m) = rationalPoints.map i m := by
    conv => rhs; rw [← D.inclusion]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have hr : rationalPoints.map D.retract (rationalPoints.map D.l m) = m := by
    calc
      _ = rationalPoints.map (D.l ≫ D.retract) m := by
        simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
      _ = m := by rw [D.retract_spec]; simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  rw [D.height_eq _ (rationalPoints.map D.l m * b) (by
    rw [map_mul, hl, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact (D.factor_exists g).choose_spec), map_mul, hr]
  change valuationHeight M (m * rationalPoints.map D.retract b) =
    valuationHeight M m + valuationHeight M (rationalPoints.map D.retract b)
  unfold valuationHeight
  rw [map_mul, toAdd_mul, AddMonoidHom.comp_add, neg_add, add_comm]

end LocalParabolic

/-- All rational parabolics with Levi `i`, listed once each by their subgroup
functors. The first parabolic fixes the origin for translating the hull. -/
structure LocalParabolics (B : IntegralModel ↥𝒪[F] F G) (i : M ⟶ G) where
  n : ℕ
  chart : Fin (n + 1) → LocalParabolic B i
  distinct : Function.Injective (fun a => SubgroupFunctor.range (chart a).p)
  complete : ∀ (P : GroupScheme (Spec (CommRingCat.of F))) (p : P ⟶ G) (l : M ⟶ P),
    IsParabolicSubgroup p → IsRationalLeviSubgroup l → l ≫ p = i →
      ∃ a, SubgroupFunctor.range (chart a).p = SubgroupFunctor.range p

namespace LocalParabolics

variable (D : LocalParabolics B i) {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (π : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V)

/-- Project the negatives of the heights, in valuation units. -/
def vertex (g : rationalPoints G) (a : Fin (D.n + 1)) : V :=
  π (-(D.chart a).height g)

variable [IsAffineHom G.X.hom]

theorem vertex_mul (m : rationalPoints M) (g : rationalPoints G) (a : Fin (D.n + 1)) :
    D.vertex π (rationalPoints.map i m * g) a = π (-valuationHeight M m) + D.vertex π g a := by
  unfold vertex
  rw [LocalParabolic.height_mul, neg_add, map_add, add_comm]

/-- On a left quotient by a subgroup of the Levi, translate the first vertex
to zero. For Lie orbital integrals the subgroup is the actual stabilizer. -/
def vertices (H : Subgroup (rationalPoints G)) (h : H ≤ (rationalPoints.map i).range) :
    LeftQuotient H → Fin (D.n + 1) → V :=
  descend H (fun g a => D.vertex π g a - D.vertex π g 0) (by
    intro t g
    obtain ⟨m, hm⟩ := h t.property
    funext a
    rw [← hm, D.vertex_mul, D.vertex_mul, add_sub_add_left_eq_sub])

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Descent preserves the volume for every additive Haar measure. -/
theorem weight_vertices (H : Subgroup (rationalPoints G)) (h : H ≤ (rationalPoints.map i).range)
    (dv : Measure V) [dv.IsAddHaarMeasure] (g : rationalPoints G) :
    arthurWeight dv (D.vertices π H h (Quotient.mk _ g)) = arthurWeight dv (D.vertex π g) := by
  have ht := weightTransport dv dv (LinearEquiv.refl ℝ V) 1 one_pos (by
    rw [one_smul]
    exact Measure.map_id.symm)
    1 one_pos (-(D.vertex π g 0)) (D.vertex π g)
  change arthurWeight dv (fun a => D.vertex π g a - D.vertex π g 0) = _
  simpa only [LinearEquiv.refl_apply, one_smul, NNReal.coe_one, one_pow, one_mul,
    sub_eq_neg_add] using ht

end LocalParabolics

/-- Existence from parabolic coverings, and independence of the presentations,
including the order of enumeration and the choice of first vertex. -/
def LocalVerticesStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] (B : IntegralModel ↥𝒪[F] F G) (i : M ⟶ G) : Prop :=
  IsConnectedReductive G →
  (∃ P : GroupScheme (Spec (CommRingCat.of F)), ∃ (p : P ⟶ G) (l : M ⟶ P),
    IsParabolicSubgroup p ∧ IsRationalLeviSubgroup l ∧ l ≫ p = i) →
  (∀ (P : GroupScheme (Spec (CommRingCat.of F))) (p : P ⟶ G) (l : M ⟶ P),
    IsParabolicSubgroup p → IsRationalLeviSubgroup l → l ≫ p = i →
      Set.range (rationalPoints.map p) * (B.integralPoints : Set (rationalPoints G)) = Set.univ) →
  Nonempty (LocalParabolics B i) ∧
    ∀ (D E : LocalParabolics B i) {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
      (π : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V) (dv : Measure V) [dv.IsAddHaarMeasure]
      (H : Subgroup (rationalPoints G)) (h : H ≤ (rationalPoints.map i).range) (q : LeftQuotient H),
      arthurWeight dv (D.vertices π H h q) = arthurWeight dv (E.vertices π H h q)

end Langlands.Endoscopy.Weighted
