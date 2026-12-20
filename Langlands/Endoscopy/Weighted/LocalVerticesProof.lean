import Langlands.Endoscopy.Weighted.LocalVertices

/-! # Existence and independence of the local vertices

The height of a chart depends only on the subgroup functor of its parabolic. Hence two
complete lists of charts give the same set of vertices, and the weight, which is the volume
of their convex hull, does not depend on the list. A complete list exists because the
images of the parabolics with the given Levi form a finite set (`leviParabolicFinite`). -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open scoped ValuativeRel CategoryTheory.MonObj Pointwise NNReal

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G}

namespace LocalParabolic

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Two charts with the same parabolic image are related by a homomorphism of the
parabolics compatible with the inclusions into `G` and with the Levi embeddings. -/
theorem exists_hom_of_range_eq (C D : LocalParabolic B i)
    (h : SubgroupFunctor.range C.p = SubgroupFunctor.range D.p) :
    ∃ φ : C.P ⟶ D.P, φ ≫ D.p = C.p ∧ C.l ≫ φ = D.l := by
  have : IsClosedImmersion C.p.hom.hom.left := C.parabolic.isClosedSubgroup
  have : IsClosedImmersion D.p.hom.hom.left := D.parabolic.isClosedSubgroup
  have : Mono C.p.hom.hom := Over.mono_of_mono_left _
  have : Mono D.p.hom.hom := Over.mono_of_mono_left _
  obtain ⟨φ, hφ⟩ := SubgroupFunctor.exists_factor_of_range_le h.le
  refine ⟨φ, hφ, ?_⟩
  have hD : (SubgroupFunctor.range D.p).IsRepresentedBy D.p := ⟨inferInstance, rfl⟩
  apply hD.hom_ext
  rw [Category.assoc, hφ, C.inclusion, D.inclusion]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Every rational character of `M` has the same pullback along two retractions of the
Levi of one chart, the second transported along a compatible homomorphism. -/
theorem retract_comp_character (C D : LocalParabolic B i) (φ : C.P ⟶ D.P)
    (hφ : C.l ≫ φ = D.l) (χ : rationalCharacters M) :
    C.retract ≫ χ.toMul = (φ ≫ D.retract) ≫ χ.toMul := by
  obtain ⟨U, r, _, hr, hmul, _, _⟩ := C.levi.exists_unipotentRadical_retraction
  apply hom_eq_to_splitTorus_of_levi C.l r hr.1.isUnipotent hmul isSplitTorus_gm
  rw [← Category.assoc, C.retract_spec, Category.id_comp, ← Category.assoc,
    ← Category.assoc, hφ, D.retract_spec, Category.id_comp]

variable [IsAffineHom G.X.hom]

/-- The height of a chart depends only on the subgroup functor of its parabolic. -/
theorem height_eq_of_range_eq (C D : LocalParabolic B i)
    (h : SubgroupFunctor.range C.p = SubgroupFunctor.range D.p) (g : rationalPoints G) :
    C.height g = D.height g := by
  obtain ⟨φ, hφp, hφl⟩ := C.exists_hom_of_range_eq D h
  obtain ⟨_, ⟨b, rfl⟩, k, hk, hg⟩ := Set.eq_univ_iff_forall.mp C.covering g
  have hb : (rationalPoints.map C.p b)⁻¹ * g ∈ B.integralPoints := by
    rw [← hg, inv_mul_cancel_left]
    exact hk
  have hpb : rationalPoints.map D.p (rationalPoints.map φ b) = rationalPoints.map C.p b := by
    conv => rhs; rw [← hφp]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have hrb : rationalPoints.map D.retract (rationalPoints.map φ b) =
      rationalPoints.map (φ ≫ D.retract) b := by
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [C.height_eq g b hb, D.height_eq g (rationalPoints.map φ b) (by rwa [hpb]), hrb]
  unfold valuationHeight
  congr 2
  apply AddMonoidHom.ext
  intro χ
  rw [← rationalCharacterValuation_characterRestrict,
    ← rationalCharacterValuation_characterRestrict]
  congr 1
  exact congrArg Additive.ofMul (C.retract_comp_character D φ hφl χ)

end LocalParabolic

namespace LocalParabolics

variable [IsAffineHom G.X.hom]

/-- Every vertex of one list is a vertex of any other list. -/
theorem vertex_mem_range (D E : LocalParabolics B i) {V : Type v} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (π : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V) (g : rationalPoints G)
    (a : Fin (D.n + 1)) : D.vertex π g a ∈ Set.range (E.vertex π g) := by
  obtain ⟨b, hb⟩ := E.complete (D.chart a).P (D.chart a).p (D.chart a).l
    (D.chart a).parabolic (D.chart a).levi (D.chart a).inclusion
  refine ⟨b, ?_⟩
  unfold vertex
  rw [(E.chart b).height_eq_of_range_eq (D.chart a) hb g]

theorem range_vertex (D E : LocalParabolics B i) {V : Type v} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (π : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V) (g : rationalPoints G) :
    Set.range (D.vertex π g) = Set.range (E.vertex π g) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact D.vertex_mem_range E π g a
  · rintro _ ⟨b, rfl⟩
    exact E.vertex_mem_range D π g b

end LocalParabolics

/-- The subgroup functors of the parabolics with the embedded Levi `i`. -/
private def parabolicImages (B : IntegralModel ↥𝒪[F] F G) (i : M ⟶ G) :
    Set (SubgroupFunctor G) :=
  Set.range (fun D : LocalParabolic B i => SubgroupFunctor.range D.p)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem parabolicImages_finite (hG : IsConnectedReductive G)
    {P₀ : GroupScheme (Spec (CommRingCat.of F))} (p₀ : P₀ ⟶ G) (l₀ : M ⟶ P₀)
    (hp₀ : IsParabolicSubgroup p₀) (hl₀ : IsRationalLeviSubgroup l₀) (hi₀ : l₀ ≫ p₀ = i) :
    (parabolicImages B i).Finite := by
  obtain ⟨N, hN⟩ := leviParabolicFinite F G hG P₀ M p₀ l₀ hp₀ hl₀
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  let D (j : Fin (N + 1)) : LocalParabolic B i := Classical.choose (e j).2
  have hD (j : Fin (N + 1)) : SubgroupFunctor.range (D j).p = (e j).1 :=
    Classical.choose_spec (e j).2
  have h := hN (N + 1) (fun j => (D j).P) (fun j => (D j).p) (fun j => (D j).l)
    (fun j => (D j).parabolic) (fun j => (D j).levi)
    (fun j => (D j).inclusion.trans hi₀.symm) (by
      intro j j' hjj'
      have h' : (e j).1 = (e j').1 := by
        rw [← hD, ← hD]
        exact hjj'
      exact Fin.val_injective (e.injective (Subtype.val_injective h')))
  omega

/-- A complete list of the rational parabolics with Levi `i` exists, and every such list
gives the same weight of the local vertices on each quotient. -/
theorem localVertices {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] (B : IntegralModel ↥𝒪[F] F G) (i : M ⟶ G) :
    LocalVerticesStatement.{u, v} G M B i := by
  classical
  intro hG ⟨P₀, p₀, l₀, hp₀, hl₀, hi₀⟩ hcov
  refine ⟨?_, ?_⟩
  · have hfin := parabolicImages_finite (B := B) hG p₀ l₀ hp₀ hl₀ hi₀
    let := hfin.fintype
    let D₀ : LocalParabolic B i :=
      ⟨P₀, p₀, l₀, hp₀, hl₀, hi₀, hcov P₀ p₀ l₀ hp₀ hl₀ hi₀⟩
    have hne : Nonempty (parabolicImages B i) := ⟨⟨_, D₀, rfl⟩⟩
    obtain ⟨n, hn⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := parabolicImages B i))
    let e : Fin (n + 1) ≃ parabolicImages B i :=
      (finCongr hn.symm).trans (Fintype.equivFin _).symm
    let chart (a : Fin (n + 1)) : LocalParabolic B i := Classical.choose (e a).2
    have hchart (a : Fin (n + 1)) : SubgroupFunctor.range (chart a).p = (e a).1 :=
      Classical.choose_spec (e a).2
    refine ⟨⟨n, chart, ?_, ?_⟩⟩
    · intro a b hab
      apply e.injective
      apply Subtype.val_injective
      change SubgroupFunctor.range (chart a).p = SubgroupFunctor.range (chart b).p at hab
      rw [← hchart, ← hchart]
      exact hab
    · intro P p l hp hl hi
      let s : parabolicImages B i := ⟨_, ⟨P, p, l, hp, hl, hi, hcov P p l hp hl hi⟩, rfl⟩
      refine ⟨e.symm s, ?_⟩
      rw [hchart, Equiv.apply_symm_apply]
  · intro D E V _ _ _ _ _ π dv _ H h q
    induction q using Quotient.inductionOn with
    | h g =>
      rw [D.weight_vertices π H h dv g, E.weight_vertices π H h dv g]
      unfold arthurWeight
      rw [D.range_vertex E π g]

end Langlands.Endoscopy.Weighted
