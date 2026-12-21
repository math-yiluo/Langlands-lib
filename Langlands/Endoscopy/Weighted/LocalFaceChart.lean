import Langlands.Endoscopy.Weighted.LocalParabolicFactor

/-! # Face parabolics and restriction of local heights -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Plancherel Nonstandard
open GMFamily InvariantCut
open scoped ValuativeRel CategoryTheory.MonObj

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : LocalLevi π ρ S) (e : V ≃ₗ[ℝ] RealCocharacters D)

namespace LocalLevi

/-- The rational parabolic and Levi of a torus direction, with Iwasawa covering. -/
structure FaceChart (ν : cocharacterLattice C.P.torus) where
  L : GroupScheme (Spec (CommRingCat.of F))
  i : L ⟶ C.G
  chart : LocalParabolic C.B i
  centralizer : (Dynamic.centralizer (C.torusMap ν)).IsRepresentedBy i
  parabolic : (Dynamic.parabolic (C.torusMap ν)).IsRepresentedBy chart.p

/-- An integral torus supplies charts also for singular directions. -/
def faceChart (h : C.Integral) (ν : cocharacterLattice C.P.torus) : C.FaceChart ν := by
  let W := Dynamic.rationalParabolicModel C.redG (C.torusMap ν)
  have hr : SubgroupFunctor.range (W.p ≫ C.B.genericIso.inv) =
      Dynamic.parabolic (Dynamic.baseChangeCocharacter (Spec.algebraMap ↥𝒪[F] F)
        (C.modelVector h ν)) := by
    have hp : (Dynamic.parabolic (C.B.genericCocharacter (C.modelVector h ν))).IsRepresentedBy
        W.p := by rw [C.generic_modelVector h ν]; exact W.parabolic_rep
    exact (hp.comp_iso C.B.genericIso.symm).2.trans
      (Dynamic.parabolic_eq_comap_of_iso _ C.B.genericIso).symm
  exact ⟨W.M, W.m ≫ W.p, LocalParabolic.ofCocharacter C.B C.redG C.special W.p W.m
    W.parabolic W.levi rfl (C.modelVector h ν) hr, W.centralizer_rep, W.parabolic_rep⟩

namespace FaceChart
variable {C} {ν : cocharacterLattice C.P.torus} (W : C.FaceChart ν)
    (hs : S ⊆ (C.direction ν).zeros)

include hs in
theorem levi_le : SubgroupFunctor.range C.i ≤ Dynamic.centralizer (C.torusMap ν) := by
  rw [((C.centralizer_iff _).mpr (C.chart_zeros 0)).2]
  exact C.centralizer_le _ _ (by rw [C.chart_zeros]; exact hs)

/-- The map from the original Levi into the Levi subgroup of a containing face. -/
def fromLevi : C.M ⟶ W.L := W.centralizer.liftOfLE C.i (levi_le hs)

theorem fromLevi_comp : W.fromLevi hs ≫ W.i = C.i :=
  W.centralizer.liftOfLE_comp _ _

variable (a : Fin (C.parabolics.n + 1))
    (ha : SubgroupFunctor.range (C.parabolics.chart a).p ≤ Dynamic.parabolic (C.torusMap ν))

include ha hs in
theorem height_radical_mul {n : rationalPoints C.G} (hn : n ∈ C.radical (C.chartVector a))
    (g : rationalPoints C.G) : W.chart.height (n * g) = W.chart.height g := by
  let τ := CommGroupScheme.groupHom (C.chartVector a) ≫ C.P.inclusion ≫ W.fromLevi hs ≫ W.chart.l
  have he : τ ≫ W.chart.p = C.torusMap (C.chartVector a) := by
    unfold τ
    rw [Category.assoc, Category.assoc, Category.assoc, W.chart.inclusion, W.fromLevi_comp]
    rfl
  refine W.chart.height_unipotent_mul τ (he.symm ▸ hn) ?_ g
  change n ∈ (SubgroupFunctor.range W.chart.p).rationalPoints
  rw [W.parabolic.2]
  apply ha _
  rw [C.chart_range]
  exact Dynamic.unipotent_le_parabolic _ _ hn

include ha in
/-- Evaluation on a character of the larger Levi is independent of the refinement. -/
theorem height_restrict (g : rationalPoints C.G) (χ : rationalCharacters W.L) :
    (C.parabolics.chart a).height g (characterRestrict (W.fromLevi hs) χ) =
      W.chart.height g χ := by
  obtain ⟨m, n, hn, k, hk, rfl⟩ := C.chart_factor a g
  rw [LocalParabolic.height_mul_of_mem_integralPoints _ _ hk,
    LocalParabolic.height_mul_of_mem_integralPoints _ _ hk, LocalParabolic.height_mul,
    C.height_radical a hn, add_zero]
  have hm : rationalPoints.map C.i m = rationalPoints.map W.i (rationalPoints.map (W.fromLevi hs) m) := by
    conv => lhs; rw [← W.fromLevi_comp hs]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have hz : W.chart.height n = 0 := by
    simpa only [mul_one, LocalParabolic.height_one] using W.height_radical_mul hs a ha hn 1
  rw [hm, W.chart.height_mul, hz, add_zero]
  simp only [valuationHeight, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,
    rationalCharacterValuation_characterRestrict]

local notation "R" => InvariantCut.relativeRoots e ρ Set.univ
local notation "A" => inside e ρ S

/-- Characters of a common face vanish on the chamber height of a point of the
other chamber radical. -/
theorem height_restrict_eq_zero (P Q : GMFamily.parabolics R A)
    (hp : (C.direction ν).positive e Set.univ ⊆ P.val)
    (hq : (C.direction ν).positive e Set.univ ⊆ Q.val)
    {n : rationalPoints C.G} (hn : n ∈ C.radical (C.chartVector (C.chamberEquiv e Q)))
    (χ : rationalCharacters W.L) :
    (C.parabolics.chart (C.chamberEquiv e P)).height n (characterRestrict (W.fromLevi hs) χ) = 0 := by
  rw [W.height_restrict hs _ ((C.chamberEquiv_le_iff e P ν).mpr hp),
    ← W.height_restrict hs _ ((C.chamberEquiv_le_iff e Q ν).mpr hq), C.height_radical _ hn]
  rfl

end FaceChart
end LocalLevi
end Langlands.Endoscopy.Weighted
