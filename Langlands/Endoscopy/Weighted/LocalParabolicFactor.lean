import Langlands.Endoscopy.Weighted.LocalFaceIntegral
import Langlands.Endoscopy.Weighted.CentralizerAdjointPosition
import Langlands.Endoscopy.Weighted.CentralizerPositivityCentral
import Langlands.GroupScheme.IntegralModel.TorusCocharacterProof
import Langlands.GroupScheme.Dynamic.NestedDecomposition
import Langlands.GroupScheme.Dynamic.ClosedSubgroup

/-! # Integral cocharacters and the unipotent part of local chamber heights -/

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

namespace LocalParabolic
variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G} (P : LocalParabolic B i)

/-- An ambient cocharacter factoring through the parabolic acts trivially
on its characters by way of its unipotent subgroup inside the parabolic. -/
theorem height_unipotent_mul (τ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ P.P)
    {n : rationalPoints G} (hn : n ∈ (Dynamic.unipotent (τ ≫ P.p)).rationalPoints)
    (hp : n ∈ (rationalPoints.map P.p).range) (g : rationalPoints G) :
    P.height (n * g) = P.height g := by
  obtain ⟨a, rfl⟩ := hp
  have ha : a ∈ (Dynamic.unipotent τ).rationalPoints := by
    rw [Dynamic.unipotent_eq_comap_of_isClosedSubgroup τ P.p P.parabolic.isClosedSubgroup]
    exact hn
  obtain ⟨_, ⟨b, rfl⟩, k, hk, rfl⟩ := Set.eq_univ_iff_forall.mp P.covering g
  rw [← mul_assoc, ← map_mul, P.height_eq _ (a * b) (by rw [inv_mul_cancel_left]; exact hk),
    P.height_eq _ b (by rw [inv_mul_cancel_left]; exact hk), map_mul]
  have hz : rationalCharacterValuation M (rationalPoints.map P.retract a) = 1 := by
    apply Multiplicative.toAdd.injective
    apply AddMonoidHom.ext
    intro ψ
    rw [← rationalCharacterValuation_characterRestrict, rationalCharacterValuation_apply,
      rationalCharacterEval_eq_one_of_mem_unipotent _ τ ha, map_one]
    rfl
  unfold valuationHeight
  rw [map_mul, hz, one_mul]

theorem height_one : P.height 1 = 0 := by
  rw [P.height_eq 1 1 (by simp)]
  simp [valuationHeight]

end LocalParabolic

variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : LocalLevi π ρ S) (e : V ≃ₗ[ℝ] RealCocharacters D)

namespace LocalLevi

theorem exists_integral_direction (h : C.Integral) (ν : cocharacterLattice C.P.torus) :
    ∃ τ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ C.B.group,
      C.B.genericCocharacter τ = C.torusMap ν := by
  obtain ⟨T, j, hT, -, -, t, ht⟩ := h.torus
  let : Smooth T.toGrp.X.hom := hT.smooth
  let N : IntegralModel ↥𝒪[F] F C.P.torus.toGrp :=
    { group := T.toGrp
      affine := hT.isAffineHom
      genericIso :=
        { hom := CommGroupScheme.groupHom t.hom
          inv := CommGroupScheme.groupHom t.inv
          hom_inv_id := congrArg Additive.toMul t.hom_inv_id
          inv_hom_id := congrArg Additive.toMul t.inv_hom_id } }
  obtain ⟨τ, hτ⟩ := IntegralModel.torusModelCocharacter F C.P.torus.toGrp N hT
    (CommGroupScheme.groupHom ν)
  refine ⟨τ ≫ j, ?_⟩
  rw [IntegralModel.genericCocharacter, Dynamic.baseChangeCocharacter_comp, Category.assoc,
    ht, ← Category.assoc, hτ, torusMap]

/-- An integral direction for the given rational cocharacter in the model. -/
def modelVector (h : C.Integral) (ν : cocharacterLattice C.P.torus) :
    (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ C.B.group :=
  (C.exists_integral_direction h ν).choose

theorem generic_modelVector (h : C.Integral) (ν : cocharacterLattice C.P.torus) :
    C.B.genericCocharacter (C.modelVector h ν) = C.torusMap ν :=
  (C.exists_integral_direction h ν).choose_spec

theorem adjoint_position (h : C.Integral) (ν : cocharacterLattice C.P.torus) :
    Dynamic.AdjointIntegralPosition C.B.integralPoints (C.torusMap ν) := by
  rw [← C.generic_modelVector h ν]
  exact CentralizerAdjointPosition.adjointIntegralPosition_genericCocharacter C.B
    (C.B.isReductive_of_reductive_localField C.redG C.special) _

/-- Rational points of the unipotent radical cut out by a direction. -/
abbrev radical (ν : cocharacterLattice C.P.torus) : Subgroup (rationalPoints C.G) :=
  (Dynamic.unipotent (C.torusMap ν)).rationalPoints

variable (a : Fin (C.parabolics.n + 1))

theorem chart_factor (g : rationalPoints C.G) :
    ∃ m : rationalPoints C.M, ∃ n ∈ C.radical (C.chartVector a), ∃ k ∈ C.B.integralPoints,
      g = rationalPoints.map C.i m * n * k := by
  obtain ⟨_, ⟨b, rfl⟩, k, hk, rfl⟩ := Set.eq_univ_iff_forall.mp (C.parabolics.chart a).covering g
  let p := rationalPoints.map (C.parabolics.chart a).p b
  have hp : p ∈ (Dynamic.parabolic (C.torusMap (C.chartVector a))).rationalPoints := by
    rw [← C.chart_range]
    exact ⟨b, rfl⟩
  obtain ⟨z, hz, n, hn, he⟩ := Dynamic.exists_centralizer_mul_unipotent _ hp
  have hm : z ∈ (rationalPoints.map C.i).range := by
    change z ∈ (SubgroupFunctor.range C.i).rationalPoints
    rw [((C.centralizer_iff _).mpr (C.chart_zeros a)).2]
    exact hz
  obtain ⟨m, rfl⟩ := hm
  exact ⟨m, n, hn, k, hk, congrArg (· * k) he.symm⟩

theorem height_radical_mul {n : rationalPoints C.G} (hn : n ∈ C.radical (C.chartVector a))
    (g : rationalPoints C.G) :
    (C.parabolics.chart a).height (n * g) = (C.parabolics.chart a).height g := by
  let P := C.parabolics.chart a
  let τ := CommGroupScheme.groupHom (C.chartVector a) ≫ C.P.inclusion ≫ P.l
  have he : τ ≫ P.p = C.torusMap (C.chartVector a) := by
    unfold τ
    rw [Category.assoc, Category.assoc, P.inclusion]
    rfl
  refine P.height_unipotent_mul τ (he.symm ▸ hn) ?_ g
  change n ∈ (SubgroupFunctor.range (C.parabolics.chart a).p).rationalPoints
  rw [C.chart_range]
  exact Dynamic.unipotent_le_parabolic _ _ hn

theorem height_radical {n : rationalPoints C.G} (hn : n ∈ C.radical (C.chartVector a)) :
    (C.parabolics.chart a).height n = 0 := by
  simpa only [mul_one, LocalParabolic.height_one] using C.height_radical_mul a hn 1

end LocalLevi

namespace LocalLieFamily
variable {C e} (U : LocalLieFamily C e)
local notation "R" => InvariantCut.relativeRoots e ρ Set.univ
local notation "A" => inside e ρ S

/-- The common Levi translation cancels in the chamber difference. -/
theorem exists_neg_chamberHeight_sub (P Q : parabolics R A) (g : rationalPoints C.G) :
    ∃ n ∈ C.radical (C.chartVector (C.chamberEquiv e Q)),
      (-U.chamberHeight (C.chamberEquiv e) g) P.val -
        (-U.chamberHeight (C.chamberEquiv e) g) Q.val =
          -U.chamberHeight (C.chamberEquiv e) n P.val := by
  obtain ⟨m, n, hn, k, hk, rfl⟩ := C.chart_factor (C.chamberEquiv e Q) g
  refine ⟨n, hn, ?_⟩
  simp only [Pi.neg_apply, U.chamberHeight_apply, LocalParabolic.height_mul_of_mem_integralPoints
    _ _ hk, LocalParabolic.height_mul, C.height_radical _ hn, add_zero, map_add]
  apply Subtype.ext
  apply Subtype.ext
  simp only [Submodule.coe_sub, Submodule.coe_neg, insidePoint, Submodule.coe_add]
  abel

/-- Rank-one inequalities on the chamber radicals suffice for positivity at every point. -/
theorem positive_of_radical
    (h : ∀ P Q : parabolics R A, ∀ v : A, IsAdjacentAlong R A P.val Q.val v →
      ∀ n ∈ C.radical (C.chartVector (C.chamberEquiv e Q)),
        ∃ r : ℝ, 0 ≤ r ∧ -U.chamberHeight (C.chamberEquiv e) n P.val = r • v)
    (g : rationalPoints C.G) :
    IsPositiveOrthogonalSet R A (-U.chamberHeight (C.chamberEquiv e) g) := by
  intro P hP Q hQ v hv
  obtain ⟨n, hn, he⟩ := U.exists_neg_chamberHeight_sub ⟨P, hP⟩ ⟨Q, hQ⟩ g
  rw [he]
  exact h ⟨P, hP⟩ ⟨Q, hQ⟩ v hv n hn

end LocalLieFamily
end Langlands.Endoscopy.Weighted
