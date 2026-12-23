import Langlands.Endoscopy.Weighted.UnitRadical
import Langlands.Endoscopy.Weighted.UnitBlocks
import Langlands.Endoscopy.Weighted.LocalLeviBlock
import Langlands.Endoscopy.Weighted.LocalFaceRestriction

/-! # Chamber heights for a unit relative discriminant -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLieFamily
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard RationalLie
open InvariantCut GMFamily Plancherel MeasureTheory ActionOrbital QuotientIntegration Classical
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

attribute [local instance] affine_cell affine_cell_source finiteType_cell

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (h : C.Integral) (ν : cocharacterLattice C.P.torus)
    (hs : S ⊆ (C.direction ν).zeros) (b : RegularParameter π ρ S)

/-- The upper bound on the inverse relative discriminant factor in the
Levi of a face, tested on all rational classes of the parameter. -/
def FaceUnitRatio : Prop := ∀ c : LeviClasses (U.y b),
  lieDiscriminantFactor F (U.facePoint h ν hs b c) /
    lieDiscriminantFactor F ((U.family.data b).point c) ≤ 1

/-- Under the relative discriminant bound, the face Levi meets every
right integral coset in the support of the unit test. -/
theorem face_factor_of_unit (hr : U.FaceUnitRatio h ν hs b) (c : LeviClasses (U.y b))
    (g : rationalPoints C.G)
    (hg : (rationalAdjoint C.G).smul g⁻¹ ((U.family.data b).point c) ∈ lattice C.B) :
    ∃ z ∈ C.faceGroup ν, ∃ k ∈ C.B.integralPoints, g = z * k := by
  obtain ⟨l, t, ht, k, hk, rfl⟩ :=
    (cellDecomposition C.B (C.modelVector h ν) C.redG C.special).factor g
  have ht' : t ∈ C.B.integralPoints := by
    refine (U.facePoint_cell h ν hs b c).integral_of_factor ?_ l ⟨t, ht⟩ hk ?_
    · rw [U.facePoint_image]
      exact hr c
    · rw [U.facePoint_image]
      exact hg
  refine ⟨_, ?_, t * k, C.B.integralPoints.mul_mem ht' hk, mul_assoc _ _ _⟩
  rw [← C.faceGroup_range ν h]
  exact ⟨l, rfl⟩

/-- For the original Levi it suffices to test a single chamber. -/
def UnitRatio (b : RegularParameter π ρ S) : Prop :=
  U.FaceUnitRatio h (C.chartVector 0) (C.chart_zeros 0).ge b

theorem levi_factor_of_unit (hr : U.UnitRatio h b) (c : LeviClasses (U.y b))
    (g : rationalPoints C.G)
    (hg : (rationalAdjoint C.G).smul g⁻¹ ((U.family.data b).point c) ∈ lattice C.B) :
    ∃ m : rationalPoints C.M, ∃ k ∈ C.B.integralPoints, g = rationalPoints.map C.i m * k := by
  obtain ⟨z, hz, k, hk, rfl⟩ := U.face_factor_of_unit h _ _ b hr c g hg
  have hm : z ∈ (rationalPoints.map C.i).range := by
    change z ∈ (SubgroupFunctor.range C.i).rationalPoints
    rw [((C.centralizer_iff _).mpr (C.chart_zeros 0)).2]
    exact hz
  obtain ⟨m, rfl⟩ := hm
  exact ⟨m, k, hk, rfl⟩

local notation "R" => relativeRoots e ρ Set.univ
local notation "A" => inside e ρ S

theorem chamberHeight_of_unit (hr : U.UnitRatio h b) (c : LeviClasses (U.y b))
    (g : rationalPoints C.G)
    (hg : (rationalAdjoint C.G).smul g⁻¹ ((U.family.data b).point c) ∈ lattice C.B) :
    ∃ y, ∀ P ∈ parabolics R A, U.chamberHeight (C.chamberEquiv e) g P = y := by
  obtain ⟨m, k, hk, rfl⟩ := U.levi_factor_of_unit h b hr c g hg
  refine ⟨insidePoint e ρ S (LeviHeight.lift C.P C.L ρ e U.height (valuationHeight C.M m)),
    fun P hP => ?_⟩
  rw [U.chamberHeight_apply _ _ ⟨P, hP⟩, LocalParabolic.height_mul_of_mem_integralPoints _ _ hk]
  congr 2
  simpa only [mul_one, LocalParabolic.height_one, add_zero] using
    (C.parabolics.chart (C.chamberEquiv e ⟨P, hP⟩)).height_mul m 1

variable (χ : LeviClasses (U.y b) → ℂ)

theorem mem_lattice_of_localBlock_ne_zero (c : LeviClasses (U.y b))
    (t : (U.localBlock b χ).X c) (ht : (U.localBlock b χ).f c t ≠ 0) :
    t.out⁻¹ • (U.family.data b).point c ∈ lattice C.B := by
  by_contra hn
  apply ht
  change χ c * ((lieDiscriminantFactor F ((U.family.data b).point c) : ℂ) *
    orbitFunction _ ((U.family.data b).point c) (unitTest (lattice C.B)) t) = 0
  rw [← Quotient.out_eq t]
  change χ c * (_ * unitTest (lattice C.B) (t.out⁻¹ • (U.family.data b).point c)) = 0
  simp [unitTest, hn]

theorem constantHeights_of_unit (hr : U.UnitRatio h b) :
    (U.localBlock b χ).ConstantHeights R := by
  intro c
  filter_upwards with t ht
  exact U.chamberHeight_of_unit h b hr c t.out (U.mem_lattice_of_localBlock_ne_zero b χ c t ht)

theorem leviBlock_value_of_unit (hr : U.UnitRatio h b)
    (hd : LeviDirections ρ S) (he : InvariantFrame ρ e) (L : C.invariantCut.Interval) :
    (U.leviBlock h hd he b χ).value L = if L = ⊥ then (U.localBlock b χ).mass else 0 :=
  (U.leviBlock h hd he b χ).value_of_constant (U.constantHeights_of_unit h b χ hr) L

end Langlands.Endoscopy.Weighted.LocalLieFamily
