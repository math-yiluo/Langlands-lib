import Langlands.Endoscopy.Weighted.BaseLeviCount

/-! # Counting a single integral orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration TopologicalSpace
open Nonstandard SimultaneousTransfer RationalLie ActionOrbital GeometricLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal

universe u v w i j k
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000

variable {F : Type u} [Field F]

namespace LieSumData
variable (D : LieSumData F) (K : OpenSubgroup D.G) (c : D.C)

/-- A single integral orbit in the class `c`, with every compact subgroup
of the stabilizer of an integral translate contained in the unit group. -/
structure SingleOrbit : Prop where
  exists_mem : ∃ g : D.G, g⁻¹ • D.point c ∈ D.U
  class_eq : ∀ d : D.C, ∀ g : D.G, g⁻¹ • D.point d ∈ D.U → d = c
  transitive : ∀ g h : D.G, g⁻¹ • D.point c ∈ D.U → h⁻¹ • D.point c ∈ D.U →
    ∃ k ∈ K, k • (g⁻¹ • D.point c) = h⁻¹ • D.point c
  bounded : ∀ g : D.G, g⁻¹ • D.point c ∈ D.U → ∀ J : Subgroup D.G,
    IsCompact (J : Set D.G) → J ≤ stabilizer D.G (g⁻¹ • D.point c) → J ≤ K.toSubgroup

namespace SingleOrbit
variable {D K c} (A : D.SingleOrbit K c)

include A in
theorem doubleCoset_eq {g h : D.G} (hg : g⁻¹ • D.point c ∈ D.U) (hh : h⁻¹ • D.point c ∈ D.U) :
    DoubleCoset.mk (stabilizer D.G (D.point c)) K.toSubgroup g =
      DoubleCoset.mk (stabilizer D.G (D.point c)) K.toSubgroup h := by
  obtain ⟨k, hk, he⟩ := A.transitive g h hg hh
  refine DoubleCoset.eq.mpr ⟨h * (k * g⁻¹), mem_stabilizer_iff.mpr ?_, k⁻¹, K.inv_mem hk, by group⟩
  rw [mul_smul, mul_smul, he, smul_inv_smul]

include A in
theorem index_one {g : D.G} (hg : g⁻¹ • D.point c ∈ D.U)
    (T : Subgroup (stabilizer D.G (D.point c)))
    (ht : IsCompact (T : Set (stabilizer D.G (D.point c)))) :
    (cosetStabilizer D.G (stabilizer D.G (D.point c)) K.toSubgroup g).relIndex T = 1 := by
  let H := stabilizer D.G (D.point c)
  let j : H →* D.G := (MulAut.conj g⁻¹).toMonoidHom.comp H.subtype
  have hj (x : H) : j x = g⁻¹ * x.val * g := by simp [j]
  have hc : IsCompact (T.map j : Set D.G) := by
    have h : Continuous j := by
      simp_rw [show (j : H → D.G) = fun x => g⁻¹ * x.val * g from funext hj]
      fun_prop
    exact ht.image h
  have hs : T.map j ≤ stabilizer D.G (g⁻¹ • D.point c) := by
    rintro _ ⟨x, _, rfl⟩
    rw [mem_stabilizer_iff, hj, mul_smul, smul_inv_smul, mul_smul, mem_stabilizer_iff.mp x.property]
  apply Subgroup.relIndex_eq_one.mpr
  exact fun t h => A.bounded g hg _ hc hs (show j t ∈ T.map j from ⟨_, h, rfl⟩)

include A in
theorem count_one (hs : ∀ k ∈ K, ∀ x ∈ D.U, k • x ∈ D.U)
    (T : Subgroup (stabilizer D.G (D.point c)))
    (ht : IsCompact (T : Set (stabilizer D.G (D.point c)))) : D.cosetCount c K T = 1 := by
  obtain ⟨g, hg⟩ := A.exists_mem
  let H := stabilizer D.G (D.point c)
  let d : DoubleCoset.Quotient (H : Set D.G) (K : Set D.G) := DoubleCoset.mk H K.toSubgroup g
  have hd : d.out⁻¹ • D.point c ∈ D.U := by
    obtain ⟨x, hx, k, hk, he⟩ := DoubleCoset.mk_out_eq_mul H K.toSubgroup g
    change d.out = _ at he
    rw [he, mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, mem_stabilizer_iff.mp (H.inv_mem hx)]
    exact hs _ (K.inv_mem hk) _ hg
  dsimp only [cosetCount]
  refine (tsum_eq_single d ?_).trans ?_
  · intro d' hn
    have h : d'.out⁻¹ • D.point c ∉ D.U := fun h' =>
      hn ((DoubleCoset.out_eq' d').symm.trans (A.doubleCoset_eq h' hg))
    rw [Set.indicator_of_notMem h, zero_mul]
  · rw [Set.indicator_of_mem hd, A.index_one hd T ht, Nat.cast_one, one_mul]

include A in
theorem count_zero {d : D.C} (h : d ≠ c) (T : Subgroup (stabilizer D.G (D.point d))) :
    D.cosetCount d K T = 0 := by
  dsimp only [cosetCount]
  refine Eq.trans (tsum_congr (g := fun _ => (0 : ℝ≥0∞)) ?_) tsum_zero
  intro e
  rw [Set.indicator_of_notMem (fun he => h (A.class_eq d e.out he)), zero_mul]

end SingleOrbit
end LieSumData

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace RationalLie.CellRow
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {M : IntegralModel ↥𝒪[F] F G}
    {ξ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group}
    (B : CellRow.{u,i,j,k} M ξ)

local notation "j₀" => M.cellLeviHom ξ
local notation "K₀" => CentralizerArrangement.unitOn M (j₀) (M.cellLeviHom_closed ξ)

def SingleOrbit (c : B.C) : Prop := B.row.SingleOrbit ⟨(K₀).K, (K₀).isOpen⟩ c

theorem cosetCount_one {m : B.row.Measures} (hs : m.Standard) {c : B.C} (h : B.SingleOrbit c) :
    B.cosetCount hs c = 1 := by
  apply LieSumData.SingleOrbit.count_one h _ _ (hs c).choose_spec.1
  intro k hk x hx
  have hm : rationalPoints.map (j₀) k ∈ M.integralPoints := hk
  change Lie.targetMapLieHom (j₀) F ((k : rationalPoints (M.cellLevi ξ)) •
    (x : Space (M.cellLevi ξ))) ∈ lattice M
  rw [← LeviDescentActual.smul_targetMapLieHom, smul_mem_lattice M hm]
  exact hx

theorem cosetCount_zero {m : B.row.Measures} (hs : m.Standard) {c d : B.C}
    (h : B.SingleOrbit c) (hd : d ≠ c) : B.cosetCount hs d = 0 :=
  LieSumData.SingleOrbit.count_zero h hd _

end RationalLie.CellRow

namespace LocalLieFamily
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (h : C.Integral) (hs : U.Standard)
    (b : RegularParameter π ρ S) (χ : LeviClasses (U.y b) → ℂ)

local notation "R₀" => U.faceRow h (C.chartVector 0) (Eq.ge (C.chart_zeros 0)) b

/-- The single-orbit criterion in the cell realizing the base Levi. -/
def SingleBaseOrbit (c : LeviClasses (U.y b)) : Prop := (R₀).SingleOrbit c

include hs in
theorem baseCount_of_single {c : LeviClasses (U.y b)} (ho : U.SingleBaseOrbit h b c) :
    U.baseCount h hs b χ = χ c := by
  let := (U.orbit b).finite
  let := Fintype.ofFinite (LeviClasses (U.y b))
  have hm := U.faceMeasures_standard h (C.chartVector 0) (Eq.ge (C.chart_zeros 0)) b hs
  unfold baseCount
  rw [Finset.sum_eq_single c]
  · rw [(R₀).cosetCount_one hm ho, ENNReal.toReal_one, Complex.ofReal_one, mul_one]
  · intro d _ hd
    rw [(R₀).cosetCount_zero hm ho hd, ENNReal.toReal_zero, Complex.ofReal_zero, mul_zero]
  · simp

end LocalLieFamily
end Langlands.Endoscopy.Weighted
