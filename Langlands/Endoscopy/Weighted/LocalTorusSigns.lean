import Langlands.Endoscopy.Weighted.LocalTorusDirections
import Langlands.Endoscopy.Weighted.LocalModelParabolics
import Langlands.GroupScheme.Rational.RationalCocharacterParabolicModels
import Langlands.GroupScheme.Rational.CentralizerRootSupport
import Langlands.GroupScheme.Rational.RelativeRootSignInclusionsProof
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Root signs and rational parabolics on the common torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLevi

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard InvariantCut
open scoped ValuativeRel CategoryTheory.MonObj

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I} (C : LocalLevi π ρ S)
local notation "K" => SeparableClosure F
local notation "b" => algebraBaseMap F K
local notation "B" => GroupScheme.baseChange b

private theorem le_iff_baseChange {H : GroupScheme (Spec (CommRingCat.of F))}
    {U W : SubgroupFunctor C.G} {j : H ⟶ C.G} (hj : W.IsRepresentedBy j) :
    U ≤ W ↔ U.baseChange b ≤ W.baseChange b := by
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc F K
  let : Mono j.hom.hom := hj.1
  rw [← hj.2]
  exact (SubgroupFunctor.baseChange_le_range_iff b j).symm

variable (ν ξ : cocharacterLattice C.P.torus)

/-- Zero-root inclusion gives centralizer inclusion over the ground field. -/
theorem centralizer_le (h : (C.direction ν).zeros ⊆ (C.direction ξ).zeros) :
    Dynamic.centralizer (C.torusMap ν) ≤ Dynamic.centralizer (C.torusMap ξ) := by
  rw [C.le_iff_baseChange (Dynamic.rationalParabolicModel C.redG (C.torusMap ξ)).centralizer_rep]
  simp only [torusMap, ← Dynamic.centralizer_baseChange, Dynamic.baseChangeCocharacter_comp,
    ← cocharacterLattice.groupHom_baseChange_dynamic]
  let : Smooth ((B).obj C.G).X.hom := C.Q.isConnectedReductive.smooth
  let : ConnectedSpace ((B).obj C.G).X.left := C.Q.isConnectedReductive.connectedSpace
  let : IsAffineHom ((B).obj C.G).X.hom := C.Q.isConnectedReductive.isAffineHom
  apply dynamicCentralizer_le_of_root_zero_imp dynamicConnected C.P.isSplitTorus
  rw [relativeRoots_eq_roots, C.ambient_roots]
  rintro _ ⟨i, rfl⟩ hi
  exact h (show i ∈ (C.direction ν).zeros from hi)

/-- Nonnegative-root inclusion detects parabolic inclusion over the ground field. -/
theorem parabolic_le_iff :
    Dynamic.parabolic (C.torusMap ν) ≤ Dynamic.parabolic (C.torusMap ξ) ↔
      ∀ i, 0 ≤ (C.direction ν).z (D.datum.root i) →
        0 ≤ (C.direction ξ).z (D.datum.root i) := by
  rw [C.le_iff_baseChange (Dynamic.rationalParabolicModel C.redG (C.torusMap ξ)).parabolic_rep]
  simp only [torusMap, ← Dynamic.parabolic_baseChange, Dynamic.baseChangeCocharacter_comp,
    ← cocharacterLattice.groupHom_baseChange_dynamic]
  rw [(relativeRootSignInclusions K _ C.Q.isConnectedReductive _ _
    (C.geometric_maximal.isMaximalSplitTorus C.P.isSplitTorus) _ _).1,
    relativeRoots_eq_roots, C.ambient_roots]
  constructor
  · exact fun h i => h _ ⟨i, rfl⟩
  · rintro h _ ⟨i, rfl⟩
    exact h i

/-- Inclusion of parabolics reverses inclusion of their positive root sets. -/
theorem parabolic_le_iff_positive {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D) :
    Dynamic.parabolic (C.torusMap ν) ≤ Dynamic.parabolic (C.torusMap ξ) ↔
      (C.direction ξ).positive e Set.univ ⊆ (C.direction ν).positive e Set.univ := by
  rw [C.parabolic_le_iff]
  have hn (i : D.I) : D.datum.root (D.datum.reflectionPerm i i) = -D.datum.root i :=
    D.datum.root_eq_neg_iff.mpr rfl
  constructor
  · intro h r hr
    obtain ⟨i, -, rfl⟩ := (mem_relativeRoots e).mp (GMFamily.mem_posSet_iff.mp hr).1
    rw [Direction.mem_positive _ _ (Set.mem_univ i)] at hr ⊢
    have hi := h (D.datum.reflectionPerm i i)
    rw [hn, map_neg, map_neg] at hi
    omega
  · intro h i
    let k := D.datum.reflectionPerm i i
    have hi : 0 < (C.direction ξ).z (D.datum.root k) →
        0 < (C.direction ν).z (D.datum.root k) :=
      fun ht => ((C.direction ν).mem_positive e (Set.mem_univ k)).mp
        (h (((C.direction ξ).mem_positive e (Set.mem_univ k)).mpr ht))
    rw [show D.datum.root k = _ from hn i, map_neg, map_neg] at hi
    omega

/-- Every rational parabolic chart admits a direction in the given torus
whose centralizer is the original embedded Levi. -/
theorem chart_direction (A : LocalParabolic C.B C.i) :
    ∃ ν : cocharacterLattice C.P.torus,
      SubgroupFunctor.range A.p = Dynamic.parabolic (C.torusMap ν) ∧
      (Dynamic.centralizer (C.torusMap ν)).IsRepresentedBy C.i := by
  have hi : IsClosedSubgroup C.i :=
    A.inclusion ▸ A.levi.isClosedSubgroup.comp A.parabolic.isClosedSubgroup
  let : Smooth C.M.X.hom := C.redM.smooth
  have hm := IsMaximalTorus.of_comp hi C.maximal
  obtain ⟨χ, hχ⟩ := (parabolicDynamic F C.G C.redG A.P A.p A.parabolic.isClosedSubgroup).mp
    A.parabolic
  obtain ⟨ψ, hψ, hp⟩ := A.levi.exists_centralCocharacter_of_dynamicParabolic C.redG χ
    ⟨A.parabolic.isClosedSubgroup.mono_overHom, hχ⟩
  have hc := A.levi.centralizer_eq_of_dynamicParabolic C.redG ψ hp
  obtain ⟨τ, ht⟩ := hψ.exists_factor_of_isMaximalTorus isSplitTorus_gm.isTorus hm
  have he : C.torusMap (Additive.ofMul τ) = ψ ≫ A.l ≫ A.p := by
    change τ ≫ C.P.inclusion ≫ C.i = _
    rw [← Category.assoc, ht, A.inclusion]
  refine ⟨Additive.ofMul τ, ?_⟩
  rw [he, hc, A.inclusion]
  exact ⟨by rw [A.inclusion] at hp; exact hp.2, hi.mono_overHom, rfl⟩

theorem centralizer_iff :
    (Dynamic.centralizer (C.torusMap ν)).IsRepresentedBy C.i ↔ (C.direction ν).zeros = S := by
  refine ⟨C.zeros_of_centralizer ν, fun h => ?_⟩
  obtain ⟨τ, -, ht⟩ := C.chart_direction (C.parabolics.chart 0)
  have he := h.trans (C.zeros_of_centralizer τ ht).symm
  rw [le_antisymm (C.centralizer_le ν τ he.le) (C.centralizer_le τ ν he.ge)]
  exact ht

include C in
theorem invariantCut : InvariantCut ρ S := by
  obtain ⟨τ, -, ht⟩ := C.chart_direction (C.parabolics.chart 0)
  exact (C.zeros_of_centralizer τ ht) ▸ (C.direction τ).cut

theorem exists_chart (hz : (C.direction ν).zeros = S) :
    ∃ a, SubgroupFunctor.range (C.parabolics.chart a).p = Dynamic.parabolic (C.torusMap ν) := by
  let N := fixedLeviParabolicModel C.redG (C.torusMap ν) ((C.centralizer_iff ν).mpr hz)
  obtain ⟨a, ha⟩ := C.parabolics.complete N.P N.p N.l N.parabolic N.levi N.comp
  exact ⟨a, ha.trans N.parabolic_rep.2⟩

end Langlands.Endoscopy.Weighted.LocalLevi
