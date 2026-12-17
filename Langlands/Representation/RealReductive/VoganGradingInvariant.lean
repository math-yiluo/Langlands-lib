import Langlands.Representation.RealReductive.VoganGradingZero
import Langlands.Representation.RealReductive.CartanDerivedLie
import Langlands.Representation.RealReductive.CartanOrbitMinimum

/-! # Detecting fixed vectors in restricted root spaces -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open LieAlgebra Langlands.Shimura
open private involutionTraceForm_bracket_adjoint from
  Langlands.Representation.RealReductive.CartanOrbitMinimum
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
local notation "L" => R.lieAlgebra

namespace RealReductiveGroup

/-- Twice the projection onto the real compact Lie algebra. -/
def compactFold (R : RealReductiveGroup A G) : R.lieAlgebra →ₗ[ℝ] R.realKAlgebra :=
  (LinearMap.id + R.lieCartan).codRestrict _ CoefficientShift.add_lieCartan_mem_realKAlgebra

theorem lieCartan_bracket (x y : L) : R.lieCartan ⁅x,y⁆ = ⁅R.lieCartan x,R.lieCartan y⁆ := by
  change -R.daggerLie ⁅x,y⁆ = ⁅-R.daggerLie x,-R.daggerLie y⁆
  rw [R.daggerLie_lie,neg_lie,lie_neg,neg_neg,lie_skew]

theorem compactFold_bracket (X : R.realKAlgebra) (y : L) :
    R.compactFold ⁅X.val,y⁆ = ⁅X,R.compactFold y⁆ := by
  apply Subtype.ext
  change ⁅X.val,y⁆ + R.lieCartan ⁅X.val,y⁆ = ⁅X.val,y + R.lieCartan y⁆
  rw [lieCartan_bracket,R.mem_realKAlgebra_iff_lieCartan.mp X.property,lie_add]

theorem lieCartan_mem_derived {y : L} (hy : y ∈ derivedSeries ℝ (L) 1) :
    R.lieCartan y ∈ derivedSeries ℝ (L) 1 := by
  let f : (L) →ₗ⁅ℝ⁆ (L) := { R.lieCartan with map_lie' := by intro x y; exact R.lieCartan_bracket x y }
  apply LieIdeal.derivedSeries_map_le (f := f) 1
  exact LieIdeal.mem_map (f := f) hy

end RealReductiveGroup

namespace ParabolicPair
variable {P : ParabolicPair R} {α : Module.Dual ℝ P.splitPart}

/-- A nonzero restricted weight vector commuting with the compact
    centralizer of the split Lie algebra. -/
def HasCompactFixedVector (P : ParabolicPair R) (α : Module.Dual ℝ P.splitPart) : Prop :=
  ∃ y : L, (y : A) ∈ P.rootSpace α ∧ y ≠ 0 ∧
    ∀ X ∈ P.compactZeroSpace, ⁅X.val,y⁆ = 0

theorem compactFold_mem_zero {y : L} (hy : (y : A) ∈ P.rootSpace 0) :
    R.compactFold y ∈ P.compactZeroSpace := by
  have h := CoefficientShift.lieCartan_mem_rootSpace P hy
  rw [neg_zero] at h
  exact (P.rootSpace 0).add_mem hy h

theorem differential_bracket_zero (hp : P.IsMinimal) {μ : VoganCompactType.{u,v,w} R}
    (hm : μ.MeetsGradingBound.{0,0}) {X : R.realKAlgebra} (hX : X ∈ P.compactZeroSpace)
    (Y : R.realKAlgebra) : μ.compactDifferential ⁅X,Y⁆ = 0 := by
  let z : L := R.derivedLieProjection X.val
  have hz : z ∈ derivedSeries ℝ (L) 1 := (R.derivedLieProjection X.val).property
  have he (y : L) : ⁅y,X.val⁆ = ⁅y,z⁆ := by
    have h : ⁅y,X.val - z⁆ = 0 := (LieModule.mem_maxTrivSubmodule ℝ (L) (L) _).mp
      (R.sub_derivedLieProjection_mem_center X.val) y
    rwa [lie_sub,sub_eq_zero] at h
  have hz0 : (z : A) ∈ P.rootSpace 0 := by
    refine P.mem_rootSpace.mpr ⟨z.property,fun H => ?_⟩
    let y : L := ⟨H,P.splitPart_le H.property⟩
    have h : ⁅y,z⁆ = 0 := by rw [← he,← lie_skew,compactZeroSpace_lie hX (Y := y) H.property,neg_zero]
    rw [LinearMap.zero_apply,zero_smul]
    exact congrArg Subtype.val h
  have hd := differential_zero_of_compactZeroSpace hp (compactFold_mem_zero hz0)
    ((derivedSeries ℝ (L) 1).add_mem hz (R.lieCartan_mem_derived hz)) hm
  have hb : ⁅R.compactFold z,Y⁆ = (2 : ℝ) • ⁅X,Y⁆ := by
    rw [← lie_skew,← R.compactFold_bracket,← he,← lie_skew,map_neg,neg_neg,two_smul]
    apply Subtype.ext
    change ⁅X.val,Y.val⁆ + R.lieCartan ⁅X.val,Y.val⁆ = ⁅X.val,Y.val⁆ + ⁅X.val,Y.val⁆
    rw [R.mem_realKAlgebra_iff_lieCartan.mp (R.realKAlgebra.lie_mem X.property Y.property)]
  have h : μ.differentialLinear ⁅R.compactFold z,Y⁆ = 0 := by
    rw [show μ.differentialLinear _ = μ.compactDifferential ⁅R.compactFold z,Y⁆ from rfl,
      μ.differential_bracket,hd,zero_mul,mul_zero,sub_zero]
  rw [hb,map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (two_ne_zero' ℝ)

private theorem root_dual (f : Module.Dual ℝ (P.rootSpace α)) :
    ∃ y : P.rootSpace α, ∀ z : P.rootSpace α, involutionTraceForm R.dagger y z = f z := by
  let B := (involutionTraceForm R.dagger).restrict (P.rootSpace α)
  have hp (y : P.rootSpace α) (h : B y y = 0) : y = 0 := by
    apply Subtype.ext
    by_contra hn
    exact (involutionTraceForm_self_pos R.dagger_isPositive hn).ne' h
  have hn : B.Nondegenerate := ⟨fun y h => hp y (h y),fun y h => hp y (h y)⟩
  obtain ⟨y,hy⟩ := (B.toDual hn).surjective f
  exact ⟨y,fun z => DFunLike.congr_fun hy z⟩

set_option maxHeartbeats 500000 in
theorem hasCompactFixedVector_of_fold (hp : P.IsMinimal) {μ : VoganCompactType.{u,v,w} R}
    (hm : μ.MeetsGradingBound.{0,0}) {x : L} (hx : (x : A) ∈ P.rootSpace α)
    (hd : μ.compactDifferential (R.compactFold x) ≠ 0) : P.HasCompactFixedVector α := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ hd
  let j := (P.rootSpace α).subtype.codRestrict R.lieAlgebra.toSubmodule
    (fun z => (P.mem_rootSpace.mp z.property).1)
  let f := l ∘ₗ μ.differentialLinear ∘ₗ R.compactFold ∘ₗ j
  obtain ⟨u,hu⟩ := root_dual (P := P) (α := α) f
  let y : L := ⟨u,(P.mem_rootSpace.mp u.property).1⟩
  refine ⟨y,u.property,?_,fun X hX => ?_⟩
  · intro he
    have h : involutionTraceForm R.dagger (y : A) x = 1 := (hu ⟨x,hx⟩).trans hl
    rw [he,ZeroMemClass.coe_zero,map_zero,LinearMap.zero_apply] at h
    exact zero_ne_one h
  have hroot (z : L) (hz : (z : A) ∈ P.rootSpace α) : (⁅X.val,z⁆ : L).val ∈ P.rootSpace α := by
    have h := P.lie_mem_rootSpace (show (X.val : A) ∈ P.rootSpace 0 from hX) hz
    rwa [zero_add] at h
  have he (z : L) (hz : (z : A) ∈ P.rootSpace α) :
      involutionTraceForm R.dagger (y : A) (⁅X.val,z⁆ : L) = 0 := by
    rw [show involutionTraceForm R.dagger (y : A) (⁅X.val,z⁆ : L) = f ⟨_,hroot z hz⟩ from hu ⟨_,hroot z hz⟩]
    change l (μ.compactDifferential (R.compactFold ⁅X.val,z⁆)) = 0
    rw [R.compactFold_bracket,differential_bracket_zero hp hm hX,map_zero]
  have ha := involutionTraceForm_bracket_adjoint R X.val y ⁅X.val,y⁆
  have ht : R.daggerLie X.val = -X.val := Subtype.ext (R.mem_realKAlgebra.mp X.property)
  rw [ht,neg_lie,NegMemClass.coe_neg,map_neg,he _ (hroot y u.property),neg_zero] at ha
  apply Subtype.ext
  by_contra hn
  exact (involutionTraceForm_self_pos R.dagger_isPositive hn).ne' ha

end ParabolicPair
end Langlands.RealReductive
