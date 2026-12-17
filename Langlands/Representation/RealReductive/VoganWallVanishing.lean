import Langlands.Representation.RealReductive.VoganGradingWall

/-! # Vanishing on compact directions along a restricted root wall -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
local notation "L" => R.lieAlgebra

namespace RealReductiveGroup

theorem lieCartan_twice (y : L) : R.lieCartan (R.lieCartan y) = y := by
  apply Subtype.ext
  simp only [coe_lieCartan,map_neg,R.dagger.apply_apply,neg_neg]

theorem compactFold_lieCartan (y : L) : R.compactFold (R.lieCartan y) = R.compactFold y := by
  apply Subtype.ext
  change R.lieCartan y + R.lieCartan (R.lieCartan y) = y + R.lieCartan y
  rw [lieCartan_twice,add_comm]

theorem bracket_compactFold (x y : L) : ⁅R.compactFold x,R.compactFold y⁆ =
    R.compactFold ⁅x,y⁆ + R.compactFold ⁅x,R.lieCartan y⁆ := by
  rw [← compactFold_bracket]
  change R.compactFold ⁅x + R.lieCartan x,y⁆ = _
  rw [add_lie,map_add,← compactFold_lieCartan ⁅R.lieCartan x,y⁆,lieCartan_bracket,lieCartan_twice]

end RealReductiveGroup

/-- The compact differential after adding a vector to its Cartan involute. -/
def VoganCompactType.foldDifferential (μ : VoganCompactType.{u,v,w} R) :
    (L) →ₗ[ℝ] Module.End ℂ μ.module.Space := μ.differentialLinear.comp R.compactFold

namespace ParabolicPair
variable {P : ParabolicPair R} {α : Module.Dual ℝ P.splitPart} {μ : VoganCompactType.{u,v,w} R}

private theorem fold_zero (hp : P.IsMinimal) (hm : μ.MeetsGradingBound.{0,0}) {y : L}
    (hy : (y : A) ∈ P.rootSpace 0) (hd : y ∈ derivedSeries ℝ (L) 1) : μ.foldDifferential y = 0 :=
  differential_zero_of_compactZeroSpace hp (compactFold_mem_zero hy)
    ((derivedSeries ℝ (L) 1).add_mem hd (R.lieCartan_mem_derived hd)) hm

private theorem fold_double_zero (hp : P.IsMinimal) (ha : P.IsRoot α)
    (hm : μ.MeetsGradingBound.{0,0}) (hn : ¬ P.HasCompactFixedVector α) {y : L}
    (hy : (y : A) ∈ P.rootSpace ((2 : ℝ) • α)) : μ.foldDifferential y = 0 := by
  obtain ⟨E,F,hE,hF,rfl⟩ := P.double_root_bracket hp ha (Y := y) hy
  have he : μ.compactDifferential (R.compactFold E) = 0 := by
    by_contra h
    exact hn (hasCompactFixedVector_of_fold hp hm hE h)
  have h0 := P.lie_mem_rootSpace hE (CoefficientShift.lieCartan_mem_rootSpace P hF)
  rw [add_neg_cancel] at h0
  have hd : ⁅E,R.lieCartan F⁆ ∈ derivedSeries ℝ (L) 1 :=
    (derivedSeries ℝ (L) 1).lie_mem (R.lieCartan_mem_derived (P.root_mem_derived ha.1 hF))
  have hb : μ.differentialLinear ⁅R.compactFold E,R.compactFold F⁆ = 0 := by
    change μ.compactDifferential _ = _
    rw [μ.differential_bracket,he,zero_mul,mul_zero,sub_zero]
  rw [R.bracket_compactFold,map_add] at hb
  change μ.foldDifferential ⁅E,F⁆ + μ.foldDifferential ⁅E,R.lieCartan F⁆ = 0 at hb
  rwa [fold_zero hp hm h0 hd,add_zero] at hb

/-- In the absence of a fixed vector at the reduced root, the grading bound kills
    the compact derived directions centralizing its wall. -/
theorem differential_zero_of_no_fixed (hp : P.IsMinimal) (ha : P.IsReducedRoot α)
    (hn : ¬ P.HasCompactFixedVector α) (hm : μ.MeetsGradingBound.{0,0}) (X : R.realKAlgebra)
    (hc : ∀ H : P.splitPart, α H = 0 → Commute ((X : L) : A) H)
    (hd : X.val ∈ derivedSeries ℝ (L) 1) : μ.compactDifferential X = 0 := by
  obtain ⟨H,hh⟩ := exists_genericWallPoint ha.1.1
  obtain ⟨z,u,v,s,t,hz,hu,hv,hs,ht,he⟩ := hh.decompose hp ha (y := X.val) (hc H hh.1).symm
  let I := derivedSeries ℝ (L) 1
  have hb : (2 : ℝ) • α ≠ 0 := smul_ne_zero (two_ne_zero' ℝ) ha.1.1
  have dz : z ∈ I := by
    have e : z = X.val - (s + R.lieCartan t) - (u + R.lieCartan v) := by
      rw [he,add_sub_cancel_right,add_sub_cancel_right]
    rw [e]
    exact I.sub_mem (I.sub_mem hd (I.add_mem (P.root_mem_derived hb hs)
      (R.lieCartan_mem_derived (P.root_mem_derived hb ht)))) (I.add_mem
        (P.root_mem_derived ha.1.1 hu) (R.lieCartan_mem_derived (P.root_mem_derived ha.1.1 hv)))
  have f {y : L} (hy : (y : A) ∈ P.rootSpace α) : μ.foldDifferential y = 0 := by
    by_contra h
    exact hn (hasCompactFixedVector_of_fold hp hm hy h)
  have g (y : L) : μ.foldDifferential (R.lieCartan y) = μ.foldDifferential y := by
    simp only [VoganCompactType.foldDifferential,LinearMap.comp_apply,R.compactFold_lieCartan]
  have h : μ.foldDifferential X.val = 0 := by
    rw [he,map_add,map_add,map_add,map_add,g,g,fold_zero hp hm hz dz,f hu,f hv,
      fold_double_zero hp ha.1 hm hn hs,fold_double_zero hp ha.1 hm hn ht]
    simp only [add_zero]
  have hx : R.compactFold X.val = (2 : ℝ) • X := by
    rw [two_smul]
    apply Subtype.ext
    change X.val + R.lieCartan X.val = X.val + X.val
    rw [R.mem_realKAlgebra_iff_lieCartan.mp X.property]
  change μ.differentialLinear (R.compactFold X.val) = 0 at h
  rw [hx,map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (two_ne_zero' ℝ)

end ParabolicPair
end Langlands.RealReductive
