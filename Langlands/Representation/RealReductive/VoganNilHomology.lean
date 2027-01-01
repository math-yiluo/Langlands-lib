import Langlands.Representation.RealReductive.VoganParabolicResolution
import Langlands.Representation.RealReductive.VoganCoinvariantComplex
import Langlands.Representation.RealReductive.VoganNilDifferential
import Langlands.Representation.RealReductive.VoganStandardComposite

/-! # The first nonvanishing derived degree and nilradical homology -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean.HarishChandraPair ModuleRep ModuleCochainComplex
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)

/-- The nilradical as a stable ideal of the parabolic pair. -/
def nilIdeal : StableIdeal Q.parabolicPair :=
  ⟨Q.nilradical,Q.ad_mem_nilradical,Q.lie_mem_nilradical⟩

theorem trivial_standardInput (W : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair) :
    Q.nilIdeal.Trivial (Q.standardInput W) := by
  intro a ha x
  change Q.projection a = 0 at ha
  change W.Space at x
  change W.lieAction (Q.projection a) x + Q.nilModule.detDifferential a • x = (0 : W.Space)
  have h : Q.nilModule.detDifferential a = 0 := Q.nilDifferential_nil ⟨a,ha⟩
  rw [h,ha,map_zero,LinearMap.zero_apply,zero_smul,add_zero]

variable (X : ModuleRep.{v,u,max u w} R.harishChandraPair)

/-- Restrict an ambient module and resolve it on the parabolic pair. -/
abbrev standardResolution : TestResolution (X.restrictAlong Q.standardMap Q.standardMap_isGeometric) :=
  Q.parabolicResolution (X.restrictAlong Q.zuckermanMap Q.zuckermanMap_isGeometric)

/-- The nilradical coinvariants of the parabolic resolution. -/
def nilComplex := (Q.standardResolution X).coinvariantComplex Q.nilIdeal

abbrev nilHomology (n : ℕ) := (Q.nilComplex X).homology n

variable {n : ℕ} {Y : ModuleRep.{v,u,z} R.harishChandraPair}
  {W : ModuleRep.{v,u,max u w} Q.levi.group.harishChandraPair}
  {I : ModuleCochainComplex.{v,u,max u w} Q.parabolicPair}
  {J : ModuleCochainComplex.{v,u,max u w} R.harishChandraPair}

theorem first_standard_class (hi : I.IsInjectiveResolution (Q.standardInput W))
    (hj : I.IsRightAdjointComplex Q.standardMap J) (hy : J.IsCohomology n Y)
    (he : ∀ m < n, J.IsExactAt m) (f : X.arrows Y) (hf : f ≠ 0) :
    (Q.standardResolution X).HasNonzeroClassTo (Q.standardInput W) n := by
  have hc := hj.first_class Q.standardMap_isGeometric hi.1 hy he f hf
  exact (Q.standardResolution X).class_of_injective hi
    (Q.parabolicResolution_projective.{u,v,w,0} _) hc

/-- A test arrow in the first nonvanishing degree gives a nonzero arrow out of
nilradical homology if the lower homology can be separated from the input. -/
theorem first_nilHomology (hi : I.IsInjectiveResolution (Q.standardInput W))
    (hj : I.IsRightAdjointComplex Q.standardMap J) (hy : J.IsCohomology n Y)
    (he : ∀ m < n, J.IsExactAt m) (f : X.arrows Y) (hf : f ≠ 0)
    (hz : ∀ m < n, ∃ z : (Q.nilComplex X).ChainEnd,
      (∀ g : ((Q.nilComplex X).term n).arrows (Q.standardInput W),
        g.val.comp (z.op n).val = g.val) ∧
      ∀ x ∈ (Q.nilComplex X).cycles m, (z.op m).val x ∈ LinearMap.range ((Q.nilComplex X).d m)) :
    ∃ g : (Q.nilHomology X n).arrows (Q.standardInput W), g ≠ 0 :=
  (Q.first_standard_class X hi hj hy he f hf).homology (Q.trivial_standardInput W)
    (Q.parabolicResolution_projective.{u,v,w,0} _) hz

end Langlands.RealReductive.VoganThetaParabolic
