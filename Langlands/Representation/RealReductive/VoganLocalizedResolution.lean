import Langlands.Representation.RealReductive.VoganLocalizedInjective
import Langlands.Representation.RealReductive.Vogan.CoinductionKernels

/-! # Injective resolutions with an invertible weight operator -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair.WeightDenominator
open ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  (D : WeightDenominator P)

/-- An arrow in a pair module resolution with invertible denominator. -/
structure Arrow where
  source : ModuleRep.{u,v,max u v w} P
  target : ModuleRep.{u,v,max u v w} P
  f : source.Space →ₗ[ℂ] target.Space
  inter : source.Intertwines target f
  src : Function.Bijective (source.lieAction D.Y)
  tgt : Function.Bijective (target.lieAction D.Y)

namespace Arrow
variable {D} (s : Arrow.{u,v,w} D)

abbrev Quot := s.target.Space ⧸ LinearMap.range s.f

def inv : Module.End ℂ s.target.Space :=
  (LinearEquiv.ofBijective _ s.tgt).symm.toLinearMap

theorem inv_apply (x : s.target.Space) : s.inv (s.target.lieAction D.Y x) = x :=
  (LinearEquiv.ofBijective _ s.tgt).symm_apply_apply x

theorem inv_mem (n : ℕ) (x : s.target.Space) (hx : x ∈ LinearMap.range s.f) :
    (s.inv ^ n) x ∈ LinearMap.range s.f := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,rfl⟩ := s.src.2 y
    have he : s.f (s.source.lieAction D.Y z) = s.target.lieAction D.Y (s.f z) := s.inter.2 D.Y z
    rw [pow_succ',Module.End.mul_apply,← hy,he,s.inv_apply]
    exact LinearMap.mem_range_self _ _

/-- A sequence of quotient maps after applying the inverse operator. -/
def coefficients : s.target.Space →ₗ[ℂ] (ℕ → s.Quot) :=
  LinearMap.pi fun n => (LinearMap.range s.f).mkQ.comp (s.inv ^ n)

theorem compatible : D.Compatible s.Quot s.target s.coefficients := by
  intro n x
  change (LinearMap.range s.f).mkQ ((s.inv ^ (n+1)) (s.target.lieAction D.Y x)) =
    (LinearMap.range s.f).mkQ ((s.inv ^ n) x)
  rw [pow_succ,Module.End.mul_apply,s.inv_apply]

abbrev next : Arrow.{u,v,w} D where
  source := s.target
  target := D.fractionCofree s.Quot
  f := D.lift s.compatible
  inter := D.lift_intertwines s.compatible
  src := s.tgt
  tgt := D.fractionCofree_bijective s.Quot

theorem next_injective : s.next.target.IsInjective := D.fractionCofree_injective s.Quot

theorem exact : LinearMap.range s.f = LinearMap.ker s.next.f := by
  have he : (D.eval s.Quot).comp s.next.f = s.coefficients := D.eval_lift s.compatible
  refine le_antisymm (LinearMap.range_le_ker_iff.mpr ?_) ?_
  · apply D.eval_ext s.Quot (s.next.inter.comp s.inter) (intertwines_zero _ _)
    rw [← LinearMap.comp_assoc,he,LinearMap.comp_zero]
    apply LinearMap.ext
    intro x
    funext n
    change (s.inv ^ n) (s.f x) ∈ LinearMap.ker (LinearMap.range s.f).mkQ
    rw [Submodule.ker_mkQ]
    exact s.inv_mem _ _ (LinearMap.mem_range_self _ _)
  · intro y hy
    have h : s.coefficients y = 0 := by rw [← he,LinearMap.comp_apply,LinearMap.mem_ker.mp hy,map_zero]
    have h0 : (LinearMap.range s.f).mkQ ((s.inv ^ 0) y) = 0 := congrFun h 0
    rw [pow_zero,Module.End.one_apply] at h0
    have hz := LinearMap.mem_ker.mpr h0
    rwa [Submodule.ker_mkQ] at hz

end Arrow

variable (X : ModuleRep.{u,v,max u v w} P) (hX : Function.Bijective (X.lieAction D.Y))

def step : ℕ → Arrow.{u,v,w} D
  | 0 => ⟨X,X,0,intertwines_zero _ _,hX,hX⟩
  | n+1 => (step n).next

/-- An injective resolution preserving bijectivity of the designated action. -/
def resolution : ModuleCochainComplex.{u,v,max u v w} P where
  term n := (D.step X hX (n+1)).target
  d n := (D.step X hX (n+2)).f
  d_intertwines n := (D.step X hX (n+2)).inter
  d_comp_d n := LinearMap.range_le_ker_iff.mp (D.step X hX (n+2)).exact.le

theorem isInjectiveResolution : (D.resolution X hX).IsInjectiveResolution X := by
  refine ⟨fun n => (D.step X hX n).next_injective,(D.step X hX 1).f,
    (D.step X hX 1).inter,?_,(D.step X hX 1).exact,fun n => (D.step X hX (n+2)).exact⟩
  apply LinearMap.ker_eq_bot.mp
  exact (D.step X hX 0).exact.symm.trans LinearMap.range_zero

theorem resolution_bijective (n : ℕ) :
    Function.Bijective (((D.resolution X hX).term n).lieAction D.Y) :=
  (D.step X hX (n+1)).tgt

end Langlands.Archimedean.HarishChandraPair.WeightDenominator
