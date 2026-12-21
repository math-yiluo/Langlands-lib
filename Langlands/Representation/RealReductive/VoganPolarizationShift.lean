import Langlands.Representation.RealReductive.VoganLocalizedResolution
import Langlands.Representation.RealReductive.VoganResolutionFiber

/-! # A degree shift for a locally nilpotent denominator -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair
open ModuleRep ModuleCochainComplex
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v u' v' w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {r : P.RelativePairHom Q}

namespace ModuleCochainComplex
variable (M : ModuleCochainComplex.{u',v',w} Q)

abbrev delayTerm : ℕ → ModuleRep.{u',v',w} Q
  | 0 => kerModule (X := M.term 0) (Y := M.term 0) (f := LinearMap.id)
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | n+1 => M.term n

theorem delayTerm_zero (x : (M.delayTerm 0).Space) : x = 0 :=
  Subtype.ext (LinearMap.mem_ker.mp x.property)

def delayD : ∀ n, (M.delayTerm n).Space →ₗ[ℂ] (M.delayTerm (n+1)).Space
  | 0 => 0
  | n+1 => M.d n

/-- Insert an initial zero and keep all original differentials. -/
abbrev delay : ModuleCochainComplex.{u',v',w} Q where
  term := M.delayTerm
  d := M.delayD
  d_intertwines
    | 0 => intertwines_zero _ _
    | n+1 => M.d_intertwines n
  d_comp_d
    | 0 => LinearMap.comp_zero _
    | n+1 => M.d_comp_d n

theorem delay_cohomology {n : ℕ} {H : ModuleRep.{u',v',w} Q} (h : M.IsCohomology n H) :
    M.delay.IsCohomology (n+1) H := by
  obtain ⟨p,hp,ep,hk,hl⟩ := h
  have e : M.delay.boundaries (n+1) = M.boundaries n := by
    cases n with
    | zero => exact LinearMap.range_zero
    | succ n => rfl
  exact ⟨p,hp,by rw [e]; exact ep,hk,hl⟩

end ModuleCochainComplex

namespace WeightDenominator
variable (D : WeightDenominator P)

/-- Local nilpotence after mapping to the ambient pair, on all test modules. -/
def NilOnTests (r : P.RelativePairHom Q) : Prop :=
  ∀ (T : ModuleRep.{u',v',w} Q) (x : T.Space), ∃ n : ℕ, (T.lieAction (r.lieHom D.Y) ^ n) x = 0

variable {D}

theorem NilOnTests.vanish (h : D.NilOnTests.{u,v,u',v',w} r)
    {X : ModuleRep.{u,v,w} P} (hx : Function.Injective (X.lieAction D.Y))
    {T : ModuleRep.{u',v',w} Q} {g : T.Space →ₗ[ℂ] X.Space}
    (hg : ∀ x, g (T.lieAction (r.lieHom D.Y) x) = X.lieAction D.Y (g x)) : g = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨n,hn⟩ := h T x
  change g x = 0
  induction n generalizing x with
  | zero => rw [pow_zero,Module.End.one_apply] at hn; rw [hn,map_zero]
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply] at hn
    apply hx
    rw [← hg,ih _ hn,map_zero]

theorem NilOnTests.binary (h : D.NilOnTests.{u,v,u',v',w} r)
    {X Y : ModuleRep.{u,v,w} P} (hx : Function.Injective (X.lieAction D.Y))
    {T : ModuleRep.{u',v',w} Q} {c : T.Space →ₗ[ℂ] Y.Space}
    (hc : IsRightAdjointValue r Y T c) :
    IsRightAdjointValue r (X.binary Y) T ((0 : T.Space →ₗ[ℂ] X.Space).prod c) := by
  refine ⟨hc.1,fun k x => Prod.ext (map_zero (X.groupAction k)).symm (hc.2.1 k x),
    fun a x => Prod.ext (map_zero (X.lieAction a)).symm (hc.2.2.1 a x),?_⟩
  intro U g hk hl
  let g₁ := (LinearMap.fst ℂ X.Space Y.Space).comp g
  let g₂ := (LinearMap.snd ℂ X.Space Y.Space).comp g
  have e₁ : g₁ = 0 := h.vanish hx (fun x => congrArg Prod.fst (hl D.Y x))
  obtain ⟨f,⟨hf,ef⟩,hu⟩ := hc.2.2.2 U g₂ (fun k x => congrArg Prod.snd (hk k x))
    (fun a x => congrArg Prod.snd (hl a x))
  refine ⟨f,⟨hf,LinearMap.ext fun x => Prod.ext (DFunLike.congr_fun e₁.symm x)
    (DFunLike.congr_fun ef x)⟩,?_⟩
  rintro l ⟨hl,el⟩
  exact hu l ⟨hl,LinearMap.ext fun x => congrArg Prod.snd (DFunLike.congr_fun el x)⟩

theorem NilOnTests.adjoint_fiber (h : D.NilOnTests.{u,v,u',v',w} r)
    {I J : ModuleCochainComplex.{u,v,w} P} (f : Comparison I J)
    (hI : ∀ n, Function.Injective ((I.term n).lieAction D.Y))
    {M : ModuleCochainComplex.{u',v',w} Q} (hM : J.IsRightAdjointComplex r M) :
    f.fiber.IsRightAdjointComplex r M.delay := by
  obtain ⟨c,hc,ec⟩ := hM
  let d : ∀ n, (M.delay.term n).Space →ₗ[ℂ] (f.fiber.term n).Space
    | 0 => 0
    | n+1 => (0 : (M.term n).Space →ₗ[ℂ] (I.term (n+1)).Space).prod (c n)
  refine ⟨d,?_,?_⟩
  · rintro (_|n)
    · refine ⟨(hc 0).1,fun _ _ => (map_zero _).symm,fun _ _ => (map_zero _).symm,?_⟩
      intro T g _ hl
      have he : g = 0 := h.vanish (hI 0) (hl D.Y)
      exact ⟨0,⟨intertwines_zero _ _,(LinearMap.comp_zero _).trans he.symm⟩,
        fun l _ => LinearMap.ext fun x => M.delayTerm_zero (l x)⟩
    · exact h.binary (hI (n+1)) (hc n)
  · rintro (_|n)
    · apply LinearMap.ext
      intro x
      rw [M.delayTerm_zero x,map_zero,map_zero]
    · apply LinearMap.ext
      intro x
      change (0,c (n+1) (M.d n x)) = (-I.d (n+1) 0,f.app (n+1) 0 + J.d n (c n x))
      rw [map_zero,neg_zero,map_zero,zero_add]
      exact Prod.ext rfl (DFunLike.congr_fun (ec n) x)

/-- In a short exact sequence with invertible middle action, shift the derived value
of the quotient to the next degree for the kernel. -/
theorem NilOnTests.shift (h : D.NilOnTests.{u,v,u',v',max u v w} r)
    {A B C : ModuleRep.{u,v,max u v w} P} {a : A.Space →ₗ[ℂ] B.Space}
    {b : B.Space →ₗ[ℂ] C.Space} (ha : A.Intertwines B a) (hai : Function.Injective a)
    (hb : B.Intertwines C b) (hbs : Function.Surjective b)
    (hab : LinearMap.range a = LinearMap.ker b) (hB : Function.Bijective (B.lieAction D.Y))
    {n : ℕ} {H : ModuleRep.{u',v',max u v w} Q} (hC : IsDerivedRightAdjointValue r n C H) :
    IsDerivedRightAdjointValue r (n+1) A H := by
  obtain ⟨J,M,hJ,hM,hH⟩ := hC
  let I := D.resolution B hB
  have hI : I.IsInjectiveResolution B := D.isInjectiveResolution B hB
  obtain ⟨i,hi,hii,ei,_⟩ := hI.2
  obtain ⟨j,hj,hji,ej,_⟩ := hJ.2
  obtain ⟨f,ef⟩ := cochainComparison K L P I J B C i j b hI hJ hi hii ei hj ej hb
  exact ⟨f.fiber,M.delay,f.fiber_resolution ha hai hbs hab hI hJ hi hii ei hji ej ef,
    h.adjoint_fiber f (fun k => (D.resolution_bijective B hB k).1) hM,
    M.delay_cohomology hH⟩

end WeightDenominator
end Langlands.Archimedean.HarishChandraPair
