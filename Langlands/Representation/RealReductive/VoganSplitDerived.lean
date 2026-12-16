import Langlands.Representation.RealReductive.VoganSplitPullback
import Langlands.Representation.RealReductive.VoganMixedInduction

/-! # Derived coinduction on the sections of a split pullback -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair.SplitPairInduction
universe u v w z
variable {K K' : Type u} [Group K] [TopologicalSpace K] [Group K'] [TopologicalSpace K']
  {L M N B : Type v} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  [LieRing N] [LieAlgebra ℂ N] [LieRing B] [LieAlgebra ℂ B]
  {P : HarishChandraPair K L} {Q : HarishChandraPair K M} {A : HarishChandraPair K' B}
  (D : SplitPairInduction P Q N)

/-- Prescribed scalar action on the kernel directions, including the split shift
in a normalized inducing coefficient. -/
def HasKernelCharacter (χ : Module.Dual ℂ N) (V : ModuleRep.{u,v,w} Q) : Prop :=
  ∀ z x, V.lieAction (D.incl z) x = χ z • x

/-- On modules with the same kernel action, an equivalence on the section
already respects both full pair actions. -/
theorem equivalent_of_section {V : ModuleRep.{u,v,w} Q} {U : ModuleRep.{u,v,z} Q}
    {χ : Module.Dual ℂ N} (hv : D.HasKernelCharacter χ V) (hu : D.HasKernelCharacter χ U)
    (he : (D.onSection V).IsEquivalent (D.onSection U)) : V.IsEquivalent U := by
  obtain ⟨e,he⟩ := he
  refine ⟨e,?_,?_⟩
  · intro k x
    have h : e (V.groupAction (D.sect.groupHom k) x) = U.groupAction (D.sect.groupHom k) (e x) :=
      he.1 k x
    rwa [D.sectK] at h
  · intro y x
    let t := D.proj.lieHom y
    obtain ⟨a,h⟩ := D.exact (y - D.sect.lieHom t) (by rw [map_sub,D.split]; exact sub_self _)
    change e (V.lieAction y x) = U.lieAction y (e x)
    rw [show y = D.incl a + D.sect.lieHom t from (eq_sub_iff_add_eq.mp h).symm,
      map_add,LinearMap.add_apply,map_add,hv,map_smul,map_add,LinearMap.add_apply,hu]
    exact congrArg (χ a • e x + ·) (he.2 t x)

theorem onSection_resolution {I : ModuleCochainComplex.{u,v,max v w} Q}
    {X : ModuleRep.{u,v,max v w} Q} (hi : I.IsInjectiveResolution X) :
    (I.restrictAlong D.sect D.sectGeom).IsInjectiveResolution (D.onSection X) := by
  obtain ⟨h,f,hf,hj,hr,he⟩ := hi
  exact ⟨fun n => D.onSection_injective (h n), f,⟨fun k => hf.1 (D.sect.groupHom k),
    fun a => hf.2 (D.sect.lieHom a)⟩,hj,hr,he⟩

theorem onSection_cohomology {J : ModuleCochainComplex.{u,v,w} Q} {n : ℕ}
    {H : ModuleRep.{u,v,z} Q} (h : J.IsCohomology n H) :
    (J.restrictAlong D.sect D.sectGeom).IsCohomology n (D.onSection H) := by
  obtain ⟨p,hs,hk,hg,hl⟩ := h
  refine ⟨p,hs,?_,fun k => hg (D.sect.groupHom k),fun a => hl (D.sect.lieHom a)⟩
  cases n <;> exact hk

variable (i : A.RelativePairHom P) (hi : i.IsGeometric)
  (h₁ : ∀ γ x, A.IsTangent γ x → γ 0 = 1)

/-- Derived restriction to the sections of a split pullback square. -/
theorem onSection_derived {X : ModuleRep.{u,v,max v w} (D.pullPair i)} {n : ℕ}
    {H : ModuleRep.{u,v,z} Q} (h : IsDerivedRightAdjointValue (D.pullMap i) n X H) :
    IsDerivedRightAdjointValue i n ((D.pull i hi h₁).onSection X) (D.onSection H) := by
  obtain ⟨I,J,hI,⟨c,hc,hd⟩,hj⟩ := h
  exact ⟨_,J.restrictAlong D.sect D.sectGeom,(D.pull i hi h₁).onSection_resolution hI,
    ⟨c,fun n => D.onSection_adjoint i hi h₁ (hc n),hd⟩,D.onSection_cohomology hj⟩

/-- A derived value on the section identifies a prescribed value on the extension
once the kernel is known to act by the same character on the derived output. -/
theorem derived_of_section {X : ModuleRep.{u,v,max u v w} (D.pullPair i)} {n : ℕ}
    {H : ModuleRep.{u,v,z} Q} {χ : Module.Dual ℂ N}
    (h : IsDerivedRightAdjointValue i n ((D.pull i hi h₁).onSection X) (D.onSection H))
    (hh : D.HasKernelCharacter χ H)
    (hk : ∀ V : ModuleRep.{u,v,max u v w} Q, IsDerivedRightAdjointValue (D.pullMap i) n X V →
      D.HasKernelCharacter χ V) : IsDerivedRightAdjointValue (D.pullMap i) n X H := by
  obtain ⟨V,hv⟩ := exists_derivedRightAdjointValue.{u,v,u,v,w} (D.pullMap_isGeometric i hi) n X
  have hs := onSection_derived.{u,v,max u w,max u v w} D i hi h₁ hv
  exact hv.of_equivalent (D.equivalent_of_section (hk V hv) hh (hs.equivalent h))

end Langlands.Archimedean.HarishChandraPair.SplitPairInduction
