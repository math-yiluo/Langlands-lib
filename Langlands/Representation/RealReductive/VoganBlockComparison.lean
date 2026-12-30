import Langlands.Representation.RealReductive.VoganSummandComparison
import Langlands.Representation.RealReductive.Vogan.CochainNullHomotopy

/-! # Detecting invertibility on the blocks of a finite direct sum -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair.ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z i j
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {X : ModuleRep.{u,v,w} P} {Y : ModuleRep.{u,v,z} P}

/-- Endomorphisms fixing a nonzero vector are automorphisms. -/
def HasInvertibleStabilizers (X : ModuleRep.{u,v,w} P) : Prop :=
  ∀ f : Module.End ℂ X.Space, X.Intertwines X f →
    ∀ x, x ≠ 0 → f x = x → Function.Bijective f

theorem SmallestSubmodule.invertibleStabilizers (V : SmallestSubmodule X)
    (ha : IsAdmissibleGKModule X.groupAction) : X.HasInvertibleStabilizers := by
  obtain ⟨y,hy,ht⟩ := V.exists_vector ha
  intro f hf x hx he
  apply ht f hf
  intro hz
  have hid : X.Intertwines X LinearMap.id := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have hi := (ht (LinearMap.id - f) (hid.sub hf) (by simpa [hz] using hy)).1
  exact hx (hi (by rw [LinearMap.sub_apply,LinearMap.id_apply,he,sub_self,map_zero]))

namespace Biproduct
variable {ι : Type i} [Fintype ι] {κ : Type j} [Fintype κ]
  {F : ι → ModuleRep.{u,v,w} P} {H : κ → ModuleRep.{u,v,z} P}
  (B : Biproduct X F) (C : Biproduct Y H)

theorem projection_inclusion (a : ι) (x : (F a).Space) : B.p a (B.j a x) = x :=
  DFunLike.congr_fun (B.diag a) x

theorem projection_other {a b : ι} (hab : a ≠ b) (x : (F b).Space) : B.p a (B.j b x) = 0 :=
  DFunLike.congr_fun (B.off a b hab) x

theorem expand (x : X.Space) : ∑ a, B.j a (B.p a x) = x := by
  simpa only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.id_apply] using
    DFunLike.congr_fun B.total x

/-- Injectivity of a principal block by elimination at a fixed vector of each diagonal entry. -/
theorem kernel_on_finset (hs : ∀ a, (F a).HasInvertibleStabilizers) (s : Finset ι)
    (f : Module.End ℂ X.Space) (hf : X.Intertwines X f)
    (hfix : ∀ a ∈ s, ∃ x : (F a).Space, x ≠ 0 ∧ f (B.j a x) = B.j a x)
    (y : X.Space) (hy : ∀ a ∉ s, B.p a y = 0) (hz : ∀ a ∈ s, B.p a (f y) = 0) : y = 0 := by
  classical
  induction s using Finset.induction_on generalizing f y with
  | empty =>
    rw [← B.expand y]
    exact Finset.sum_eq_zero fun a _ => by rw [hy a (by simp),map_zero]
  | @insert a s ha ih =>
    obtain ⟨x,hx,hfx⟩ := hfix a (Finset.mem_insert_self _ _)
    let d := (B.p a).comp (f.comp (B.j a))
    have hd : (F a).Intertwines (F a) d := (B.hp a).comp_map (hf.comp_map (B.hj a))
    let e := LinearEquiv.ofBijective d (hs a d hd x hx (by
      change B.p a (f (B.j a x)) = x
      rw [hfx,B.projection_inclusion]))
    have he : (F a).Intertwines (F a) e.toLinearMap := hd
    let g := f - (f.comp (B.j a)).comp (e.symm.toLinearMap.comp ((B.p a).comp f))
    have hg : X.Intertwines X g := hf.sub
      ((hf.comp_map (B.hj a)).comp_map (he.inv.comp_map ((B.hp a).comp_map hf)))
    have eqg (z : X.Space) : g z = f z - f (B.j a (e.symm (B.p a (f z)))) := rfl
    have hj (v : (F a).Space) : g (B.j a v) = 0 := by
      rw [eqg,show B.p a (f (B.j a v)) = e v from rfl,e.symm_apply_apply,sub_self]
    have hza := hz a (Finset.mem_insert_self _ _)
    have hzero : y - B.j a (B.p a y) = 0 := by
      refine ih g hg ?_ _ ?_ ?_
      · intro b hb
        obtain ⟨z,hz',hfz⟩ := hfix b (Finset.mem_insert_of_mem hb)
        refine ⟨z,hz',?_⟩
        rw [eqg,hfz,B.projection_other (show a ≠ b from fun h => ha (h.symm ▸ hb)),
          map_zero,map_zero,map_zero,sub_zero]
      · intro b hb
        rw [map_sub]
        by_cases h : b = a
        · subst b; rw [B.projection_inclusion,sub_self]
        rw [B.projection_other h,sub_zero]
        exact hy b (by simp [h,hb])
      · intro b hb
        rw [map_sub,hj,sub_zero,eqg,hza,map_zero,map_zero,map_zero,sub_zero]
        exact hz b (Finset.mem_insert_of_mem hb)
    have heq := sub_eq_zero.mp hzero
    have hey : e (B.p a y) = 0 := by
      change B.p a (f (B.j a (B.p a y))) = 0
      rw [← heq,hza]
    exact heq.trans (by rw [e.injective (hey.trans (map_zero e).symm),map_zero])

theorem injective_of_fixed_vectors (hs : ∀ a, (F a).HasInvertibleStabilizers)
    {f : Module.End ℂ X.Space} (hf : X.Intertwines X f)
    (hfix : ∀ a, ∃ x : (F a).Space, x ≠ 0 ∧ f (B.j a x) = B.j a x) : Function.Injective f := by
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  intro y hy
  exact B.kernel_on_finset hs Finset.univ f hf (fun a _ => hfix a) y
    (fun a ha => False.elim (ha (Finset.mem_univ a))) (fun _ _ => by rw [LinearMap.mem_ker.mp hy,map_zero])

end Biproduct
end Langlands.Archimedean.HarishChandraPair.ModuleRep
