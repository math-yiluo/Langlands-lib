import Langlands.Representation.CuspidalInduction.FullSpace
import Langlands.Representation.CuspidalInduction.Ambient
/-! Purity on an incident stalk. The construction works on an actual
invariant subspace and does not require any choice of a complement. -/
noncomputable section
namespace CuspidalInduction.Factors
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} {W : Submodule κ V} (D : Factors π)

def imageOn (W : Submodule κ V) := W.map (D.U.avg.comp D.Q.avg)

def spaceOn (W : Submodule κ V) := hull π D.K (D.imageOn W)

theorem stableOn (W : Submodule κ V) : Stable π D.K (D.spaceOn W) :=
  hull.stable _ _ _

theorem sub (h : Stable π D.K W) : D.spaceOn W ≤ W := by
  apply hull.minimal _ _ _ _ h
  rintro _ ⟨x,hx,rfl⟩
  exact h.mean D.U D.left (h.mean D.Q D.right hx)

theorem on_top : D.spaceOn ⊤ = D.space := by
  simp only [spaceOn,imageOn,Submodule.map_top,space,image]

theorem on_mono {Z : Submodule κ V} (le : W ≤ Z) : D.spaceOn W ≤ D.spaceOn Z :=
  hull.minimal _ _ _ ((Submodule.map_mono le).trans (hull.contains _ _ _)) (D.stableOn Z)

theorem maps {A : Module.End κ V} (ha : CommutesWith (π.comp D.K.subtype) A)
    {Z : Submodule κ V} (h : W ≤ Z.comap A) :
    D.spaceOn W ≤ (D.spaceOn Z).comap A := by
  have e : ∀ g ∈ D.K, ∀ z, A (π g z) = π g (A z) := fun g hg => ha ⟨g,hg⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,_,⟨x,hx,rfl⟩,rfl⟩
  change A (π g (D.U.avg (D.Q.avg x))) ∈ D.spaceOn Z
  rw [e g hg,D.U.commutes A (fun u hu => e u (D.left hu)),
    D.Q.commutes A (fun q hq => e q (D.right hq))]
  exact hull.generate _ _ _ _ hg _ ⟨A x,h hx,rfl⟩

theorem full (h : Full (π.comp D.K.subtype) W) :
    Full (π.comp D.K.subtype) (D.spaceOn W) := by
  refine ⟨fun g _ hx => D.stableOn W _ g.property _ hx,?_⟩
  intro A ha _ hx
  exact D.maps ha (Z := W) (fun x e => h.all A ha x e) hx

theorem whole : Full (π.comp D.K.subtype) D.space := by
  rw [← D.on_top]
  exact D.full ⟨fun _ _ _ => Submodule.mem_top,fun _ _ _ _ => Submodule.mem_top⟩

theorem intersection {A : Module.End κ V} (h : Central (π.comp D.K.subtype) A) :
    D.spaceOn A.range = A.range ⊓ D.space := by
  apply le_antisymm
  · exact le_inf (D.sub (fun g hg => h.full.stable ⟨g,hg⟩))
      ((D.on_mono le_top).trans D.on_top.le)
  intro v hv
  have hx : v ∈ D.spaceOn ⊤ := by rw [on_top]; exact hv.2
  have he : A v ∈ D.spaceOn A.range := D.maps h.equivariant (Z := A.range) (fun x _ => ⟨x,rfl⟩) hx
  rwa [h.fixes hv.1] at he

theorem smallerOn (F : Factors π) (p : F.U.H ≤ D.U.H) (q : F.Q.H ≤ D.Q.H)
    (h : Stable π D.K W) {Z : Submodule κ V}
    (inZ : F.spaceOn W ≤ Z) (stable : Stable π D.K Z) : D.spaceOn W ≤ Z := by
  refine hull.minimal _ _ _ ?_ stable
  rintro _ ⟨v,hv,rfl⟩
  have h' : F.U.avg (F.Q.avg (D.Q.avg v)) ∈ F.imageOn W :=
    ⟨D.Q.avg v,h.mean D.Q D.right hv,rfl⟩
  have z := stable.mean D.U D.left (inZ (hull.contains _ _ _ h'))
  rw [(F.Q.nested D.Q q v).1,(F.U.nested D.U p _).2] at z
  exact z

theorem translateOn (F : Factors π) {g : G} (h : D.Moves F g)
    {Z : Submodule κ V} (le : W ≤ Z.comap (π g)) :
    D.spaceOn W ≤ (F.spaceOn Z).comap (π g) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,_,⟨x,hx,rfl⟩,rfl⟩
  have e : π g (D.U.avg (D.Q.avg x)) ∈ F.imageOn Z := by
    refine ⟨π g x,le hx,?_⟩
    rw [LinearMap.comp_apply,D.Q.transport F.Q g h.2.2,D.U.transport F.U g h.2.1]
  have a := hull.generate π F.K _ (g*k*g⁻¹) ((h.1 k).mp hk) _ e
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel_right,map_mul,Module.End.mul_apply] at a
  exact a

theorem projection_image {A R : Module.End κ V} (h : Central (π.comp D.K.subtype) A)
    (q : Central (π.comp D.K.subtype) R) (hr : R.range = D.space) :
    (A.comp R).range = D.spaceOn A.range := by
  rw [h.overlap q,hr,D.intersection h]

end CuspidalInduction.Factors
