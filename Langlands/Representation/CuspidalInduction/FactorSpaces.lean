import Langlands.Representation.CuspidalInduction.Normal
import Langlands.Representation.CuspidalInduction.PurePart
/-! Ordered images in the original representation. The formulas are
insensitive to the choice of universe in the ambient module. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V}

structure Factors (π : Representation κ G V) where
  K : Subgroup G
  U : OrbitGroup π
  Q : OrbitGroup π
  left : U.H ≤ K
  right : Q.H ≤ K

namespace Factors
variable (D F : Factors π)

def image : Submodule κ V := (D.U.avg.comp D.Q.avg).range

def space : Submodule κ V := hull π D.K D.image

def Moves (g : G) : Prop :=
  (∀ k, k ∈ D.K ↔ g*k*g⁻¹ ∈ F.K) ∧
  (∀ k, k ∈ D.U.H ↔ g*k*g⁻¹ ∈ F.U.H) ∧
  (∀ k, k ∈ D.Q.H ↔ g*k*g⁻¹ ∈ F.Q.H)

theorem Moves.inv {D F : Factors π} {g : G} (h : D.Moves F g) : F.Moves D g⁻¹ := by
  have r (A B : Subgroup G) (e : ∀ k, k ∈ A ↔ g*k*g⁻¹ ∈ B) (k : G) :
      k ∈ B ↔ g⁻¹*k*(g⁻¹)⁻¹ ∈ A := by
    rw [e]
    simp [mul_assoc]
  exact ⟨r _ _ h.1,r _ _ h.2.1,r _ _ h.2.2⟩

theorem translate_image {g : G} (h : D.Moves F g) (x : V) (hx : x ∈ D.image) :
    π g x ∈ F.image := by
  obtain ⟨v,rfl⟩ := hx
  refine ⟨π g v,?_⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,D.Q.transport F.Q g h.2.2,
    D.U.transport F.U g h.2.1]

theorem translate {g : G} (h : D.Moves F g) : D.space ≤ F.space.comap (π g) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,x,hx,rfl⟩
  have a := hull.generate π F.K F.image (g*k*g⁻¹) ((h.1 k).mp hk) (π g x)
    (D.translate_image F h x hx)
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel_right,map_mul,Module.End.mul_apply] at a
  exact a

theorem permutes {g : G} (h : D.Moves F g) : D.space.map (π g) = F.space := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (D.translate F h)) ?_
  intro y hy
  refine ⟨π g⁻¹ y,F.translate D h.inv hy,?_⟩
  rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]

theorem smaller (p : F.U.H ≤ D.U.H) (q : F.Q.H ≤ D.Q.H)
    {W : Submodule κ V} (inW : F.space ≤ W) (stable : Stable π D.K W) :
    D.space ≤ W := by
  refine hull.minimal _ _ _ ?_ stable
  rintro _ ⟨v,rfl⟩
  have h := stable.mean D.U D.left (inW (hull.contains _ _ _
    (show F.U.avg (F.Q.avg (D.Q.avg v)) ∈ F.image from ⟨D.Q.avg v,rfl⟩)))
  rw [(F.Q.nested D.Q q v).1,(F.U.nested D.U p _).2] at h
  exact h

theorem trivial (h : ∀ k ∈ D.K, ∀ v, π k v = v) : D.space = ⊤ := by
  apply top_unique
  intro v _
  apply hull.contains
  refine ⟨v,?_⟩
  rw [LinearMap.comp_apply,D.Q.id (v := v) (fun q => h q.val (D.right q.property) _),
    D.U.id (fun u => h u.val (D.left u.property) _)]

variable {I : Type w}

def total (A : I → Factors π) := ⨆ i, (A i).space

theorem moves_total (A : I → Factors π) (H : Subgroup G)
    (change : ∀ g ∈ H, ∀ i, ∃ j, (A i).Moves (A j) g) : Stable π H (total A) := by
  intro g hg
  suffices sub : total A ≤ (total A).comap (π g) from fun _ hx => sub hx
  apply iSup_le
  intro i
  obtain ⟨j,hj⟩ := change g hg i
  apply Submodule.map_le_iff_le_comap.mp
  rw [(A i).permutes _ hj]
  exact le_iSup (fun i => (A i).space) j

theorem transitive (A : I → Factors π) (H : Subgroup G)
    (change : ∀ g ∈ H, ∀ i, ∃ j, (A i).Moves (A j) g)
    (i : I) (orbit : ∀ j, ∃ g ∈ H, (A i).Moves (A j) g) :
    total A = hull π H (A i).space := by
  refine le_antisymm (iSup_le fun j => ?_)
    (hull.minimal _ _ _ (le_iSup (fun j => (A j).space) i) (moves_total A H change))
  obtain ⟨g,hg,he⟩ := orbit j
  rw [← (A i).permutes _ he]
  rintro _ ⟨v,hv,rfl⟩
  exact hull.generate _ _ _ _ hg _ hv

theorem monotonicity (A B : I → Factors π) (H : Subgroup G)
    (change : ∀ g ∈ H, ∀ i, ∃ j, (B i).Moves (B j) g)
    (inH : ∀ i, (A i).K ≤ H) (p : ∀ i, (B i).U.H ≤ (A i).U.H)
    (q : ∀ i, (B i).Q.H ≤ (A i).Q.H) :
    total A ≤ total B := by
  apply iSup_le
  intro i
  exact (A i).smaller _ (p i) (q i) (le_iSup (fun j => (B j).space) i)
    (fun g hg => moves_total B H change g (inH i hg))

end Factors
end CuspidalInduction
