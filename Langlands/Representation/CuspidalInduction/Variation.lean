import Langlands.Representation.CuspidalInduction.Carry
/-! Termwise comparison for depth and face variation. This is also
the invariance under repeating or replacing summands. -/
noncomputable section
namespace CuspidalInduction.Layer
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact
universe u v w w'
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} {K J : Subgroup G} {I : Type w} {L : Type w'}
    (F : Layer π K I) (B : Layer π J L)

def Moves (g : G) : Prop :=
  ∀ i, ∃ j, (F.D i).Moves (B.D j) g ∧
    ∀ v, π g (F.R i v) = B.R j (π g v)

theorem move (g : G) (h : F.Moves B g) : F.space ≤ B.space.comap (π g) := by
  apply iSup_le
  intro i
  obtain ⟨j,hj,e⟩ := h i
  refine le_trans ((F.D i).translateOn (B.D j) hj
    (W := (F.R i).range) (Z := (B.R j).range) ?_) (Submodule.comap_mono (B.incl j))
  rintro _ ⟨v,rfl⟩
  exact ⟨π g v,(e v).symm⟩

theorem stabilizer (H : Subgroup G) (h : ∀ g ∈ H, F.Moves F g) :
    Stable π H F.space := fun g hg _ hv => F.move F g (h g hg) hv

theorem compare {H : Subgroup G} (stable : Stable π H F.space)
    (le : J ≤ H)
    (sub : ∀ j, ∃ i, (F.D i).U.H ≤ (B.D j).U.H ∧
      (F.D i).Q.H ≤ (B.D j).Q.H ∧ F.R i = B.R j) : B.space ≤ F.space := by
  apply iSup_le
  intro j
  obtain ⟨i,hp,hq,he⟩ := sub j
  refine (B.D j).smallerOn (F.D i) hp hq (B.stable_old j) ?_ ?_
  · rw [← he];exact F.incl i
  · rw [B.same]
    exact fun g hg => stable _ (le hg)

theorem repeat_le (h : ∀ i, ∃ j, F.term i ≤ B.term j) : F.space ≤ B.space := by
  apply iSup_le
  intro i
  obtain ⟨j,hj⟩ := h i
  exact hj.trans (B.incl j)

variable [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K]
    [CompactSpace J] [T2Space J] [TotallyDisconnectedSpace J]
    (hK : InvertibleProOrder κ K) (hJ : InvertibleProOrder κ J) (smooth : IsSmooth π)

theorem translate (g : G) (eq : ∀ k, k ∈ K ↔ g*k*g⁻¹ ∈ J)
    (h : F.Moves B g) (rev : B.Moves F g⁻¹) (v : V) :
    π g (F.proj hK smooth v) = B.proj hJ smooth (π g v) := by
  apply (conjugate_action g eq).transport (F.isCentral hK smooth) (B.isCentral hJ smooth)
  · rw [F.range,B.range]
    exact fun _ hv => F.move B g h hv
  · rw [F.range,B.range]
    exact fun _ hv => B.move F _ rev hv

theorem repeat_eq (D : Layer π K L) (h : ∀ i, ∃ j, F.term i = D.term j)
    (k : ∀ j, ∃ i, F.term i = D.term j) :
    F.proj hK smooth = D.proj hK smooth := by
  apply (F.isCentral hK smooth).unique (D.isCentral hK smooth)
  rw [F.range,D.range]
  apply le_antisymm
  · exact F.repeat_le D (fun i => (h i).imp fun _ e => e.le)
  exact D.repeat_le F (fun j => (k j).imp fun _ e => e.ge)

theorem face (h : K ≤ J) (sub : B.space ≤ F.space) (v : V) :
    F.proj hK smooth (B.proj hJ smooth v) = B.proj hJ smooth v ∧
      B.proj hJ smooth (F.proj hK smooth v) = B.proj hJ smooth v := by
  have le : (B.proj hJ smooth).range ≤ (F.proj hK smooth).range := by
    rw [B.range,F.range]; exact sub
  have hz := (F.isCentral hK smooth).fixes (le (show B.proj hJ smooth v ∈ (B.proj hJ smooth).range from ⟨v,rfl⟩))
  have eq : CommutesWith (π.comp K.subtype) (B.proj hJ smooth) :=
    fun g => (B.isCentral hJ smooth).equivariant ⟨g.val,h g.property⟩
  exact ⟨hz,((F.isCentral hK smooth).commutes _ eq v).symm.trans hz⟩

end CuspidalInduction.Layer
