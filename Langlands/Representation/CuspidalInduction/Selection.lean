import Langlands.Representation.CuspidalInduction.Purify
/-! A constituent belongs to the pure part if and only if its own
ordered product is nonzero. No purity or admissibility is assumed on the
whole space, and the representation and group universes are independent. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} {K : Subgroup G}

namespace Factors
variable (D : Factors π)

def survives (W : Submodule κ V) : Prop :=
  ∃ w ∈ W, D.U.avg (D.Q.avg w) ≠ 0

theorem pure_test (e : D.K = K)
    [IsSemisimpleModule (MonoidAlgebra κ K) (_root_.Representation.asModule (π.comp K.subtype))]
    (S : Subrepresentation (π.comp K.subtype)) (simple : IsAtom S) :
    S.toSubmodule ≤ D.space ↔ D.survives S.toSubmodule := by
  have h : Full (π.comp K.subtype) D.space := e ▸ D.whole
  have stable : Stable π D.K S.toSubmodule := by
    rw [e]
    exact fun g hg _ hx => S.apply_mem_toSubmodule ⟨g,hg⟩ hx
  constructor
  · intro le
    by_contra fail
    obtain ⟨f,hf,into,fixes⟩ := split_sub S
    have act (g : G) (hg : g ∈ D.K) : ∀ w, f (π g w) = π g (f w) := hf ⟨g,e ▸ hg⟩
    have kill : D.space ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,hg,_,⟨v,rfl⟩,rfl⟩
      change f (π g (D.U.avg (D.Q.avg v))) = 0
      rw [act g hg,
        D.U.commutes f (fun _ hu => act _ (D.left hu)),
        D.Q.commutes f (fun _ hq => act _ (D.right hq))]
      have eq : D.U.avg (D.Q.avg (f v)) = 0 := by_contra fun hn => fail ⟨_,into v,hn⟩
      rw [eq,map_zero]
    apply simple.1
    exact bot_unique fun x hx => (Submodule.mem_bot κ).mpr
      ((fixes _ hx).symm.trans (kill (le hx)))
  rintro ⟨w,hw,ne⟩
  have hs := stable.mean D.U D.left (stable.mean D.Q D.right hw)
  have hx : D.U.avg (D.Q.avg w) ∈ D.space :=
    hull.contains _ _ _ (show D.U.avg (D.Q.avg w) ∈ D.image from ⟨w,rfl⟩)
  exact h.contains_of_inter simple hs hx ne

end Factors

namespace Layer
variable [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace K] [T2Space K] [TotallyDisconnectedSpace K]
    {I : Type w} (F : Layer π K I) (hK : InvertibleProOrder κ K) (smooth : IsSmooth π)

theorem selection (S : Subrepresentation (π.comp K.subtype)) (hi : IsAtom S) :
    S.toSubmodule ≤ (F.proj hK smooth).range ↔
      ∃ i, (∃ x ∈ S, F.R i x ≠ 0) ∧ (F.D i).survives S.toSubmodule := by
  let _ : IsSemisimpleModule (MonoidAlgebra κ K) (_root_.Representation.asModule (π.comp K.subtype)) :=
    SmoothMaschke.isSemisimpleModule hK _ (Factors.restricted K smooth).isSmooth
  rw [F.occurrence hK smooth S hi]
  exact exists_congr fun i => and_congr_right fun _ => (F.D i).pure_test (F.same i) S hi

def pureProjection (smooth : IsSmooth π) (i : I) : Module.End κ V :=
  Full.projection hK (Factors.restricted K smooth).isSmooth (W := (F.D i).space)
    (by
      have e := (F.D i).whole
      rw [F.same i] at e
      exact e)

theorem pure_laws (i : I) : Central (π.comp K.subtype) (F.pureProjection hK smooth i) ∧
    (F.pureProjection hK smooth i).range = (F.D i).space := by
  unfold pureProjection
  exact ⟨Full.central hK _ _, Full.range hK _ _⟩

def restriction (smooth : IsSmooth π) (i : I) :=
  (F.R i).comp (F.pureProjection hK smooth i)

theorem restriction_laws (i : I) :
    Central (π.comp K.subtype) (F.restriction hK smooth i) ∧
    (F.restriction hK smooth i).range = F.term i := by
  obtain ⟨hc,hr⟩ := F.pure_laws hK smooth i
  exact ⟨(F.central i).meet hc, ((F.central i).overlap hc).trans
    (by rw [hr,F.term_eq])⟩

theorem on_stalk (i : I) (A : Module.End κ V)
    (faces : ∀ v, A (F.R i v) = F.R i v) :
    LinearMap.range ((F.restriction hK smooth i).comp A.range.subtype) = F.term i := by
  obtain ⟨hc,hr⟩ := F.restriction_laws hK smooth i
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact hr ▸ (show F.restriction hK smooth i x.val ∈ (F.restriction hK smooth i).range from
      ⟨x.val,rfl⟩)
  intro x hx
  have ax : x ∈ A.range := by
    obtain ⟨v,rfl⟩ := F.le_old i hx
    exact ⟨_,faces v⟩
  refine ⟨⟨x,ax⟩, ?_⟩
  exact hc.fixes (show x ∈ (F.restriction hK smooth i).range by rw [hr];exact hx)

end Layer
end CuspidalInduction
