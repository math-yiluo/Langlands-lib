import Langlands.Representation.CuspidalInduction.LiftFlat
import Langlands.Representation.CuspidalInduction.Normal

/-! Intersections and the two generated subgroups appearing in stages.
For each join a single homomorphic lift on a containing group suffices. -/

noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}
variable {K : T → Subgroup G} {j : SectionAt q K} {P : Prop}

variable {A B C D L M : Subgroup G} {H I J R X Y : Subgroup E}

omit [TopologicalSpace G] in
theorem paired_sub (p : SectionAt.Paired K B) (le : A ≤ B) : SectionAt.Paired K A :=
  fun _ ha _ hb => p _ (le ha) _ (le hb)

theorem Lifts.eq (a : Lifts j P A H) (b : Lifts j P B I) (e : A = B) : H = I :=
  le_antisymm (a.mono b e.le) (b.mono a e.ge)

theorem Lifts.sup (a : Lifts j True A H) (b : Lifts j True B I)
    (p : SectionAt.Paired K (A ⊔ B)) : Lifts j True (A ⊔ B) (H ⊔ I) := by
  have t := Lifts.radical j p
  have le : H ⊔ I ≤ j.above p := sup_le (a.mono t le_sup_left) (b.mono t le_sup_right)
  have onto : (H ⊔ I).map q = A ⊔ B := by rw [Subgroup.map_sup,a.onto,b.onto]
  refine ⟨fun e => ⟨fun he => (t.mem e).mp (le he),fun he => ?_⟩,onto⟩
  obtain ⟨d,hd,ed⟩ := (show q e ∈ (H ⊔ I).map q by rw [onto]; exact he.1)
  exact t.inj (le hd) ((t.mem _).mpr he) ed ▸ hd

def JoinedPairs (K : T → Subgroup G) (A B C D M : Subgroup G) : Prop :=
  SectionAt.Paired K (C ⊔ (A ⊓ M)) ∧ SectionAt.Paired K (D ⊔ (B ⊓ M))

theorem lift_test (a : Lifts j True A H) (b : Lifts j True B I)
    (c : Lifts j True C J) (d : Lifts j True D R) (l : Lifts j P L X) (m : Lifts j P M Y)
    (p : JoinedPairs K A B C D M)
    (t : CompatibleGroups (A ⊓ L) (B ⊓ L) ((C ⊓ L) ⊔ (A ⊓ M)) ((D ⊓ L) ⊔ (B ⊓ M))) :
    CompatibleGroups (H ⊓ X) (I ⊓ X) ((J ⊓ X) ⊔ (H ⊓ Y)) ((R ⊓ X) ⊔ (I ⊓ Y)) :=
  (a.inter l).compatible (b.inter l)
    ((c.inter l).sup (a.inter m) (paired_sub p.1 (sup_le_sup inf_le_left le_rfl)))
    ((d.inter l).sup (b.inter m) (paired_sub p.2 (sup_le_sup inf_le_left le_rfl))) t

theorem Lifts.switch (u : Lifts j True A H) (v : Lifts j True B I)
    (stable : ∀ g : G, ∀ x, ∃ y, MovesGroup g (K x) (K y))
    {e : E} (sw : Switch A B (q e)) : Switch H I e := by
  obtain ⟨x,hx,g,y,hy,eq,m⟩ := sw
  obtain ⟨a,ha,rfl⟩ := v.get hx
  obtain ⟨b,hb,rfl⟩ := v.get hy
  let f := a⁻¹ * e * b⁻¹
  have hf : q f = g := by
    dsimp only [f]
    rw [map_mul,map_mul,map_inv,map_inv,← eq]
    group
  exact ⟨a,ha,f,b,hb,by dsimp only [f]; group,u.move v stable (by rw [hf];exact m)⟩

end CuspidalInduction.Cover
