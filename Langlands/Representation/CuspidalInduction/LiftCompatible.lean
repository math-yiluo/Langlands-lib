import Langlands.Representation.CuspidalInduction.LiftProduct
import Langlands.Representation.CuspidalInduction.GroupFlags

/-! Factor tests transport to the cover by the unique lifts of the
two subfactors inside the prescribed radical. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}

open Langlands.Parahoric
variable {K : T → Subgroup G} {j : SectionAt q K}
    {A B C D : Subgroup G} {H I J L : Subgroup E}

theorem Lifts.factor (a : Lifts j True A H) (b : Lifts j True B I)
    (c : Lifts j True C J) (p : Pair.Factors A B C) : Pair.Factors H I J := by
  intro e he
  obtain ⟨x,hx,y,hy,eq⟩ := p _ (a.proj he)
  obtain ⟨u,hu,eu⟩ := (a.inter b).get hx
  obtain ⟨v,hv,ev⟩ := (a.inter c).get hy
  exact ⟨u,hu,v,hv,a.inj (H.mul_mem hu.1 hv.1) he (by rw [map_mul,eu,ev,eq])⟩

theorem Lifts.compatible (a : Lifts j True A H) (b : Lifts j True B I)
    (c : Lifts j True C J) (d : Lifts j True D L)
    (p : CompatibleGroups A B C D) : CompatibleGroups H I J L :=
  ⟨a.factor c d p.1,b.factor c d p.2.1,c.factor a b p.2.2.1,d.factor a b p.2.2.2⟩

omit [TopologicalSpace G] in
theorem map_factors {B : Subgroup G} {U V W : Subgroup B} (p : Pair.Factors U V W) :
    Pair.Factors (U.map B.subtype) (V.map B.subtype) (W.map B.subtype) := by
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := p g hg
  exact ⟨x.val,⟨⟨x,hx.1,rfl⟩,x,hx.2,rfl⟩,y.val,⟨⟨y,hy.1,rfl⟩,y,hy.2,rfl⟩,rfl⟩

theorem base_compatible {B M U V W R : Subgroup G} (p : AtPoint B M U V)
    (t : AtPoint B M W R) (e : p.D.Compatible t.D) :
    CompatibleGroups (U ⊓ B) (V ⊓ B) (W ⊓ B) (R ⊓ B) := by
  rw [← p.pos,← p.neg,← t.pos,← t.neg]
  exact ⟨map_factors e.1,map_factors e.2.1,map_factors e.2.2.1,map_factors e.2.2.2⟩

end CuspidalInduction.Cover
