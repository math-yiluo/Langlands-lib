import Langlands.Representation.Parahoric.FiniteDimensional
import Langlands.Representation.Parahoric.Change
import Langlands.Representation.Parahoric.Stages

/-! # Comparing finite-dimensional parahoric functors -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Parahoric.Pair

open CategoryTheory
open scoped Pointwise
universe u

variable {G L H : Type u} [Group G] [Group L] [Group H]
  [TopologicalSpace G] [TopologicalSpace L] [TopologicalSpace H]
  {ι : L →* G} {κ : H →* L} (D : Pair ι) (E : Pair κ)

/-- Combine the outer and inner coordinates on each side of the innermost Levi. -/
private def combine : D.U × (E.U × H × E.V) × D.V →
    (D.stages E).U × H × (D.stages E).V := fun ⟨a, ⟨x, h, y⟩, b⟩ =>
  (⟨a.val * ι x.val, by
      rw [← SetLike.mem_coe, D.stages_U]
      exact ⟨_, a.property, _, ⟨_, x.property, rfl⟩, rfl⟩⟩,
    h, ⟨ι y.val * b.val, by
      rw [← SetLike.mem_coe, D.stages_V]
      exact ⟨_, ⟨_, y.property, rfl⟩, _, b.property, rfl⟩⟩)

private theorem combine_surjective : Function.Surjective (D.combine E) := by
  rintro ⟨⟨u,hu⟩,h,⟨v,hv⟩⟩
  rw [← SetLike.mem_coe, D.stages_U] at hu
  rw [← SetLike.mem_coe, D.stages_V] at hv
  obtain ⟨a,ha,_,⟨x,hx,rfl⟩,rfl⟩ := hu
  obtain ⟨_,⟨y,hy,rfl⟩,b,hb,rfl⟩ := hv
  exact ⟨(⟨a,ha⟩,(⟨x,hx⟩,h,⟨y,hy⟩),⟨b,hb⟩),rfl⟩

private theorem stages_bijective (hD : D.IsProduct) (hE : E.IsProduct) :
    Function.Bijective (fun p : (D.stages E).U × H × (D.stages E).V =>
      p.1.val * ι (κ p.2.1) * p.2.2.val) := by
  let m := fun p : (D.stages E).U × H × (D.stages E).V => p.1.val * ι (κ p.2.1) * p.2.2.val
  have hm : Function.Bijective (m ∘ D.combine E) := by
    have h := hD.2.2.comp (Function.bijective_id.prodMap (hE.2.2.prodMap Function.bijective_id))
    convert h using 1
    funext ⟨a,⟨x,h,y⟩,b⟩
    simp only [Function.comp_apply, combine, m, Prod.map_apply, id_eq, map_mul, mul_assoc]
  constructor
  · intro a b hab
    obtain ⟨x,rfl⟩ := D.combine_surjective E a
    obtain ⟨y,rfl⟩ := D.combine_surjective E b
    exact congrArg (D.combine E) (hm.1 hab)
  · intro g
    obtain ⟨x,hx⟩ := hm.2 g
    exact ⟨D.combine E x,hx⟩

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [CompactSpace L]

/-- A tower of genuine compact product decompositions gives a genuine product. -/
theorem stages_isProduct (hD : D.IsProduct) (hE : E.IsProduct) : (D.stages E).IsProduct := by
  refine ⟨?_, ?_, D.stages_bijective E hD hE⟩
  · rw [D.stages_U]
    exact (hD.1.isCompact.mul (hE.1.isCompact.image D.cont)).isClosed
  · rw [D.stages_V]
    exact ((hE.2.1.isCompact.image D.cont).mul hD.2.1.isCompact).isClosed

variable [TotallyDisconnectedSpace G] [IsTopologicalGroup L] [T2Space L]
  [TotallyDisconnectedSpace L] (D' : Pair ι)

/-- Compatible change of restriction on the finite-dimensional categories. -/
def fdChangeRes (h : D.Compatible D') : D.fdRes ≅ D'.fdRes :=
  NatIso.ofComponents (fun N => ObjectProperty.isoMk (finiteProperty L)
    ((D.changeRes D' h).app N.obj)) (by
      intro X Y f
      apply (finiteProperty L).ι.map_injective
      exact (D.changeRes D' h).hom.naturality f.hom)

/-- Compatible change of induction on the finite-dimensional categories. -/
def fdChangeInd (hD : D.IsProduct) (hD' : D'.IsProduct) (h : D.Compatible D') :
    D.fdInd hD ≅ D'.fdInd hD' :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk (finiteProperty G)
    ((D.changeInd D' h).app M.obj)) (by
      intro X Y f
      apply (finiteProperty G).ι.map_injective
      exact (D.changeInd D' h).hom.naturality f.hom)

/-- Restriction in stages on the finite-dimensional categories. -/
def fdStagesRes : D.fdRes ⋙ E.fdRes ≅ (D.stages E).fdRes :=
  NatIso.ofComponents (fun N => ObjectProperty.isoMk (finiteProperty H)
    ((D.stagesRes E).app N.obj)) (by
      intro X Y f
      apply (finiteProperty H).ι.map_injective
      exact (D.stagesRes E).hom.naturality f.hom)

variable [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

/-- Induction in stages on the finite-dimensional categories. -/
def fdStagesInd (hD : D.IsProduct) (hE : E.IsProduct) :
    E.fdInd hE ⋙ D.fdInd hD ≅ (D.stages E).fdInd (D.stages_isProduct E hD hE) :=
  (((D.fdRightAdj hD).comp (E.fdRightAdj hE)).ofNatIsoLeft (D.fdStagesRes E)).rightAdjointUniq
    ((D.stages E).fdRightAdj (D.stages_isProduct E hD hE))

end Langlands.Parahoric.Pair
