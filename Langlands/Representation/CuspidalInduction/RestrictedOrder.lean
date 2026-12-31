import Langlands.Representation.CuspidalInduction.RootData

/-! A refinement of a real direction can be used with smaller factor
groups, provided each root filtration lands in the indicated factor.
This avoids commuting the two opposite radicals past each other. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.RealTorusSpace
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}
    {Z : P.CentralizerFiltration} (A : RootData Z)
variable {v : TranslationSpace P.i} {x : P.Apartment} {r : ℝ≥0}
    {L U Q : Subgroup (rationalPoints G)}

theorem refined_sector {ν : cocharacterLattice P.S}
    (refines : ∀ a : relativeRoots P.i, 0 < latticePairing P.S a.val ν →
      0 ≤ rootForm P.i a v)
    (zero : ∀ a : relativeRoots P.i, rootForm P.i a v = 0 → P.filtration x a.val r ≤ L)
    (pos : ∀ a : relativeRoots P.i, 0 < rootForm P.i a v → P.filtration x a.val r ≤ U) :
    part P x r ν ≤ L ⊔ U := by
  apply iSup_le
  intro a
  let b : relativeRoots P.i := ⟨a.val,a.property.1⟩
  rcases (refines b a.property.2).eq_or_lt with eq | lt
  · exact (zero b eq.symm).trans le_sup_left
  exact (pos b lt).trans le_sup_right

include A in
theorem refined_order (hr : 0 < r) (v : TranslationSpace P.i)
    (left : ∀ l ∈ L, MovesGroup l Q Q) (right : ∀ l ∈ L, MovesGroup l U U)
    (center : Z.image r ≤ L)
    (zero : ∀ a : relativeRoots P.i, rootForm P.i a v = 0 → P.filtration x a.val r ≤ L)
    (neg : ∀ a : relativeRoots P.i, rootForm P.i a v < 0 → P.filtration x a.val r ≤ Q)
    (pos : ∀ a : relativeRoots P.i, 0 < rootForm P.i a v → P.filtration x a.val r ≤ U) :
    OrderedOnto (Z.moyPrasad x r) Q L U := by
  obtain ⟨lam,s⟩ := integral (P := P) v
  obtain ⟨ν,gen,hp,hn⟩ := s.generic
  have neg' : part P x r (-ν) ≤ L ⊔ Q := by
    apply refined_sector (P := P) (v := -v)
    · intro a ha
      rw [map_neg,neg_pos] at ha
      rw [map_neg,neg_nonneg]
      exact le_of_not_gt fun e => lt_asymm ha (hp a e)
    · intro a ha
      exact zero a (by simpa using ha)
    intro a ha
    exact neg a (by simpa using ha)
  have pos' := refined_sector (P := P) hn zero pos
  intro g hg
  change g ∈ (Z.moyPrasad x r : Set (rationalPoints G)) at hg
  rw [A.ex x r hr ν gen] at hg
  obtain ⟨_,⟨a,ha,c,hc,rfl⟩,b,hb,rfl⟩ := hg
  obtain ⟨m,hm,q,hq,rfl⟩ := product_of_normalizes left (neg' ha)
  obtain ⟨l,hl,u,hu,rfl⟩ := product_of_normalizes right (pos' hb)
  exact ⟨_,(left m hm q).mp hq,_,L.mul_mem (L.mul_mem hm (center hc)) hl,u,hu,by group⟩


theorem middle_coordinate (v : TranslationSpace P.i)
    {k : Subgroup (rationalPoints G)} (sub : L ≤ middle P.i v)
    (prod : OrderedOnto k (positive P.i (-v)) L (positive P.i v)) :
    middle P.i v ⊓ k ≤ L := by
  intro g hg
  obtain ⟨q,hq,l,hl,u,hu,e⟩ := prod g hg.2
  have eq := unique_triple (P := P) v hq (sub hl) hu (Subgroup.one_mem _) hg.1
    (Subgroup.one_mem _) (by simpa using e)
  exact eq.2.1 ▸ hl

theorem positive_coordinate (v : TranslationSpace P.i)
    {k : Subgroup (rationalPoints G)} (sub : L ≤ middle P.i v)
    (into : U ≤ positive P.i v)
    (prod : OrderedOnto k (positive P.i (-v)) L U) :
    positive P.i v ⊓ k ≤ U := by
  intro g hg
  obtain ⟨q,hq,l,hl,u,hu,e⟩ := prod g hg.2
  have eq := unique_triple (P := P) v hq (sub hl) (into hu) (Subgroup.one_mem _)
    (Subgroup.one_mem _) hg.1 (by simpa using e)
  exact eq.2.2 ▸ hu

end CuspidalInduction.RootMotion
