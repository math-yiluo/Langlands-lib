import Langlands.Representation.CuspidalInduction.Ambient
import Langlands.Representation.CuspidalInduction.OppositeBlock
/-! Averaging along a line with varying ambient compact subgroups. -/
noncomputable section
namespace CuspidalInduction.Blocks
universe uk
variable {κ : Type uk} [Field κ]
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
universe u
variable {G L : Type u} [Group G] [Group L] [TopologicalSpace G] [TopologicalSpace L]
    [IsTopologicalGroup G] [IsTopologicalGroup L] [CompactSpace L]
    [T2Space L] [TotallyDisconnectedSpace L]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    (smooth : IsSmooth π) {K J : Subgroup G}
    {ι : L →* K} {ι₂ : L →* J}
    (hK : InvertibleProOrder κ K) (hJ : InvertibleProOrder κ J) (hL : InvertibleProOrder κ L)
    (D : Parahoric.Pair ι) (E : Parahoric.Pair ι₂)
    (N : S κ L) (hi : N.IsIrreducible)

abbrev fiber [CompactSpace K] [T2Space G] [TotallyDisconnectedSpace G] := flat hK D N (Factors.restricted K smooth)

abbrev levi := block N ((pull ι D.cont).obj (Factors.restricted K smooth))

omit [IsTopologicalGroup G] [IsTopologicalGroup L] [CompactSpace L] [T2Space L]
    [TotallyDisconnectedSpace L] in
theorem levi_map (T : Module.End κ V) (W : Submodule κ V)
    (inter : ∀ l : L, ∀ w ∈ W, T (π (ι l).val w) = π (ι₂ l).val (T w))
    (v : V) (h : v ∈ levi smooth D N)
    (comm : ∃ f : Module.End κ V, (∀ l : L, ∀ x, f (π (ι l).val x) = π (ι l).val (f x)) ∧
      (∀ x, f x ∈ W) ∧ f v = v) :
    T v ∈ levi smooth E N := by
  obtain ⟨f,hf,into,fixes⟩ := comm
  let a : (pull ι D.cont).obj (Factors.restricted K smooth) ⟶
      (pull ι₂ E.cont).obj (Factors.restricted J smooth) :=
    ofHom { toLinearMap := T.comp f
            isIntertwining' l := LinearMap.ext fun x =>
              (congrArg T (hf l x)).trans (inter l _ (into x)) }
  have hm : T (f v) ∈ levi smooth E N := map a h
  rwa [fixes] at hm

omit [IsTopologicalGroup G] [IsTopologicalGroup L] [CompactSpace L] [T2Space L]
    [TotallyDisconnectedSpace L] in
theorem levi_same (le : ∀ l : L, (ι l).val = (ι₂ l).val)
    {v : V} (h : v ∈ levi smooth D N) : v ∈ levi smooth E N := by
  let a : (pull ι D.cont).obj (Factors.restricted K smooth) ⟶
      (pull ι₂ E.cont).obj (Factors.restricted J smooth) :=
    ofHom { toLinearMap := LinearMap.id
            isIntertwining' l := LinearMap.ext fun x => congrArg (fun g => π g x) (le l) }
  exact map a h

variable [CompactSpace K] [CompactSpace J] [T2Space G] [TotallyDisconnectedSpace G]
    (p : D.IsProduct) (q : E.IsProduct)

include hL p hi in
omit [CompactSpace J] in
theorem backward {v : V} (h : v ∈ fiber smooth hK D N)
    (fixed : v ∈ fixedVectors π (D.V.map K.subtype)) :
    v ∈ levi smooth D N :=
  opposite_type hK hL D p N hi (Factors.restricted K smooth) v h
    (fun g => fixed ⟨g.val.val,Subgroup.mem_map_of_mem K.subtype g.property⟩)

include hL q hi in
omit [CompactSpace K] in
theorem forward {v : V} (h : v ∈ levi smooth E N)
    (fixed : v ∈ fixedVectors π (E.V.map J.subtype)) :
    (Factors.radical J hJ smooth E.U).avg v ∈ fiber smooth hJ E N := by
  rw [Factors.mean]
  exact (average_in hJ hL E q N hi (Factors.restricted J smooth) v h
    (fun g => fixed ⟨g.val.val,Subgroup.mem_map_of_mem J.subtype g.property⟩)).1

include hL p q hi in
theorem along (same : ∀ l : L, (ι l).val = (ι₂ l).val)
    (le : E.V.map J.subtype ≤ D.V.map K.subtype)
    {v : V} (h : v ∈ fiber smooth hK D N) (fixed : v ∈ fixedVectors π (D.V.map K.subtype)) :
    (Factors.radical J hJ smooth E.U).avg v ∈ fiber smooth hJ E N :=
  forward smooth hJ hL E N hi q (levi_same smooth D E N same (backward smooth hK hL D N hi p h fixed))
    (fun g => fixed ⟨g.val,le g.property⟩)

end CuspidalInduction.Blocks
