import Langlands.Endoscopy.Classification.AubertProductOrbits
import Langlands.Endoscopy.Classification.PacketMatchingProof

/-! # Levi charts for ordered transfer on the full packet test spaces -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer PrincipalCuts Packet
open scoped PointInstances CategoryTheory.MonObj
universe u v w i g r o a b z
variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]

namespace Orbital
variable {L P M : LocalGroup.{g}}

omit [CharZero F] in
theorem Datum.compact (m : Datum F) (v : m.E.testSpace m.S.χ) :
    ∃ k : m.TargetTest, ∀ p, k p = v.val p := by
  obtain ⟨h,_,K,hK,hp⟩ := v.property
  refine ⟨⟨v.val,h,HasCompactSupport.of_support_subset_isCompact hK ?_⟩,fun _ => rfl⟩
  intro x hx
  exact m.ordinary.project x ▸ hp x hx

private theorem extend_pair (k : SchwartzBruhat ((connected P).X × (connected M).X)) :
    ∃ f : SchwartzBruhat (P.X × M.X), ∀ x : (connected P).X × (connected M).X,
      f (x.1.val,x.2.val) = k x := by
  obtain ⟨n,p,m,hk⟩ := Distribution.TensorProductProof.exists_eq_sum_tensor k
  refine ⟨∑ i, SchwartzBruhat.tensor (SchwartzBruhat.extendZero P.identity.isOpen (p i))
    (SchwartzBruhat.extendZero M.identity.isOpen (m i)), fun x => ?_⟩
  rw [hk, Submodule.coe_sum, Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg₂ (· * ·) (SchwartzBruhat.extendZero_apply_subtype P.identity.isOpen (p i) x.1)
    (SchwartzBruhat.extendZero_apply_subtype M.identity.isOpen (m i) x.2)

namespace Ordered
variable (C : Ordered F L P M)

def pairPoint (p : rationalPoints C.m.H) : P.X × M.X :=
  ((C.product p).1.val,(C.product p).2.val)

omit [CharZero F] in
theorem exists_pair (v : C.m.E.testSpace C.m.S.χ) :
    ∃ f : SchwartzBruhat (P.X × M.X), ∀ p, v.val p = f (C.pairPoint p) := by
  obtain ⟨k,hk⟩ := C.m.compact v
  obtain ⟨f,hf⟩ := extend_pair (P := P) (M := M)
    (Hecke.TestFunction.pullback C.product.symm.toHomeomorph k)
  refine ⟨f,fun p => ?_⟩
  exact (hk p).symm.trans ((congrArg k (C.product.symm_apply_apply p)).symm.trans
    (hf (C.product p)).symm)

end Ordered

/-- One rational realization of a Levi matching problem. -/
structure LeviRows (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (O : L.OrderedOrbits P M) where
  entry : Ordered F L P M
  central : entry.m.S.CentralMeasures
  tori : entry.m.S.TorusMeasures
  classes : O.Classes (entry.m.localMatching central tori)
  source : classes.SourceOrbits (fun z => (entry.point z).val * entry.rep)
  target : classes.ProductTarget entry.pairPoint
  solutions : LocalMatching.LocalSolutions.{b,z} (entry.m.localMatching central tori)

end Orbital

namespace Transfers.OrderedCuts
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I}

omit [CharZero F] in
theorem leviCharts_of_measured (Y : D.OrderedCuts x s)
    (R : ∀ p t, Orbital.LeviRows.{g,b,z} F (Y.leviOrbits p t)) :
    Y.LeviCharts.{u,v,w,i,g,r,o,a,b,z} F := by
  intro p t
  let Z := R p t
  refine ⟨_,_,_,Z.classes,fun h _ => ⟨Z.entry.source h,?_⟩,?_,⟨Z.solutions⟩⟩
  · exact Z.classes.sourceTest_of_orbits Z.source Z.entry.m.trivial (Z.entry.source_apply h)
  · intro v
    obtain ⟨k,hk⟩ := Z.entry.exists_pair v
    exact ⟨k,Z.classes.targetTest_of_product Z.target hk⟩

end Transfers.OrderedCuts
end Langlands.Endoscopy.Classification.PacketTable
