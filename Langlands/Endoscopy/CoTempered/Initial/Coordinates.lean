import Langlands.Endoscopy.CoTempered.Initial.Operators
import Langlands.Endoscopy.CoTempered.Initial.Bases

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet ECR
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Matrix
open scoped Classical

universe u g r i o w t v k a l h f
variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
  {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
  (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
  (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)
  (H : InitialTableInputs.{u,g,r,i,o,w,t,v,k,a,l,h,f} c P T D)

local notation "F₀" => c.X.D.factors
local notation "G₀" => weilSubgroup c.X.D.factors.F c.X.D.factors.E
local notation "O₀" => c.mark.ordinary
local notation "qᵢ" => H.A (T.spectrum.code D.occ)

theorem InitialSegmentLabels.weil (L : InitialSegmentLabels c) :
    L.f c.mark.ρ = c.X.block := by
  apply c.blocks.basis.injective
  have he := (L.marked.symm.trans (O₀).marked).trans c.blocks.gl
  simpa using he

private theorem source_of_twist {z : W × ℤ × ℕ}
    (hz : z ∈ initialTwists c.X.φ₀ (initialPositive c.X.φ₀)) :
    0 < z.2.2 ∧ ∃ d, (z.1,d) ∈ c.X.φ₀ := by
  rcases Multiset.mem_add.mp hz with hz | hz
  · obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    have hx' : x ∈ c.X.φ₀ := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
    exact ⟨c.blocks.length_pos hx',x.2,hx'⟩
  · obtain ⟨b,hb,hm⟩ := Multiset.mem_sum.mp hz
    have h1 := (mem_initialEven.mp (Finset.mem_filter.mp hb).1).1
    simp [shiftedPair] at hm
    rcases hm with rfl | rfl <;> exact ⟨Nat.succ_pos _,1,h1⟩

private theorem trace_of_label {b : W} {d : ℕ} (hm : (b,d) ∈ c.X.φ₀) {n : ℕ}
    (ρ : G₀ →* ComplexGL n) (hi : (matrixObject ρ).IsIrreducible)
    (hl : matrixConstituents ρ = {c.blocks.basis b}) :
    ∃ j, b = c.blocks.label j ∧ ∀ w, trace (ρ w).val =
      trace ((c.blocks.block j).φ.val (w,1)).val := by
  rw [c.blocks.blocks,ofFamily] at hm
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hm
  have he : c.blocks.label j = b := congrArg Prod.fst hj
  subst b
  let σ := wdWeil (artinNorm (F₀).F (F₀).E) (c.blocks.block j).φ
  have hs : matrixConstituents σ = {c.blocks.basis (c.blocks.label j)} := by
    rw [c.blocks.weil]
    exact (c.blocks.block j).singleton
  obtain ⟨A,Q,hA,hQ,h⟩ :=
    (initialWeilMatch c.blocks.basis hi (c.blocks.block j).simple hl hs).mpr rfl
  refine ⟨j,rfl,fun w => ?_⟩
  calc
    trace (ρ w).val = trace (Q * (A * (ρ w).val)) := by rw [← Matrix.mul_assoc,hQ,Matrix.one_mul]
    _ = trace (σ w).val := by rw [trace_mul_comm,h w,Matrix.mul_assoc,hA,Matrix.mul_one]
    _ = _ := by
      change trace ((c.blocks.block j).φ.val (w,(artinNorm (F₀).F (F₀).E).diagonal w)).val = _
      rw [show (w,(artinNorm (F₀).F (F₀).E).diagonal w) =
        (w,1) * (1,(artinNorm (F₀).F (F₀).E).diagonal w) by simp,
        map_mul,c.blocks.trivialDeligne,mul_one]

def ordinaryRowOfLabels (hp : T.Previous) (hπ : c.X.Almost P)
    (L : InitialTemperedLabels T c (O₀).key (O₀).coord) (M : InitialSegmentLabels c)
    (hr : (H.res qᵢ).key = (O₀).key) (hpr : B.Presents (O₀).key)
    (hm : H.seg qᵢ = c.mark.hnt.m₀.map (recordSegment M.f)) : InitialOrdinaryRow c P T D H where
  row := hr
  presented := hpr
  f := M.f
  inducing := hm
  tempered := by
    intro i
    have hz : zeroTwist (T.L.label (O₀).key i) ∈ initialTwists c.X.φ₀ (initialPositive c.X.φ₀) := by
      rw [← tableTwists c P T D H hp hπ]
      apply Multiset.mem_add.mpr
      left
      apply Multiset.mem_map_of_mem
      change T.L.label (O₀).key i ∈ Finset.univ.val.map (T.L.label (H.res qᵢ).key)
      rw [hr]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
    obtain ⟨hpos,d,hd⟩ := source_of_twist c hz
    obtain ⟨j,hj,ht⟩ := trace_of_label c hd (L.base i) (L.simple i) (L.label i)
    refine ⟨j,hj,hpos,fun w z => ?_⟩
    rw [L.trace_eq,ht]
  attached := by
    intro s hs
    have hz : recordSegment M.f s ∈ initialTwists c.X.φ₀ (initialPositive c.X.φ₀) := by
      rw [← tableTwists c P T D H hp hπ,hm]
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ hs))))
    obtain ⟨_,d,hd⟩ := source_of_twist c hz
    exact trace_of_label c hd ((O₀).weil s.ρ) ((O₀).simple s.ρ) (M.label s hs)

end Langlands.Endoscopy.CoTempered
