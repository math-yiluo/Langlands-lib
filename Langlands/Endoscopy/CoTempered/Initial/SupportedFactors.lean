import Langlands.Endoscopy.CoTempered.Initial.SupportedSign
import Langlands.Endoscopy.CoTempered.Initial.Reflected

/-! # Standard and Arthur parameters after recovery on the support -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.InitialOnSupport
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet ECR
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Matrix
open scoped Classical

universe u g r i o w t v k a l h f
variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
  {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
  {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
  (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
  (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)
  (O : InitialOperators T)

local notation "F₀" => c.X.D.factors
local notation "G₀" => weilSubgroup c.X.D.factors.F c.X.D.factors.E
local notation "O₀" => c.mark.ordinary
local notation "qᵢ" => O.A (T.spectrum.code D.occ)


private theorem twists (H : Lines c T O) (hr : InitialReduced T.system D.occ) :
    standardTwists (T.system.param (O.res qᵢ)) (O.seg qᵢ) =
      initialTwists c.X.φ₀ (initialPositive c.X.φ₀) := by
  obtain ⟨hs,hp⟩ := recover c T D O H hr
  change standardTwists (T.system.param (O.res (O.A D.occ.code))) (O.seg (O.A D.occ.code)) = _
  rw [hs,hp,standardTwists_initial]

/-- Ordinary packet and segment coordinates on the inducing row. Each
identification uses an actual occurrence among the original Weil labels. -/
structure Ordinary where
  row : (O.res qᵢ).key = (O₀).key
  presented : B.Presents (O₀).key
  tempered : ∀ i : (B.P (O₀).key).I, ∃ j : (B.P c.pres.residual).I,
    (T.L.label (O₀).key i).1 = c.blocks.label j ∧ 0 < (T.L.label (O₀).key i).2 ∧
    ∀ w d, trace ((B.block (O₀).key.G (O₀).key.field_eq ((B.P (O₀).key).block i)).val
      ((w,d),1)).val = trace ((c.blocks.block j).φ.val ((O₀).coord.move w,1)).val *
        trace (GlobalGL.arthurHom (T.L.label (O₀).key i).2.toPNat' d).val
  f : Λ → W
  inducing : O.seg qᵢ = c.mark.hnt.m₀.map (recordSegment f)
  attached : ∀ s ∈ c.mark.hnt.m₀, ∃ j : (B.P c.pres.residual).I,
    f s.ρ = c.blocks.label j ∧ ∀ w, trace ((O₀).weil s.ρ w).val =
      trace ((c.blocks.block j).φ.val (w,1)).val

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

private def ordinaryRowOfLabels (H : Lines c T O) (hred : InitialReduced T.system D.occ)
    (L : InitialTemperedLabels T c (O₀).key (O₀).coord) (M : InitialSegmentLabels c)
    (hr : (O.res qᵢ).key = (O₀).key) (hpr : B.Presents (O₀).key)
    (hm : O.seg qᵢ = c.mark.hnt.m₀.map (recordSegment M.f)) : Ordinary c T D O where
  row := hr
  presented := hpr
  f := M.f
  inducing := hm
  tempered := by
    intro i
    have hz : zeroTwist (T.L.label (O₀).key i) ∈ initialTwists c.X.φ₀ (initialPositive c.X.φ₀) := by
      rw [← twists c T D O H hred]
      apply Multiset.mem_add.mpr
      left
      apply Multiset.mem_map_of_mem
      change T.L.label (O₀).key i ∈ Finset.univ.val.map (T.L.label (O.res qᵢ).key)
      rw [hr]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
    obtain ⟨hpos,d,hd⟩ := source_of_twist c hz
    obtain ⟨j,hj,ht⟩ := trace_of_label c hd (L.base i) (L.simple i) (L.label i)
    refine ⟨j,hj,hpos,fun w z => ?_⟩
    rw [L.trace_eq,ht]
  attached := by
    intro s hs
    have hz : recordSegment M.f s ∈ initialTwists c.X.φ₀ (initialPositive c.X.φ₀) := by
      rw [← twists c T D O H hred,hm]
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ hs))))
    obtain ⟨_,d,hd⟩ := source_of_twist c hz
    exact trace_of_label c hd ((O₀).weil s.ρ) ((O₀).simple s.ρ) (M.label s hs)

open StandardParameter InitialOrdinary
namespace Ordinary
set_option maxHeartbeats 600000
variable {c T D O} (Z : Ordinary c T D O)
  (ρ : ∀ b, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (c.X.dim b))
  (tr : ∀ j w, trace ((ρ (c.blocks.label j)).val (w,1)).val =
    trace ((c.blocks.block j).φ.val (w,1)).val)

private theorem equalTrace {n : ℕ} {a b g : ComplexGL n} (h : g * a = b * g) :
    trace a.val = trace b.val := by
  rw [← trace_units_conj g a.val, ← Units.val_mul, h, ← Units.val_mul, mul_inv_cancel_right]

include Z tr in
private theorem temperedTrace (t : (weilSubgroup c.X.D.factors.F c.X.D.factors.E) × SL₂) :
    character c.mark.ordinary.φ t = ((T.system.param (O.res (O.A (T.spectrum.code D.occ)))).map fun z => term ρ (zeroTwist z) t).sum := by
  obtain ⟨v,d⟩ := t
  obtain ⟨w,rfl⟩ := c.mark.ordinary.coord.move.surjective v
  obtain ⟨ψ,hψ,tψ⟩ := c.mark.ordinary.parameter
  obtain ⟨σ,hσ,tσ⟩ := Z.presented.1
  obtain ⟨g,hg⟩ := Quotient.exact (hψ.trans hσ.symm)
  have he : trace (ψ.val ((w,d),1)).val = trace (σ.val ((w,d),1)).val :=
    equalTrace (hg ((w,d),1))
  rw [tψ,tσ] at he
  refine he.trans ?_
  have hgood : (B.P c.mark.ordinary.key).bad = 0 := Z.row ▸ (O.res (O.A (T.spectrum.code D.occ))).good
  change _ = ((Finset.univ.val.map (T.L.label (O.res (O.A (T.spectrum.code D.occ))).key)).map _).sum
  rw [Z.row]
  simp only [ECR.Parameter.blocks, ECR.Catalog.expand, hgood, Multiset.map_zero,
    zero_add,add_zero,Multiset.map_map,Function.comp_def]
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl fun i _ => ?_
  obtain ⟨j,hj,_,ht⟩ := Z.tempered i
  rw [ht, zeroTwist, hj]
  simp only [term,zpow_zero,mul_one]
  exact congrArg (· * _) (tr j (c.mark.ordinary.coord.move w)).symm

private theorem segmentTraceEq {a : ℕ} {n : ℕ+} (M : ComplexGL (a * n.val)) (A : ComplexGL a)
    (d : SL₂) (x : ℂ)
    (h : ∀ i j r s, M.val (finProdFinEquiv (i,r)) (finProdFinEquiv (j,s)) =
      x * A.val i j * GlobalGL.arthurEntry n d r s) :
    trace M.val = trace A.val * x * trace (GlobalGL.arthurHom n d).val := by
  unfold trace
  rw [← Equiv.sum_comp (finProdFinEquiv (m := a) (n := n.val)),Fintype.sum_prod_type,
    Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [diag_apply,h,mul_comm x]
  rfl

include tr in
private theorem positiveTrace (s : HalfSegment Λ) (hs : s ∈ c.mark.hnt.m₀) (t : (weilSubgroup c.X.D.factors.F c.X.D.factors.E) × SL₂) :
    character (c.mark.ordinary.segment s) t = term ρ (recordSegment Z.f s) t := by
  obtain ⟨j,hj,hw⟩ := Z.attached s hs
  obtain ⟨w,d⟩ := t
  refine (segmentTraceEq _ (c.mark.ordinary.weil s.ρ w) d _ (c.mark.ordinary.formula s hs w d)).trans ?_
  rw [hw,recordSegment,hj]
  exact congrArg₂ (· * ·) (congrArg (· * _) (tr j w).symm)
    (congrArg (fun n : ℕ+ => trace (GlobalGL.arthurHom n d).val) (PNat.coe_toPNat' s.len).symm)

include tr in
private theorem negativeTrace (s : HalfSegment Λ) (hs : s ∈ c.mark.hnt.m₀) (t : (weilSubgroup c.X.D.factors.F c.X.D.factors.E) × SL₂) :
    character (reflect c.X.D.factors.lift (c.mark.ordinary.segment s)) t = term ρ (Z.f s.ρ,-s.mid,s.len.val) t := by
  refine reflectedTerm c.X.D.factors.lift ρ _ (recordSegment Z.f s) (Z.positiveTrace ρ tr s hs) ?_ t
  intro w
  obtain ⟨j,hj,_⟩ := Z.attached s hs
  have ht (v) : trace ((ρ (recordSegment Z.f s).1).val (v,1)).val =
      trace ((c.blocks.block j).φ.val (v,1)).val :=
    (congrArg (fun b => trace ((ρ b).val (v,1)).val) hj).trans (tr j v)
  rw [ht,ht]
  refine blockDual c.X.D.factors.lift _ (c.blocks.trivialDeligne j) ?_ w
  have h := c.blocks.dual j
  cases hl : c.X.D.factors.lift <;> rw [hl] at h <;> exact h

include Z in
private theorem positive : ∀ z ∈ standardTwists (T.system.param (O.res (O.A (T.spectrum.code D.occ)))) (O.seg (O.A (T.spectrum.code D.occ))), 0 < z.2.2 := by
  intro z hz
  rw [standardTwists,Z.inducing,Multiset.mem_add] at hz
  rcases hz with hz | hz
  · change z ∈ (Finset.univ.val.map (T.L.label (O.res (O.A (T.spectrum.code D.occ))).key)).map zeroTwist at hz
    rw [Z.row,Multiset.map_map, Multiset.mem_map] at hz
    obtain ⟨i,_,rfl⟩ := hz
    exact (Z.tempered i).choose_spec.2.1
  rw [Multiset.mem_add,Multiset.map_map] at hz
  rcases hz with hz | hz <;> obtain ⟨s,_,rfl⟩ := Multiset.mem_map.mp hz <;> exact s.len.pos

include Z tr in
theorem shape (hd : DirectSumLStatement.{u}) (ht : ∀ b (d : SL₂), (ρ b).val (1,d) = 1) :
    InitialFamilyShape c.X.D.factors.F c.X.D.factors.E c.X.D.factors.φπ₀ ρ
      (standardTwists (T.system.param (O.res (O.A (T.spectrum.code D.occ)))) (O.seg (O.A (T.spectrum.code D.occ)))) := by
  apply shapeOfTrace ρ ht hd _ _ Z.positive
  intro t
  rw [c.mark.ordinary.decomposes.character_eq, standardTwists, Z.inducing, paired]
  simp only [Multiset.map_cons,Multiset.map_add, Multiset.map_map,Function.comp_def,
    Multiset.sum_cons,Multiset.sum_add]
  rw [Z.temperedTrace ρ tr]
  refine congrArg (_ + ·) (congrArg₂ (· + ·) ?_ ?_)
  · exact congrArg Multiset.sum (Multiset.map_congr rfl fun s hs => Z.positiveTrace ρ tr s hs t)
  · exact congrArg Multiset.sum (Multiset.map_congr rfl fun s hs => Z.negativeTrace ρ tr s hs t)

end Ordinary

variable (U : InitialBases c)

set_option maxHeartbeats 800000 in
private theorem factorsOfShape (hA : ArthurBlocksStatement.{u})
    (hart : InitialFamilyShape (F₀).F (F₀).E (associatedArtinRep (F₀).ψ₀) U.ρ
      (initialStrings c.X.φ₀))
    (H : Lines c T O) (hred : InitialReduced T.system D.occ)
    (hstd : InitialFamilyShape (F₀).F (F₀).E (F₀).φπ₀ U.ρ
      (standardTwists (T.system.param (O.res (O.A (T.spectrum.code D.occ))))
        (O.seg (O.A (T.spectrum.code D.occ))))) :
    ∃ Z : InitialFactorData F₀ c.X.φ₀, Nonempty (InitialWeilData Z c.X.block) := by
  rw [twists c T D O H hred] at hstd
  have hgl := shapeGL_of_factors hA F₀ c.X.gl U.σ U.value
  have htriv : ∀ x : SL₂, (match (F₀).lift with
      | none => U.σ | some s => s.conjugateL U.σ).val (1,x) = 1 := by
    intro x
    cases (F₀).lift with
    | none => exact U.trivial x
    | some s =>
      change U.σ.val (s.action 1,x) = _
      rw [map_one,U.trivial]
  have he : U.σ.val.comp (MonoidHom.inl G₀ SL₂) = (F₀).ρ := MonoidHom.ext U.value
  have hs : (matrixObject (U.σ.val.comp (MonoidHom.inl G₀ SL₂))).IsIrreducible := by
    rw [he]
    exact (F₀).simpleρ
  let Z : InitialFactorData F₀ c.X.φ₀ := ⟨_,c.X.dim,U.ρ,htriv,U.second,by
    cases hl : (F₀).lift <;> rw [hl] at hgl <;> exact hgl,hart,hstd⟩
  refine ⟨Z,⟨⟨U.σ,?_,U.trivial,U.temp,?_,hs,?_⟩⟩⟩
  · dsimp only [Z]
    cases (F₀).lift <;> rfl
  · have h := U.dual
    cases hl : (F₀).lift <;> rw [hl] at h <;> exact h
  intro b d hd
  obtain ⟨ht,hu,hi,hc⟩ := U.block b d hd
  refine ⟨ht,?_,hi,?_⟩
  · cases hl : (F₀).lift <;> rw [hl] at hu <;> exact hu
  exact initialWeilMatch c.blocks.basis hs hi (by rw [he]; exact c.blocks.gl) hc


set_option maxHeartbeats 800000 in
theorem factors (H : Lines c T O) (hred : InitialReduced T.system D.occ)
    (hA : ArthurBlocksStatement.{u}) (hsh : StarShapeStatement.{u,g,r,i,o,w,t,v,k})
    (hd : DirectSumLStatement.{u}) (hpresent : ∀ x, B.Presents x)
    (L : InitialTemperedLabels T c (O₀).key (O₀).coord) (M : InitialSegmentLabels c)
    (hr : (O.res qᵢ).key = (O₀).key)
    (hm : O.seg qᵢ = c.mark.hnt.m₀.map (recordSegment M.f)) :
    ∃ Z : InitialFactorData F₀ c.X.φ₀, Nonempty (InitialWeilData Z c.X.block) := by
  obtain ⟨U⟩ := initialBasesExist c
  let Z := ordinaryRowOfLabels c T D O H hred L M hr (hpresent _) hm
  exact factorsOfShape c T D O U hA (basesArthurShape c hsh hd (hpresent _) U) H hred
    (Z.shape U.ρ (initialBasesTrace c U) hd U.second)

end Langlands.Endoscopy.CoTempered.InitialOnSupport
