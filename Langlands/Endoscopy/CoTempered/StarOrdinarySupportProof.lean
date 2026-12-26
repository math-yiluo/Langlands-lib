import Langlands.Endoscopy.CoTempered.StarOrdinarySupport
import Langlands.Endoscopy.CoTempered.StandardBlockSum

/-! # Applying the character comparison to the inducing and ordinary parameters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation Matrix
open scoped Classical
universe u g r i o w t v k a l
set_option maxHeartbeats 3500000

namespace StarOrdinarySupport
section
variable {G : Type u} [Group G] [TopologicalSpace G]

private theorem model {n : ℕ} (ρ : G →* ComplexGL n)
    (hi : (matrixObject ρ).IsIrreducible) {b : IrreducibleBasis.{u,0} G}
    (he : matrixConstituents ρ = {b}) (w : G) :
    trace (ρ w).val = traceFunction (representative b) w := by
  unfold matrixConstituents at he
  split at he
  case isFalse => simp at he
  rename_i hc
  let Y : ContinuousObjects.{u,0} G := ⟨_,hc⟩
  have eq : basisOf Y hi = b := by
    simpa only [Multiset.singleton_inj] using (weilConstituents_irreducible Y hi).symm.trans he
  obtain ⟨e⟩ := (basisOf_eq_iff _ _ _).mp eq
  rw [← traceFunction_eq_of_equiv e]
  exact (trace_toLin'_eq _).symm

private theorem bounded {H : Type t} [Group H] [TopologicalSpace H]
    {n : ℕ} (hn : 0 < n) (π : ARep nonarchimedean H n) (f : H ≃* G)
    (b : IrreducibleBasis.{u,0} G) (k : ℕ+)
    (he : ∀ w, trace (π.val ((w,1),1)).val =
      traceFunction (representative b) (f w) * trace (GlobalGL.arthurHom k 1).val) :
    StarBoundedCharacter b := by
  let r : G →* ComplexGL n :=
    { toFun := fun w => π.val ((f.symm w,1),1)
      map_one' := by rw [map_one]; exact map_one π.val
      map_mul' := fun x y => by rw [← map_mul]; simp }
  refine ⟨⟨n,hn⟩,k,r,?_,fun w => ?_⟩
  · have hr : Set.range r = Set.range (aWeil π.val) := by
      ext y
      exact ⟨fun ⟨x,h⟩ => ⟨f.symm x,h⟩,fun ⟨x,h⟩ => ⟨f x,by
        change π.val ((f.symm (f x),1),1) = y
        rw [f.symm_apply_apply]; exact h⟩⟩
    change IsCompact (closure (Set.range r))
    rw [hr]
    exact π.property.2
  · change trace (π.val ((f.symm w,1),1)).val = _
    rw [he,f.apply_symm_apply]
    simp [mul_comm]

end

private theorem blockTrace {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {m n : ℕ+} (X : WeilArthurBlock F E m n) (ht : ∀ d, X.φ.val (1,d) = 1)
    (w : weilSubgroup F E) (d a : SL₂) :
    trace (X.A.val ((w,d),a)).val =
      traceFunction (representative X.base) w * trace (GlobalGL.arthurHom n a).val := by
  have h (z : SL₂) : X.φ.val (w,z) = X.φ.val (w,1) := by
    rw [show (w,z) = (w,1) * (1,z) by simp,map_mul,ht,mul_one]
  have e : X.φ.val (w,d) = wdWeil (artinNorm F E) X.φ w := (h d).trans (h _).symm
  rw [← model _ X.simple X.singleton, ← e]
  unfold trace
  rw [← Equiv.sum_comp (@finProdFinEquiv m.val n.val), Fintype.sum_prod_type,Finset.sum_mul]
  simp only [diag_apply, GlobalGL.arthurHom_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact X.tensor (w,d) a i i j j

private theorem traceMatch {n : ℕ} {a b g : ComplexGL n} (h : g * a = b * g) :
    trace a.val = trace b.val := by
  rw [← trace_units_conj g, ← Units.val_mul, h, Units.val_mul, Matrix.mul_assoc,
    Units.mul_inv, Matrix.mul_one]

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
local notation "X₀" => c.X.D.factors
local notation "O₀" => c.mark.ordinary
local notation "ν" => artinNorm c.X.D.factors.F c.X.D.factors.E
local notation "WS" => StarWeightString c.X.D.factors.F c.X.D.factors.E

private def source (j : (B.P c.pres.residual).I) : WS :=
  ⟨c.blocks.basis (c.blocks.label j),0,⟨_,B.C.arthurPos ((B.P c.pres.residual).block j)⟩⟩

private def ordinary (L : TableLabels B W) (j : (B.P (O₀).key).I) : WS :=
  ⟨c.blocks.basis (L.label (O₀).key j).1,0,(L.label (O₀).key j).2.toPNat'⟩

private def segment (Z : InitialSegmentLabels c) (h : HalfSegment Λ) : WS :=
  ⟨c.blocks.basis (Z.f h.ρ),h.mid,h.len⟩

omit [DecidableEq W] in
private theorem readSource (pres : B.Presents c.pres.residual) (w : weilSubgroup c.X.D.factors.F c.X.D.factors.E) :
    ((Finset.univ.val.map (source c)).map fun b => b.value w).sum =
      trace ((X₀).ψ₀.val ((w,(ν).diagonal w),(ν).diagonal w)).val := by
  obtain ⟨v,rfl⟩ := c.T.field₀.move.surjective w
  let d := (ν).diagonal (c.T.field₀.move v)
  obtain ⟨ψ,hψ,tr⟩ := c.T.inducingParam
  obtain ⟨σ,hσ,tσ⟩ := pres.1
  obtain ⟨g,hg⟩ := Quotient.exact (hψ.trans hσ.symm)
  have h : trace (ψ.val ((v,d),d)).val = trace (σ.val ((v,d),d)).val := traceMatch (hg _)
  rw [tr,tσ] at h
  refine Eq.trans ?_ h.symm
  simp only [ECR.Parameter.blocks,ECR.Catalog.expand,c.blocks.good,Multiset.map_zero,zero_add,
    add_zero,Multiset.map_map,Function.comp_def]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun j _ => ?_)
  rw [c.blocks.identifies,blockTrace _ (c.blocks.trivialDeligne j)]
  simp only [StarWeightString.value,source,c.blocks.weil,zpow_zero,one_mul]
  rfl

omit [DecidableEq W] in
private theorem readOrdinary (L : TableLabels B W) (pres : B.Presents (O₀).key)
    (good : (B.P (O₀).key).bad = 0)
    (Y : TemperedBlockLabels L c.blocks.basis (O₀).key (O₀).coord)
    (w : weilSubgroup c.X.D.factors.F c.X.D.factors.E) :
    ((Finset.univ.val.map (ordinary c L)).map fun b => b.value w).sum =
      character (O₀).φ (w,(ν).diagonal w) := by
  obtain ⟨v,rfl⟩ := (O₀).coord.move.surjective w
  let d := (ν).diagonal ((O₀).coord.move v)
  obtain ⟨ψ,hψ,tr⟩ := (O₀).parameter
  obtain ⟨σ,hσ,tσ⟩ := pres.1
  obtain ⟨g,hg⟩ := Quotient.exact (hψ.trans hσ.symm)
  have h : trace (ψ.val ((v,d),d)).val = trace (σ.val ((v,d),d)).val := traceMatch (hg _)
  rw [tr,tσ] at h
  refine Eq.trans ?_ h.symm
  simp only [ECR.Parameter.blocks,ECR.Catalog.expand,good,Multiset.map_zero,zero_add,
    add_zero,Multiset.map_map,Function.comp_def]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun j _ => ?_)
  rw [Y.trace_eq,model _ (Y.simple j) (Y.label j)]
  simp only [StarWeightString.value,ordinary,zpow_zero,one_mul]
  rfl

omit [DecidableEq W] in
private theorem readSegment (Z : InitialSegmentLabels c) (h : HalfSegment Λ) (hh : h ∈ c.mark.hnt.m₀)
    (w : weilSubgroup c.X.D.factors.F c.X.D.factors.E) :
    (segment c Z h).value w = character ((O₀).segment h) (w,(ν).diagonal w) := by
  simp only [StarWeightString.value,segment,← model _ ((O₀).simple _) (Z.label h hh)]
  unfold character trace
  rw [← Equiv.sum_comp (@finProdFinEquiv (S.deg h.ρ).val h.len.val), Fintype.sum_prod_type,
    Finset.mul_sum _ _ (((ν).half w : ℂ) ^ h.mid), Finset.sum_mul]
  simp only [Matrix.diag_apply, (O₀).formula h hh, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (_ * ·) (GlobalGL.arthurHom_apply _ _ j j)

end StarOrdinarySupport
open StarOrdinarySupport

/-- The Weil labels of the ordinary tempered blocks and of the original segments
occur among the block labels of the inducing co-tempered parameter. -/
theorem starOrdinarySupport : StarOrdinarySupportStatement.{u,g,r,i,o,w,t,v,k,a,l} := by
  intro support rigid V _ _ K B W _ J R Λ S ok c L Z pres ord good Y bound inf
  let s := Finset.univ.val.map (source c)
  let t₀ := Finset.univ.val.map (ordinary c L)
  let t₁ := c.mark.hnt.m₀.map (segment c Z)
  let m := c.mark.hnt.m₀.map (fun h =>
    (⟨_, c.mark.ordinary.segment h⟩ : Piece c.X.D.factors.F c.X.D.factors.E))
  let v := m.map (fun y => (⟨y.1, reflect c.X.D.factors.lift y.2⟩ :
    Piece c.X.D.factors.F c.X.D.factors.E))
  have hs : ∀ b ∈ s, StarBoundedCharacter b.base := by
    intro b hb
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
    let x := (B.P c.pres.residual).block j
    refine bounded (Nat.mul_pos (B.C.lPos x) (B.C.arthurPos x))
      (B.block c.pres.residual.G c.pres.residual.field_eq x) c.T.field₀.move.toMulEquiv
      _ (source c j).len (fun w => ?_)
    dsimp only [x,source]
    refine (c.blocks.identifies j w 1 1).trans ?_
    rw [blockTrace _ (c.blocks.trivialDeligne j),c.blocks.weil]
    rfl
  have ht : ∀ b ∈ t₀ + t₁, StarBoundedCharacter b.base := by
    intro b hb
    rcases Multiset.mem_add.mp hb with ho|hm
    · obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp ho
      let x := (B.P c.mark.ordinary.key).block j
      refine bounded (Nat.mul_pos (B.C.lPos x) (B.C.arthurPos x))
        (B.block c.mark.ordinary.key.G c.mark.ordinary.key.field_eq x)
        c.mark.ordinary.coord.move.toMulEquiv _ (ordinary c L j).len (fun w => ?_)
      dsimp only [x,ordinary]
      exact (Y.trace_eq j w 1 1).trans
        (congrArg (· * _) (model _ (Y.simple j) (Y.label j) _))
    · obtain ⟨h,hh,rfl⟩ := Multiset.mem_map.mp hm
      refine ⟨S.deg h.ρ,1,c.mark.ordinary.weil h.ρ,bound h hh,fun w => ?_⟩
      rw [model _ (c.mark.ordinary.simple _) (Z.label h hh)]
      simp [StarOrdinarySupport.segment]
  have h := support rigid s (t₀ + t₁) v hs ht
  have capture : ∀ b ∈ t₀ + t₁, ∃ a ∈ s, a.base = b.base := by
    apply h
    intro w
    rw [readSource c pres,Multiset.map_add,Multiset.sum_add,readOrdinary c L ord good Y]
    obtain ⟨g,hg⟩ := inf
    have he := traceMatch (hg w)
    let d := (artinNorm c.X.D.factors.F c.X.D.factors.E).diagonal w
    change trace (c.X.D.factors.ψ₀.val ((w,d),d)).val = character c.X.D.factors.φπ₀ (w,d) at he
    rw [he,c.mark.ordinary.decomposes.character_eq]
    simp only [paired,Multiset.map_cons,Multiset.sum_cons,Multiset.map_add,Multiset.sum_add,
      ← add_assoc]
    refine congrArg (· + _) (congrArg (_ + ·) ?_)
    simp only [t₁, Multiset.map_map,Function.comp_def]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => (readSegment c Z x hx w).symm)
  constructor
  · intro j
    obtain ⟨a,ha,e⟩ := capture (ordinary c L j) (Multiset.mem_add.mpr (.inl
      (Multiset.mem_map.mpr ⟨j, Finset.mem_univ _,rfl⟩)))
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨i,c.blocks.basis.injective e⟩
  · intro h hh
    obtain ⟨a,ha,e⟩ := capture (segment c Z h) (Multiset.mem_add.mpr (.inr
      (Multiset.mem_map.mpr ⟨h,hh,rfl⟩)))
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨i,c.blocks.basis.injective e⟩

end Langlands.Endoscopy.CoTempered
