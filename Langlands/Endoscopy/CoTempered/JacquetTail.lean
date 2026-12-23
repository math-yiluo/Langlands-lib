import Langlands.Endoscopy.CoTempered.JacquetSource
import Langlands.Endoscopy.CoTempered.JacquetOriginal
import Langlands.Endoscopy.CoTempered.SelectedReflectionProof

/-! # Tempered tails of the two standard modules -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne _root_.Matrix
open Langlands.VirtualRepresentation.Weil JacquetSegments JacquetBlocks
open scoped Classical
universe u g r i o w t v k a l h s₁ s₂ s₃
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}

/-- Two common-place readings of a single key give conjugate ordinary parameters. -/
theorem JacquetSource.Tail.simConj {P : StarPlace.{u,t} V} {x y : Key K}
    (I : JacquetSource.Tail P x) (J : JacquetSource.Tail P y) (eq : x = y) :
    SimConj (pieceValue ⟨_,I.φ⟩) (pieceValue ⟨_,J.φ⟩) := by
  subst y
  have ss := (completeReducibility P.F P.E x.G.degree).1
  apply pieceValue_simConj
  apply class_eq_of_character_eq (ss _) (ss _)
  rintro ⟨v,d⟩
  obtain ⟨w,rfl⟩ := I.move.surjective v
  have ew : I.move w = J.move w := Subtype.ext (by rw [I.agrees,J.agrees])
  obtain ⟨ψ,hψ,hi⟩ := I.parameter
  obtain ⟨σ,hσ,hj⟩ := J.parameter
  obtain ⟨g,hg⟩ := Quotient.exact (hψ.trans hσ.symm)
  have ht : trace (ψ.val ((w,d),1)).val = trace (σ.val ((w,d),1)).val := by
    have e := congrArg Units.val (hg ((w,d),1))
    simp only [Units.val_mul] at e
    rw [← trace_units_conj g,e,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
  rw [hi,hj,← ew] at ht
  exact ht

namespace JacquetTail
variable {Λ : Type l} (S : StandardModules.{g,r,l} Λ)

/-- Total GL degree of the segments before adjoining their conjugate duals. -/
def weight (m : HalfMultisegment Λ) : ℕ :=
  (m.map fun j => (S.deg j.ρ).val * j.len.val).sum

theorem weight_removed (δ : Λ) (d m n : ℕ) (hm : 0 < m) :
    weight S (removed δ d m n) = (S.deg δ).val * (m+n) := by
  simp [weight,removed,seg,ECR.NegativePacking.interval]
  rw [show m+n = (m-1)+(n+1) by omega]
  ring

private theorem sym {G H : Index (Quadratic V)} (h : G.SameFamily H) : H.SameFamily G := by
  cases G <;> cases H <;> simp_all [Index.SameFamily]

private theorem trans {G H I : Index (Quadratic V)} (h : G.SameFamily H)
    (e : H.SameFamily I) : G.SameFamily I := by
  cases G <;> cases H <;> cases I <;> simp_all [Index.SameFamily]

variable {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {y : Key K} {p : B.Presentation y} {Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} p T.L}
    {A : JacquetRank c.T p} {cat : BlockTraceCatalog B}
    {Q : StarSource (A.inducing cat) S Z.inducing} {δ : Λ} {m n : ℕ}

local notation "O₀" => c.mark.ordinary

private theorem lineDegree (source : matrixConstituents ((O₀).weil δ) = {c.blocks.basis C.ρ}) :
    (S.deg δ).val = c.X.dim C.ρ := by
  have h : (S.deg δ).val = (c.blocks.basis C.ρ).1.val := by
    unfold matrixConstituents at source
    split at source
    next hc =>
      have he := weilConstituents_irreducible ⟨matrixObject ((O₀).weil δ),hc⟩ ((O₀).simple δ)
      rw [he, Multiset.singleton_inj] at source
      rw [← source]
      change _ = Module.finrank ℂ (Fin (S.deg δ) → ℂ)
      simp
    next => simp at source
  have mem := C.mem C.d le_rfl C.dt rfl
  simp only [c.blocks.blocks, ofFamily] at mem
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp mem
  have he : c.blocks.label j = C.ρ := (Prod.mk.inj hj).1
  rw [h,← he,c.blocks.dim,c.blocks.weil]
  change Module.finrank ℂ (Fin (B.C.lDim ((B.P c.pres.residual).block j)) → ℂ) = _
  simp

private theorem index (hm : 0 < m) (source : matrixConstituents ((O₀).weil δ) = {c.blocks.basis C.ρ})
    (degree : c.X.D.factors.n = p.residual.G.degree + 2 * c.X.dim C.ρ * (m+n))
    (parts : c.mark.hnt.m₀ = Q.m₀ + removed δ C.d m n) : (O₀).key.G = Q.key.G := by
  apply SelectedReflection.same_index
  · exact trans (sym (trans c.pres.same (O₀).same)) (trans A.change.same (trans p.same Q.same))
  have old : c.X.D.factors.n = (O₀).key.G.degree + 2 * weight S c.mark.hnt.m₀ := by
    simpa only [Multiset.map_cons,Multiset.sum_cons,degree_paired,Multiset.map_map,weight,
      Function.comp_def] using (O₀).decomposes.degree_eq
  have new : p.residual.G.degree = Q.key.G.degree + 2 * weight S Q.m₀ := by
    rw [(A.inducing cat).degree₀]
    simpa only [Multiset.map_cons,Multiset.sum_cons,degree_paired,Multiset.map_map,weight,
      Function.comp_def] using Q.decomposes.degree_eq
  have add (a b : HalfMultisegment Λ) : weight S (a + b) = weight S a + weight S b := by
    simp [weight]
  rw [parts,add,weight_removed _ _ _ _ _ hm,lineDegree source] at old
  rw [new,mul_assoc 2 (c.X.dim C.ρ)] at degree
  omega

/-- The recovered tempered member determines the key. The original tail has
only good blocks and the table detects this property from occurrence codes. -/
theorem compare (hm : 0 < m)
    (source : matrixConstituents ((O₀).weil δ) = {c.blocks.basis C.ρ})
    (degree : c.X.D.factors.n = p.residual.G.degree + 2 * c.X.dim C.ρ * (m+n))
    (good : (B.P (O₀).key).bad = 0)
    (nobad : ∀ (x : TableOcc B) (y : Key K) (j : (B.packet y).Occ), y.G.Tempered y.ψ →
      x.code = ⟨(B.P y).group,(B.packet y).label j⟩ → (B.P y).bad = 0)
    (recov : JacquetRecovery.{g,r,l,s₁,s₂,s₃} S
      (c.X.D.inducing.packet.label c.X.D.inducing.occ) ((B.packet Q.key).label Q.occ)
      Q.m₀ δ C.d m n) :
    SimConj (pieceValue ⟨_,(O₀).φ⟩) (pieceValue ⟨_,Q.φ⟩) := by
  obtain ⟨tail,parts,_⟩ := recov.recover C.hd hm c.mark.hnt.standard₀ Q.standard
  have group := B.unique ((B.group_eq (O₀).key).trans
    ((index (Q := Q) hm source degree parts).trans (B.group_eq Q.key).symm))
  let x : TableOcc B := ⟨(O₀).key,(O₀).temp,good,(O₀).occ⟩
  have eq : x.code = ⟨(B.P Q.key).group,(B.packet Q.key).label Q.occ⟩ :=
    Sigma.ext group ((O₀).label.symm.trans (Sigma.mk.inj tail.symm).2)
  let y : TableOcc B := ⟨Q.key,Q.temp,nobad x Q.key Q.occ Q.temp eq,Q.occ⟩
  have e : (O₀).key = Q.key := congrArg TableOcc.key (T.code (a₁ := x) (a₂ := y) eq)
  let P := c.X.D.factors.place c.T.base
  let I : JacquetSource.Tail P (O₀).key := ⟨(O₀).coord.move,(O₀).coord.agrees,(O₀).φ,(O₀).parameter⟩
  let J : JacquetSource.Tail P Q.key := ⟨Q.coord.move,Q.coord.agrees,Q.φ,Q.parameter⟩
  exact I.simConj J e

set_option maxHeartbeats 1200000 in
/-- Full lowering, including the case where the top coincides with the bottom. -/
theorem compareA (Q : StarSource (A.inducing cat) S Z.inducing) (C : StarChain c.X.φ₀ c.X.p₀)
    {e : StarCoordinates c.X.D.factors Z.occ.key.G c.T.base}
    (labels : TemperedBlockLabels T.L c.blocks.basis Z.occ.key e)
    (source : matrixConstituents ((O₀).weil δ) = {c.blocks.basis C.ρ})
    (good : (B.P (O₀).key).bad = 0)
    (nobad : ∀ (x : TableOcc B) (y : Key K) (j : (B.packet y).Occ), y.G.Tempered y.ψ →
      x.code = ⟨(B.P y).group,(B.packet y).label j⟩ → (B.P y).bad = 0)
    (param : TableOcc.param T.L Z.occ = residualA c.X.φ₀ C.ρ C.d C.t C.m)
    (recov : JacquetRecovery.{g,r,l,s₁,s₂,s₃} S
      (c.X.D.inducing.packet.label c.X.D.inducing.occ) ((B.packet Q.key).label Q.occ)
      Q.m₀ δ C.d C.m ((C.t-C.d)/2)) :
    SimConj (pieceValue ⟨_,(O₀).φ⟩) (pieceValue ⟨_,Q.φ⟩) := by
  have hm : 0 < C.m := Multiset.count_pos.mpr (C.mem C.d le_rfl C.dt rfl)
  refine JacquetTail.compare (Z := Z) (Q := Q) (C := C) (δ := δ) hm source ?_ good nobad recov
  have low := JacquetRetained.degree (τ := Z.occ) (L := T.L) c.blocks labels (param.symm ▸ retainsA C)
  rw [param] at low
  have eq := dim_residualA c.X.dim (φ := c.X.φ₀) (ρ := C.ρ) (d := C.d) (t := C.t)
    (m := C.m) rfl hm C.hd (C.mem C.t C.dt le_rfl C.parity) C.dt C.parity.symm
  rw [low] at eq
  exact c.X.degree.symm.trans eq

set_option maxHeartbeats 1200000 in
/-- Predecessor lowering removes only `m-1` singletons. -/
theorem compareB (Q : StarSource (A.inducing cat) S Z.inducing) (C : StarChain c.X.φ₀ c.X.p₀)
    {e : StarCoordinates c.X.D.factors Z.occ.key.G c.T.base}
    (labels : TemperedBlockLabels T.L c.blocks.basis Z.occ.key e)
    (source : matrixConstituents ((O₀).weil δ) = {c.blocks.basis C.ρ})
    (good : (B.P (O₀).key).bad = 0)
    (nobad : ∀ (x : TableOcc B) (y : Key K) (j : (B.packet y).Occ), y.G.Tempered y.ψ →
      x.code = ⟨(B.P y).group,(B.packet y).label j⟩ → (B.P y).bad = 0)
    (hb : C.CaseB) (param : TableOcc.param T.L Z.occ = residualB c.X.φ₀ C.ρ C.d C.m)
    (recov : JacquetRecovery.{g,r,l,s₁,s₂,s₃} S
      (c.X.D.inducing.packet.label c.X.D.inducing.occ) ((B.packet Q.key).label Q.occ)
      Q.m₀ δ C.d (C.m-1) 0) :
    SimConj (pieceValue ⟨_,(O₀).φ⟩) (pieceValue ⟨_,Q.φ⟩) := by
  have hm : 0 < C.m - 1 := Nat.sub_pos_of_lt hb.2.2.1
  refine JacquetTail.compare (Z := Z) (Q := Q) (C := C) (δ := δ) hm source ?_ good nobad recov
  have low := JacquetRetained.degree (τ := Z.occ) (L := T.L) c.blocks labels (param.symm ▸ retainsB C hb)
  rw [param] at low
  have eq := dim_residualB c.X.dim (φ := c.X.φ₀) (ρ := C.ρ) (d := C.d) (m := C.m) rfl C.hd
  rw [low] at eq
  exact c.X.degree.symm.trans eq

end JacquetTail
end Langlands.Endoscopy.CoTempered
