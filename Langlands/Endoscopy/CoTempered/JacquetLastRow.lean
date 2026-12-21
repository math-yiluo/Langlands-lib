import Langlands.Endoscopy.CoTempered.JacquetProduct

/-! # The residual row at the last full derivative -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.JacquetEndpoint
open Langlands.Endoscopy.Classification Parameter Packet MixedEndpoint JacquetWord MixedTail
open Langlands.MoeglinWaldspurger.Derivation Langlands.Classification.LeftCuspidalDerivative
open JacquetSegments JacquetInsertion SmoothRep
open scoped Classical
universe u g r i o w t v k a l h f q j z
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L}

/-- Coordinates for the assigned row at the tempered residual key. -/
structure Row (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L) where
  row : B.AubertRow D.I c.T.τ
  assigned : row.Assigned D.dual
  good : (B.P row.swap.original).bad = 0
  index : (B.P c.T.τ).I ≃ (B.P row.swap.original).I
  label : ∀ j, T.L.label row.swap.original (index j) =
    (c.X.block, B.C.arthurDim ((B.P c.T.τ).block j))
  reads : ∀ j k, T.L.label row.swap.original j = T.L.label row.swap.original k →
    (B.P row.swap.original).block j = (B.P row.swap.original).block k
  generator : ∀ j, row.swap.quotient ((B.P c.T.τ).family.centralRelations.mkQ (e j)) =
    (B.P row.swap.original).family.centralRelations.mkQ (e (index j))
  fixed : D.I.dual (D.basis c.X.block) = D.basis c.X.block
  middle : ∀ j, ¬Even (B.C.arthurDim ((B.P c.T.τ).block j)) →
    (row.weights j).middle = {D.basis c.X.block}

/-- The residual class used as the tail of the negative product. -/
def tail (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) : TableIrr B :=
  ⟨(B.P c.T.τ).group, (B.packet c.T.τ).label c.T.residualOcc⟩

namespace Row
variable (P : Row c T D)

/-- The tempered dual of the residual packet member. -/
abbrev dual : TableOcc B :=
  ⟨P.row.swap.original,P.row.swap.tempered,P.good,P.assigned.choose.symm c.T.residualOcc⟩

private theorem value_eq {x y : StarMember.{g,r,i,o}} (e : x = y)
    {u : Option x.J} {v : Option y.J} (h : HEq u v) : x.value u = y.value v := by
  subst y
  rw [eq_of_heq h]

/-- The corrected generator on the dual row reads the given residual sign.
The uniform length follows from the actual derivative parameter. -/
theorem marked (hb : c.X.D.b = 1) (good : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j))
    (hp : TableOcc.param T.L P.dual = 0 + Multiset.replicate 2 (c.X.block,c.X.D.b)) :
    c.X.D.residualValue = T.system.cotValue P.dual c.X.block c.X.D.b := by
  obtain ⟨j,he,_⟩ := c.T.oddGood (by rw [hb]; exact odd_one) good
  let n := fun z => B.C.arthurDim ((B.P c.T.τ).block z)
  have len (z) : n z = c.X.D.b := by
    have hm : (c.X.block,n z) ∈ TableOcc.param T.L P.dual :=
      (TableOcc.mem_param _).mpr ⟨P.index z,P.label z⟩
    rw [hp,zero_add] at hm
    exact snd_eq_of_pair_eq (Multiset.mem_replicate.mp hm).2
  have fam : TableOcc.param T.L P.dual = ofFamily (fun _ => c.X.block) n := by
    change (Finset.univ.val.map (T.L.label P.row.swap.original)) = _
    rw [← Multiset.map_univ_val_equiv P.index, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => P.label z
  have ov : (B.P c.T.τ).family.overlapCharacter D.I.dual (fun z => (P.row.weights z).classes)
      P.row.iso ((B.P c.T.τ).family.centralRelations.mkQ (e j)) =
      correction (TableOcc.param T.L P.dual) c.X.block c.X.D.b := by
    have par (z z') (_ : D.basis c.X.block = D.basis c.X.block) : Even (n z) ↔ Even (n z') := by
      rw [len,len]
    rw [overlapCharacter_eq_correction P.row.weights _ P.row.iso D.I.invol
      (fun _ => D.basis c.X.block) (fun _ => P.fixed) P.middle par j, fam, ← len j,
      correction_ofFamily, correction_ofFamily]
    simp [n]
  have g := TableOcc.gen_of_label T.L (z := P.dual) (fun k k' e =>
    congrArg (fun z => (B.packet P.row.swap.original).pairing P.dual.occ z)
      ((B.P P.row.swap.original).family.gen_eq (P.reads k k' e))) (P.index j)
  rw [P.label] at g
  change TableOcc.gen T.L P.dual c.X.block (n j) = _ at g
  rw [len] at g
  have h := P.assigned.choose_spec.2 (P.assigned.choose.symm c.T.residualOcc)
    ((B.P c.T.τ).family.centralRelations.mkQ (e j))
  rw [Equiv.apply_symm_apply] at h
  have hv := value_eq c.T.residual (v := some j) he
  exact hv.trans (h.trans (congrArg₂ (fun x y : ℂ => x*y) ov
    ((congrArg (fun z => (B.packet P.row.swap.original).pairing P.dual.occ z)
      (P.generator j)).trans g.symm)))

include P in
/-- Detect the residual dual from a prescribed embedding into the ordered
negative product. At length two the entire word is one undivided power. -/
theorem identify (word : JacquetWordStatement.{f,q,max (r+1) g v})
    (A : JacquetAmbient c T D) (H : A.Laws) (L : JacquetRun T C.ρ)
    (act : JacquetHead.Action D.dual L.U) (hd : C.d = 2) (hb : c.X.D.b = 1)
    (Z : JacquetEmbedding.{f,q,_} L.N c.ambientClass (tail c) C.d C.m 0)
    {τ : TableOcc B} (hit : T.system.deriv C.ρ 2 (A.dual c.y.2) = some τ) : τ = P.dual := by
  let := Z.prime
  let := Z.ng
  have hn := (word Z.F Z.P Z.ρ Z.x Z.G Z.line Z.bound L.N C.d C.m 0 Z.z Z.D Z.π Z.start Z.last
    C.hd Z.offset Z.fits Z.finite Z.reads Z.sub).1
  rw [Z.source,Z.target,applyWord,rise,one_mul,atom] at hn
  have start : L.U.symm (TableOcc.code (A.dual c.y.2)) = c.ambientClass := by
    have he : L.U.symm (TableOcc.code (A.dual c.y.2)) =
        ⟨(B.P c.key).group,(B.packet c.key).label (c.N.matchOcc ⟨c.y.1,c.y.2⟩)⟩ :=
      JacquetHead.preimage act A.assigned _
    rw [he,c.N.preserves]
    rfl
  have last : L.U.symm (TableOcc.code P.dual) = tail c :=
    JacquetHead.preimage act P.assigned _
  have mult : (TableOcc.param T.L (A.dual c.y.2)).count (C.ρ,C.d) = C.m := by
    rw [H.param,Multiset.count_add,Multiset.count_replicate,
      ite_eq_right (show (c.X.block,c.X.D.b) ≠ (C.ρ,C.d) by
        intro h; have := snd_eq_of_pair_eq h; omega), add_zero]
    rfl
  have hsingle : T.spectrum.single C.ρ C.d (A.dual c.y.2) C.m = some τ := by
    rw [← mult,hd]
    exact hit
  have power := ((L.commute C.d C.hd).symm.power_single_iff C.m _ _ _).mp
    ((T.spectrum.single_eq_some_iff _ _ _ _ _).mp hsingle)
  change (L.N C.d ^ C.m) (Finsupp.single (L.U.symm (TableOcc.code (A.dual c.y.2))) 1) =
    Finsupp.single (L.U.symm (TableOcc.code τ)) C.m.factorial at power
  rw [start] at power
  rw [power] at hn
  apply T.code
  apply L.U.symm.injective
  rw [last]
  by_contra h
  exact hn (Finsupp.single_eq_of_ne (Ne.symm h))

end Row
end Langlands.Endoscopy.CoTempered.JacquetEndpoint
