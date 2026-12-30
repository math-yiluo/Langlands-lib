import Langlands.Endoscopy.Classification.ProperTwistHeads

/-! # Common matrix coordinates for the quotients of the centered strings -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.GeneralLinear
open Langlands.Classification Langlands.Correspondence Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i f h o
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{f} p}
    {e : ReciprocityCandidate F} {c : SupercuspidalMap.{f,0,max f h} F}
local instance fieldTopology (F : PadicField.{f} p) : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

section Size
variable {L : ℕ → LocalGroup.{f}}
    (ι : ∀ n, (L n).X ≃ₜ* Langlands.GeneralLinear n F.Carrier) {n m : ℕ}

/-- Use the coordinates of the given block dimension at a propositionally equal degree. -/
def atDegree (q : n = m) : (L n).X ≃ₜ* Langlands.GeneralLinear m F.Carrier := by
  subst m
  exact ι n

private theorem pull_iff (q : n = m) (d : LocalGroup.Irr.{f,max f h} (L n))
    {A : F.canonicalTopologicalData.Multisegment.{max f h,f}}
    {π : SmoothRep.{0,f,max f h} ℂ (Langlands.GeneralLinear m F.Carrier)}
    (hp : A.IsLanglandsHead π) :
    HeadAt.{f,h} (F := F) L (fun k => (ι k).toMulEquiv) d A ↔
    Nonempty (((L n).model d).representation.Equiv
      (π.representation.comp (atDegree (F := F) ι q).toMulEquiv.toMonoidHom)) := by
  subst m
  constructor
  · rintro ⟨τ,ht,⟨P⟩⟩
    obtain ⟨i⟩ := AssemblyUniqueness.nonempty_iso_of_isLanglandsHead.{f,h} ht hp
    exact ⟨P.trans (CuspidalSupport.equivComp (SmoothRep.equivOfIso i)
      (ι n).toMulEquiv.toMonoidHom)⟩
  · exact fun h => ⟨π,hp,h⟩

private def innerEquiv {G H V : Type*} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ H V) (a b : G →* H) (g : H) (hg : ∀ x, g * a x = b x * g) :
    Representation.Equiv (π.comp a) (π.comp b) where
  toLinearMap := π g
  isIntertwining' x := by
    change π g * π (a x) = π (b x) * π g
    rw [← map_mul,hg,map_mul]
  invFun := π g⁻¹
  left_inv v := LinearMap.congr_fun (show π g⁻¹ * π g = 1 by
    rw [← map_mul,inv_mul_cancel,map_one]) v
  right_inv v := LinearMap.congr_fun (show π g * π g⁻¹ = 1 by
    rw [← map_mul,mul_inv_cancel,map_one]) v

end Size

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,f,max f h,o} K} {T : B.GeneralLinear}
    {R : ∀ b, WeilRow F (B.C.lDim b)}
    {ι : ∀ n, (T.group n).X ≃ₜ* Langlands.GeneralLinear n F.Carrier}

/-- The isomorphisms witnessing `FromRows` agree with one fixed system of
matrix coordinates up to an inner automorphism for each block. -/
def CoherentRows (T : B.GeneralLinear) (c : SupercuspidalMap.{f,0,max f h} F)
    (R : ∀ b, WeilRow F (B.C.lDim b))
    (ι : ∀ n, (T.group n).X ≃ₜ* Langlands.GeneralLinear n F.Carrier) : Prop :=
  ∀ b, let H := T.group (B.C.dim b)
       ∃ (D : SpehDatum.{f,h} F F.canonicalTopologicalData)
         (π : SmoothRep.{0,f,max f h} ℂ (Langlands.GeneralLinear D.degree F.Carrier))
         (a : H.X ≃ₜ* Langlands.GeneralLinear D.degree F.Carrier),
         (R b).Matches c (B.C.arthurDim b) D ∧
         IsIrreducibleQuotient D.centeredInduced.representation π.representation ∧
         Nonempty (((H.model (T.rep b)).representation).Equiv
           (π.representation.comp a.toMulEquiv.toMonoidHom)) ∧
         ∃ (q : B.C.dim b = D.degree) (g : Langlands.GeneralLinear D.degree F.Carrier),
           ∀ x, g * a x = atDegree (F := F) ι q x * g

theorem CoherentRows.fromRows (h : T.CoherentRows c R ι) : T.FromRows F c R := by
  intro b
  obtain ⟨D,π,a,hm,hπ,he,_⟩ := h b
  exact ⟨D,π,a,hm,hπ,he⟩

theorem HeadModels.quotient (h : T.HeadModels c R (fun k => (ι k).toMulEquiv))
    (hc : SupercuspidalDeterminantCompatibility F e c) (b : B.C.Block)
    {D : SpehDatum.{f,h} F F.canonicalTopologicalData} (hm : (R b).Matches c (B.C.arthurDim b) D)
    {π : SmoothRep.{0,f,max f h} ℂ (Langlands.GeneralLinear D.degree F.Carrier)}
    (hπ : IsIrreducibleQuotient D.centeredInduced.representation π.representation)
    (q : B.C.dim b = D.degree) :
    Nonempty (((T.group (B.C.dim b)).model (T.rep b)).representation.Equiv
      (π.representation.comp (atDegree (F := F) ι q).toMulEquiv.toMonoidHom)) :=
  (pull_iff (F := F) ι q _ ((R b).spehHead hc hm π hπ)).mp (h b)

theorem coherentRows_iff (hc : SupercuspidalDeterminantCompatibility F e c) :
    T.CoherentRows c R ι ↔ T.HeadModels c R (fun k => (ι k).toMulEquiv) := by
  constructor
  · intro h b
    obtain ⟨D,π,a,hm,hπ,⟨E⟩,q,g,hg⟩ := h b
    apply (pull_iff (F := F) ι q _ ((R b).spehHead hc hm π hπ)).mpr
    exact ⟨E.trans (innerEquiv π.representation a.toMulEquiv.toMonoidHom
      (atDegree (F := F) ι q).toMulEquiv.toMonoidHom g hg)⟩
  · intro h b
    obtain ⟨D,hm⟩ := (R b).exists_match c _ (B.C.arthurPos b)
    obtain ⟨hr,hd⟩ := (R b).discrete hc hm
    obtain ⟨π,hπ⟩ := spehExistenceUniqueness.{f,h} F F.canonicalTopologicalData D hd
    have q : B.C.dim b = D.degree := by
      change B.C.lDim b * B.C.arthurDim b = D.length * D.rank
      rw [hm.1,hr,Nat.mul_comm]
    exact ⟨D,π,atDegree (F := F) ι q,hm,hπ.2.1,h.quotient (ι := ι) hc b hm hπ.2.1 q,
      q,1,fun _ => by rw [one_mul,mul_one]⟩

end Langlands.Endoscopy.Classification.PacketTable.GeneralLinear
