import Langlands.Endoscopy.Classification.ProperPairTwist
import Langlands.Endoscopy.Classification.ProperTwistRows
import Langlands.Representation.CuspidalSupport.CuspidalTensorAssociationProof

/-! # Common matrix models for twists of the inducing blocks -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.GeneralLinear
open Langlands.Classification Langlands.Correspondence Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u v w i f h o l
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{f} p}
    {e : ReciprocityCandidate F} {c : SupercuspidalMap.{f,0,max f h} F}

/-- Pullback of a Langlands head in fixed coordinates for each size. -/
def HeadAt (L : ℕ → LocalGroup.{f})
    (ι : ∀ n, (L n).X ≃* Langlands.GeneralLinear n F.Carrier) {n : ℕ}
    (d : LocalGroup.Irr.{f,max f h} (L n))
    (A : F.canonicalTopologicalData.Multisegment.{max f h,f}) : Prop :=
  letI := F.canonicalTopologicalData.topology
  ∃ π : SmoothRep.{0,f,max f h} ℂ (Langlands.GeneralLinear n F.Carrier),
    A.IsLanglandsHead π ∧ Nonempty (((L n).model d).representation.Equiv
      (π.representation.comp (ι n).toMonoidHom))

theorem HeadAt.changeSize {L : ℕ → LocalGroup.{f}}
    {ι : ∀ n, (L n).X ≃* Langlands.GeneralLinear n F.Carrier} {m n : ℕ}
    {d : LocalGroup.Irr.{f,max f h} (L m)}
    {A : F.canonicalTopologicalData.Multisegment.{max f h,f}}
    (hd : HeadAt.{f,h} (F := F) L ι d A) (q : m = n) :
    HeadAt.{f,h} (F := F) L ι (atSize L q d) A := by
  subst m
  exact hd

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,f,max f h,o} K} {T : B.GeneralLinear}
    {R : ∀ b, WeilRow F (B.C.lDim b)}
    {ι : ∀ n, (T.group n).X ≃* Langlands.GeneralLinear n F.Carrier}

/-- The same matrix coordinates work for all labels in each dimension. -/
def HeadModels (T : B.GeneralLinear) (c : SupercuspidalMap.{f,0,max f h} F)
    (R : ∀ b, WeilRow F (B.C.lDim b))
    (ι : ∀ n, (T.group n).X ≃* Langlands.GeneralLinear n F.Carrier) : Prop :=
  ∀ b, HeadAt.{f,h} (F := F) T.group ι (T.rep b) ((R b).spehLabel c (B.C.arthurDim b))

/-- The determinant twist of the block models follows from the Weil rows,
supercuspidal compatibility and identification of the determinant characters. -/
theorem HeadModels.blockTwists (models : T.HeadModels c R ι)
    (ht : SupercuspidalTwistCompatibility F e c) (b : B.C.Block)
    (G : BlockChart.{u,v,w,i,f,h,o,l} T b)
    (rows : letI := F.canonicalTopologicalData.topology
      ∀ η, B.C.character η → (∀ z, η (B.C.conjugate z) = (η z)⁻¹) →
      ∃ χ : QuasiCharacter F, (R b).TwistBy (R (B.C.twist η b)) e χ ∧
        G.detTwist η = (χ.toMonoidHom.comp Langlands.GeneralLinear.determinant).comp
          (ι (B.C.dim b)).toMonoidHom) : T.BlockTwists b G := by
  let := F.canonicalTopologicalData.topology
  intro η hη hη'
  obtain ⟨χ,hr,hχ⟩ := rows η hη hη'
  obtain ⟨π,hπ,⟨P⟩⟩ := models b
  have h := (models (B.C.twist η b)).changeSize (B.twist_dim η hη b)
  rw [B.twist_arthur η hη b] at h
  obtain ⟨τ,hτ,⟨Q⟩⟩ := h
  obtain ⟨E⟩ := hr.equiv ht π τ hπ hτ
  rw [hχ]
  exact ⟨(Q.trans (CuspidalSupport.equivComp E (ι _).toMonoidHom)).trans
    (twistEquiv ((χ.toMonoidHom.comp Langlands.GeneralLinear.determinant).comp
      (ι (B.C.dim b)).toMonoidHom) P.symm)⟩

/-- Pass to the actual irreducible class using the identity matrix coordinates
once the two sizes are identified. -/
private theorem label (n d : ℕ) (he : n = d)
    (A : F.canonicalTopologicalData.Multisegment.{max f h,f}) :
    letI := F.canonicalTopologicalData.topology
    ∀ π : SmoothRep.{0,f,max f h} ℂ (Langlands.GeneralLinear d F.Carrier),
    π.IsIrreducible → A.IsLanglandsHead π →
    ∃ r : LocalGroup.Irr.{f,max f h} (matrixGroup F n),
      HeadAt.{f,h} (F := F) (matrixGroup F) (fun _ => MulEquiv.refl _) r A ∧
      ∃ g : (matrixGroup F n).X ≃ₜ* Langlands.GeneralLinear d F.Carrier,
        Nonempty (((matrixGroup F n).model r).representation.Equiv
          (π.representation.comp g.toMulEquiv.toMonoidHom)) := by
  subst n
  let D := F.canonicalTopologicalData
  let := D.topology
  intro π hi hp
  let r := SmoothRep.irreducibleIsoClass π hi
  obtain ⟨hr,heq⟩ := r.exists_eq.choose_spec
  have ha := (CuspidalSupport.cuspidalEmbedding F D d r.exists_eq.choose hr).1
  have E := (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv hr hi).mp heq
  exact ⟨⟨r,ha⟩,⟨π,hp,E⟩,ContinuousMulEquiv.refl _,E⟩

/-- The two-string construction can use the identity coordinates at every size. -/
theorem matrix_heads (B : PacketTable.{u,v,w,i,f,max f h,o} K)
    (R : ∀ b, WeilRow F (B.C.lDim b)) (hc : SupercuspidalDeterminantCompatibility F e c) :
    ∃ r : ∀ b, LocalGroup.Irr.{f,max f h} (matrixGroup F (B.C.dim b)),
      let L : B.GeneralLinear := ⟨matrixGroup F,r⟩
      L.FromRows F c R ∧ L.HeadModels c R (fun _ => MulEquiv.refl _) := by
  let A := F.canonicalTopologicalData
  let := A.topology
  have aux (b : B.C.Block) :
      ∃ r : LocalGroup.Irr.{f,max f h} (matrixGroup F (B.C.dim b)),
        HeadAt.{f,h} (F := F) (matrixGroup F) (fun _ => MulEquiv.refl _) r
          ((R b).spehLabel c (B.C.arthurDim b)) ∧
        ∃ (D : SpehDatum.{f,h} F A)
          (π : SmoothRep.{0,f,max f h} ℂ (Langlands.GeneralLinear D.degree F.Carrier))
          (g : (matrixGroup F (B.C.dim b)).X ≃ₜ* Langlands.GeneralLinear D.degree F.Carrier),
          (R b).Matches c (B.C.arthurDim b) D ∧
          IsIrreducibleQuotient D.centeredInduced.representation π.representation ∧
          Nonempty (((matrixGroup F (B.C.dim b)).model r).representation.Equiv
            (π.representation.comp g.toMulEquiv.toMonoidHom)) := by
    obtain ⟨D,hm⟩ := (R b).exists_match c _ (B.C.arthurPos b)
    obtain ⟨hr,hd⟩ := (R b).discrete hc hm
    obtain ⟨π,hπ⟩ := spehExistenceUniqueness.{f,h} F A D hd
    have he : B.C.dim b = D.degree := by
      change B.C.lDim b * B.C.arthurDim b = D.length * D.rank
      rw [hm.1,hr,Nat.mul_comm]
    obtain ⟨r,h,g,hg⟩ := label.{f,h} (F := F) _ _ he _ π hπ.2.1.1
      ((R b).spehHead hc hm π hπ.2.1)
    exact ⟨r,h,D,π,g,hm,hπ.2.1,hg⟩
  exact ⟨fun b => (aux b).choose,fun b => (aux b).choose_spec.2,fun b => (aux b).choose_spec.1⟩

end Langlands.Endoscopy.Classification.PacketTable.GeneralLinear
