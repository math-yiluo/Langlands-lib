import Langlands.Endoscopy.CoTempered.AubertComparisonStatement
import Langlands.Endoscopy.CoTempered.NormalizedAubertProof

/-! # The Aubert comparison on an induction

This file proves `AubertComparisonStatement`: Corollary B.3.3 of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, applied on each piece of an Aubert model, compares the two
operators on the induced representation.
-/

namespace Langlands.Endoscopy.CoTempered
open CategoryTheory

universe g r h

namespace AubertPiece
variable {H : Type h} [Group H] [TopologicalSpace H] {L : Type h} [Group L] [TopologicalSpace L]
  {Q : ObjectProperty (SmoothRep.{0, h, r} ℂ H)} {QL : ObjectProperty (SmoothRep.{0, h, r} ℂ L)}
  {D : Q.FullSubcategory ⥤ Q.FullSubcategory} {I : QL.FullSubcategory ⥤ Q.FullSubcategory}
  {W V : Q.FullSubcategory} {ι : D.obj W ≅ V} {R : W ⟶ W} {A : V ⟶ V}

/-- On a piece, the transported image of the tempered operator is the transported image
of `T ≫ E` followed by the map of the target. -/
theorem comp_dual (P : AubertPiece D I ι R A) :
    P.inXc ≫ dualMap D ι ι R = dualMap D P.ιX P.ιZ (P.T ≫ P.E) ≫ P.inZc := by
  have hX : P.inXc ≫ ι.inv = P.ιX.inv ≫ D.map P.inXt := by
    rw [Iso.comp_inv_eq, Category.assoc, P.dualX, Iso.inv_hom_id_assoc]
  unfold dualMap
  rw [← Category.assoc P.inXc, hX, Category.assoc, ← Functor.map_comp_assoc, P.tempered]
  simp only [Functor.map_comp, Category.assoc]
  rw [P.dualZ]

/-- Corollary B.3.3 on a piece: the transported image of the tempered operator and the
operator `A` agree on the piece up to a nonzero constant. -/
theorem proportional [D.Additive] [D.Faithful] [I.Additive] [I.Linear ℂ]
    (P : AubertPiece D I ι R A) :
    ∃ c : ℂ, c ≠ 0 ∧ P.inXc ≫ dualMap D ι ι R = c • (P.inXc ≫ A) := by
  obtain ⟨c, hc, hP⟩ := normalizedAubert Q QL D I P.ιX P.ιY (P.ιZ ≪≫ P.μ) P.T P.E P.U P.E'
    P.e P.dualE P.deformation P.T_ne P.U_ne P.E_ne P.irreducible P.countable
  refine ⟨c, hc, ?_⟩
  have hZ : dualMap D P.ιX P.ιZ (P.T ≫ P.E) =
      dualMap D P.ιX (P.ιZ ≪≫ P.μ) (P.T ≫ P.E) ≫ P.μ.inv := by
    simp [dualMap]
  rw [P.comp_dual, P.coTempered, hZ, hP]
  simp only [Linear.smul_comp, Category.assoc]

end AubertPiece

namespace AubertModel
variable {G : Type g} [Group G] {V : Type r} [AddCommGroup V] [Module ℂ V]
  {W : Type r} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {A : ρ.IntertwiningMap ρ}
  {σ : Representation ℂ G W} {R : σ.IntertwiningMap σ}

/-- On the image of a piece, `B` is a nonzero multiple of `A`. -/
theorem piece_apply (M : AubertModel.{g, r, h} ρ A σ R)
    (P : AubertPiece M.D M.I M.ι M.temperedOperator M.operator) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, M.B (SmoothRep.hom P.inXc.hom y) =
      c • A (SmoothRep.hom P.inXc.hom y) := by
  obtain ⟨c, hc, hP⟩ := P.proportional
  refine ⟨c, hc, fun y => ?_⟩
  rw [M.transports]
  exact congrArg (fun f => SmoothRep.hom f.hom y) hP

/-- `B` sends the image of a piece into the image of its target. -/
theorem piece_maps (M : AubertModel.{g, r, h} ρ A σ R)
    (P : AubertPiece M.D M.I M.ι M.temperedOperator M.operator) (y : P.Xc.obj) :
    ∃ z, M.B (SmoothRep.hom P.inXc.hom y) = SmoothRep.hom P.inZc.hom z := by
  refine ⟨SmoothRep.hom (dualMap M.D P.ιX P.ιZ (P.T ≫ P.E)).hom y, ?_⟩
  rw [M.transports]
  exact congrArg (fun f => SmoothRep.hom f.hom y) P.comp_dual

end AubertModel

theorem aubertComparison : AubertComparisonStatement.{g, r, h} := by
  intro G _ V _ _ W _ _ ρ A σ R M
  constructor
  · intro O
    obtain ⟨c, hc, hB⟩ := M.piece_apply O.piece
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    ext v
    obtain ⟨y, rfl⟩ := O.onto v
    change A _ = c⁻¹ • M.B _
    rw [hB y, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · intro C
    choose c hc hB using fun b => M.piece_apply (C.piece b)
    let S : SupportDecomposition ρ M.B :=
      { space := C.space
        compl := C.compl
        swap := C.swap
        exchange := C.exchange
        perm := C.perm
        permutes := by
          intro b x hx
          obtain ⟨y, rfl⟩ := C.covers b x hx
          obtain ⟨z, hz⟩ := M.piece_maps (C.piece b) y
          rw [hz]
          exact C.target b z }
    refine ⟨S, fun b => (c b)⁻¹, rfl, rfl, rfl, fun b => ⟨inv_ne_zero (hc b), ?_⟩⟩
    intro x hx
    obtain ⟨y, rfl⟩ := C.covers b x hx
    rw [hB b y, smul_smul, inv_mul_cancel₀ (hc b), one_smul]

end Langlands.Endoscopy.CoTempered
