import Langlands.Endoscopy.CoTempered.OrdinaryInduction

/-! # Realizing an ordinary piece by removing the two Levi extensions -/

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Langlands.Endoscopy.CoTempered
open OrdinaryInduction
universe g r h

set_option maxHeartbeats 2400000 in
private theorem ordinaryPiece {G : Type g} [Group G]
    {V W : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {A : ρ.IntertwiningMap ρ} {R : σ.IntertwiningMap σ}
    (M : AubertModel.{g,r,h} ρ A σ R) (P : Coefficients M.D M.I M.tempered)
    (hp : P.Regular M.ι M.temperedOperator M.operator) : Nonempty M.Ordinary := by
  obtain ⟨hR, hA, ⟨d⟩⟩ := hp
  let T := M.temperedOperator ≫ P.extension.inv
  let U := M.operator ≫ (P.target M.ι).hom ≫ M.I.map P.f'.inv
  have ht : T ≫ P.extension.hom = M.temperedOperator := by simp [T]
  have hu : U ≫ M.I.map P.f'.hom ≫ (P.target M.ι).inv = M.operator := by
    simp [U, ← Functor.map_comp_assoc]
  have hT : T ≠ 0 := fun h => hR (by rw [← ht, h, zero_comp])
  have hE : P.extension.hom ≠ 0 := fun h => hR (by rw [← ht, h, comp_zero])
  have hU : U ≠ 0 := fun h => hA (by rw [← hu, h, zero_comp])
  let C : AubertPiece M.D M.I M.ι M.temperedOperator M.operator :=
    { Xt := M.tempered
      Yt := P.Yt
      Zt := M.tempered
      inXt := 𝟙 _
      inZt := 𝟙 _
      T := T
      E := P.extension.hom
      tempered := by rw [ht, Category.id_comp, Category.comp_id]
      Xc := M.restricted
      Zc := M.restricted
      inXc := 𝟙 _
      inZc := 𝟙 _
      ιX := M.ι
      ιZ := M.ι
      dualX := by simp
      dualZ := by simp
      τ := P.τ
      τw := P.τw
      μ := P.target M.ι
      ιY := P.middle
      U := U
      E' := P.f'
      e := dualMap P.DL P.u P.v P.f.hom
      dualE := dualMap_inducedDualTargetIso P.comparison M.ι P.a P.b P.u P.v
        P.extension.hom P.f.hom (by simp [Coefficients.extension])
      coTempered := by rw [hu, Category.id_comp, Category.comp_id]
      deformation := d
      T_ne := hT
      U_ne := hU
      E_ne := hE
      irreducible := P.irreducible
      countable := P.countable }
  exact ⟨C, fun v => ⟨v, rfl⟩⟩

set_option maxHeartbeats 2600000 in
theorem ordinaryInduction : OrdinaryInductionStatement.{g,r,h} := by
  refine ⟨fun M P hp => ordinaryPiece M P hp, ?_⟩
  intro G L _ _ _ _ QL D _ _ _ J _ _ W V ι R A hR P hp
  let Q := SmoothRep.finiteLengthProperty.{g,r} G
  let lifted : W ≅ W := ObjectProperty.isoMk _
    (SmoothRep.mkIso (A := W.obj) (B := W.obj) ((SmoothRep.hom R.hom).ofBijective hR))
  let B := (SmoothRep.equivOfIso (Q.ι.mapIso (ι.symm ≪≫ D.mapIso lifted ≪≫ ι))).toLinearEquiv
  let M : AubertModel.{g,r,g} V.obj.representation (SmoothRep.hom A.hom)
      W.obj.representation (SmoothRep.hom R.hom) :=
    { H := G
      L := L
      restrict := MonoidHom.id G
      Q := Q
      QL := QL
      smooth := V.obj.isSmooth
      mem := V.property
      temperedSmooth := W.obj.isSmooth
      temperedMem := W.property
      D := D
      I := J
      ι := ι
      B := B
      transports := fun _ => rfl }
  refine ⟨M, ⟨?_, .inl (.inl (fun x => ⟨x, rfl⟩))⟩, ordinaryPiece M P hp⟩
  exact SmoothRep.finiteLengthProperty_stableUnderRetracts

end Langlands.Endoscopy.CoTempered
