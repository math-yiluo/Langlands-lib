import Langlands.Stabilization.Global.HeckeLocalFactors

/-! # Producing comparison rows from local intertwiners -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400
open Langlands.Archimedean
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

universe w i k z d a₁ b₁ c₁ y t

namespace FamilySystem.PositiveExpansion.Localization

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D : HeckeData F G} {A : FamilySystem.{w,i,0} D L a}
  {E : PositiveExpansion.{w,i,0,k,z} A} (K : Localization.{w,i,0,d,a₁,b₁,c₁,y,k,z} E)

private theorem simultaneous (h : HeckeIndividualFactorsStatement.{z,c₁})
    (C : ∀ e, K.CompactCoordinates e) (hs : K.SphericalSupport) (ho : K.LocalOccurrences C)
    (l : K.active) (j : ∀ v, (K.system v).E) (hj : ∀ v, j v = K.loc v (K.activeDatum l))
    (P : ∀ v, TestAction.{c₁} ((K.system v).volume (j v)) ((K.system v).Q (j v)))
    (hir : ∀ v, IsTopologicallyIrreducible (P v).π) (hu : ∀ v, (P v).PreservesInner) :
    let i := fun g : ∀ v, (K.system v).H (j v) => finiteSetInsertion F _ K.S fun v =>
      ((C (K.activeDatum l)).point v).symm (cast (congrArg (K.system v).H (hj v)) (g v))
    (E.rep l.val).OccursSeparately P i →
      (E.rep l.val).OccursAt P (K.B.target (K.activeDatum l)).outsideUnits i := by
  have he : j = fun v => K.loc v (K.activeDatum l) := funext hj
  subst j
  exact h (K.B.target (K.activeDatum l)) (E.rep l.val) P
    (MulEquiv.piCongrRight (C (K.activeDatum l)).point) (E.irreducible l.val)
    (hs.unitary l) hir hu (ho.visible l)

private theorem fromLocal (h : HeckeIndividualFactorsStatement.{z,c₁})
    (C : ∀ e, K.CompactCoordinates e) (hs : K.SphericalSupport) (hc : K.CoordinateData C)
    (ho : K.LocalOccurrences C) : K.LocalProducts C := by
  let m (e : K.U) (v : K.S) : PlaceGroupPoints F (A.group e.val) v.val ≃ₜ
      (K.system v).H (K.loc v e) :=
    { ((C e).point v).toEquiv with
      continuous_toFun := hc.forward e v
      continuous_invFun := hc.backward e v }
  refine ⟨fun e v => (m e v).t2Space, ?_, ?_, hc.forward, hc.backward, hc.calibrated,
    ho.unitary, ?_⟩
  · intro e v
    let := hc.finiteType e
    exact (m e v).locallyCompactSpace_iff.mp inferInstance
  · intro e v
    let := hc.finiteType e
    exact (m e v).symm.secondCountableTopology
  intro l
  exact simultaneous K h C hs ho l (fun v => (K.P v).coord (K.label l v)) (K.coordinate l)
    (fun v => (K.P v).rep (K.label l v)) (fun v => (K.P v).irreducible (K.label l v))
    (ho.unitary l) (ho.occurs l)

end FamilySystem.PositiveExpansion.Localization

open FamilySystem.PositiveExpansion.Localization in
theorem heckeLocalFactors : HeckeLocalFactorsStatement.{w,i,k,z,d,a₁,b₁,c₁,y,t} := by
  intro h hd ha hs hp hb F _ _ G _ W _ _ L a D A E K C hK hc ho
  have hP := fromLocal K h C hK hc ho
  refine ⟨hP, ?_⟩
  intro central hr
  obtain ⟨T,hT⟩ := (hd ha hs hp hb (F := F) (L := L) (a := a)).1 K C hP hK
  refine ⟨⟨hr.blocks, hr.twist, T, hr.stable, ?_, hr.standards, hr.charts⟩, hT⟩
  intro v e f
  obtain ⟨g,hg⟩ := hr.separate v e f
  exact ⟨g, hg, by rw [hr.transfer, hr.stable, hg]⟩

end Langlands.Stabilization.Global
