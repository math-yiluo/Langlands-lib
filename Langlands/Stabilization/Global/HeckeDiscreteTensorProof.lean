import Langlands.Stabilization.Global.HeckeDiscreteTensor

/-! # Product bases on the ordinary discrete expansion -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2400
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Archimedean
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL Langlands.Endoscopy.Data
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global

universe u i w d a₁ b₁ c₁ y k z

namespace FamilySystem.PositiveExpansion.Localization

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D : HeckeData F G} {A : FamilySystem.{w,i,0} D L a}
  {E : PositiveExpansion.{w,i,0,k,z} A} (K : Localization.{w,i,0,d,a₁,b₁,c₁,y,k,z} E)

private theorem basisAt (ho : HeckeOutsideHaarStatement) (hs : HeckeSphericalTensorStatement.{z,c₁})
    (hp : HeckePureTensorsStatement.{z,c₁}) (C : ∀ e, K.CompactCoordinates e)
    (hC : K.LocalProducts C) (hK : K.SphericalSupport) (l : K.active)
    (j : ∀ v, (K.system v).E) (hj : ∀ v, j v = K.loc v (K.activeDatum l))
    (P : ∀ v, TestAction.{c₁} ((K.system v).volume (j v)) ((K.system v).Q (j v)))
    (hir : ∀ v, IsTopologicallyIrreducible (P v).π) (hu : ∀ v, (P v).PreservesInner)
    (he : (E.rep l.val).OccursAt P (K.B.target (K.activeDatum l)).outsideUnits
      (fun h => finiteSetInsertion F _ K.S fun v => ((C (K.activeDatum l)).point v).symm
        (cast (congrArg (K.system v).H (hj v)) (h v)))) :
    ∃ R : (E.rep l.val).ProductBasis P (K.B.target (K.activeDatum l)).outsideUnits
      ((A.H (E.coord l.val)).outsideValue (K.B.target (K.activeDatum l)).K (finitePlacesIn K.S))
      (fun x v => cast (congrArg (K.system v).H (hj v).symm)
        ((C (K.activeDatum l)).point v (atPlace F _ v.val x))),
        (∏ v, (C (K.activeDatum l)).scale v) * (R.c : ℂ) = 1 := by
  have hj' : j = fun v => K.loc v (K.activeDatum l) := funext hj
  subst j
  let e := K.activeDatum l
  let H := fun v => (K.system v).H (K.loc v e)
  let : ∀ v, T2Space (H v) := hC.hausdorff e
  let : ∀ v, LocallyCompactSpace (H v) := hC.compact e
  let : ∀ v, SecondCountableTopology (H v) := hC.countable e
  let m : (∀ v : K.S, PlaceGroupPoints F (A.group (E.coord l.val)) v.val) ≃ₜ* (∀ v, H v) :=
    { MulEquiv.piCongrRight (C e).point with
      continuous_toFun := continuous_pi fun v => (hC.forward e v).comp (continuous_apply v)
      continuous_invFun := continuous_pi fun v => (hC.backward e v).comp (continuous_apply v) }
  obtain ⟨T⟩ := hs ho (K.B.target e) (hK.trivial l) (E.rep l.val) P m (E.irreducible l.val)
    (hK.unitary l) hir hu (hK.spherical l) he
  exact hp ho (K.B.target e) (hK.trivial l) (E.rep l.val) P m _ T (hC.calibrated e)

private theorem tensorOfProducts (ho : HeckeOutsideHaarStatement)
    (hs : HeckeSphericalTensorStatement.{z,c₁}) (hp : HeckePureTensorsStatement.{z,c₁})
    (C : ∀ e, K.CompactCoordinates e) (hC : K.LocalProducts C) (hK : K.SphericalSupport) :
    ∃ R : K.TensorModel, R.C = C := by
  have basis (l : K.active) := basisAt K ho hs hp C hC hK l
    (fun v => (K.P v).coord (K.label l v)) (K.coordinate l)
    (fun v => (K.P v).rep (K.label l v)) (fun v => (K.P v).irreducible (K.label l v))
    (hC.unitary l) (hC.occurs l)
  choose R hR using basis
  refine ⟨⟨C,hK.central,R,hR,?_⟩,rfl⟩
  intro l hl he x hx
  by_contra hn
  exact hl (hK.support l he ⟨x,hn,hx⟩)

end FamilySystem.PositiveExpansion.Localization

open FamilySystem.PositiveExpansion.Localization in
theorem heckeDiscreteTensor : HeckeDiscreteTensorStatement.{u,i,w,d,a₁,b₁,c₁,y,k,z} := by
  intro ho hs hp hd F _ _ W _ _ L a
  constructor
  · intro G _ D A E T C hC hK
    exact tensorOfProducts T ho hs hp C hC hK
  intro K _ _ _ A N Z E B P C' J t c M T hT
  have action (l : J.Index t c) := hd (J.stage l.1).D (B.M l.1.val).T.transfer.val t c
    (hT.cover l.1) l.2 (M l).val (M l).property
  have level (l : J.Index t c) (he : l.1.val ∈ T.U) := (action l).2 (T.B.target ⟨l.1.val,he⟩)
    T.B.infinity (hT.level _ l.1.property) (hT.good ⟨l.1.val,he⟩ l.1.property)
  constructor
  · intro e
    by_cases he : e.val ∈ J.simple
    · exact (ho (T.B.target e) (J.stage ⟨e.val,he⟩).D.central).1
    exact hT.other e he
  · intro l
    exact (J.stage l.val.1).D.central
  · intro l
    exact (action l.val).1
  · intro l
    have hv := (hT.labels l.val (T.unramified l)).mp l.property
    obtain ⟨a,_,ha⟩ := (level l.val (T.unramified l)).2 hv
    exact ⟨_,ha⟩
  · intro l he hf
    exact (hT.labels l he).mpr ((level l he).1.mpr hf)

end Langlands.Stabilization.Global
