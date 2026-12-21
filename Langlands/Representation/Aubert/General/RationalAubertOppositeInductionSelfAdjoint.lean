import Langlands.Representation.Aubert.General.RationalAubertOppositeInduction
import Langlands.Representation.Aubert.General.RationalOppositeInductionDuality
import Langlands.Representation.Aubert.General.RationalFiniteLengthContragredient
import Langlands.Representation.Aubert.General.ContragredientTransport
import Langlands.Representation.Aubert.General.RationalInductionDualityProof
import Langlands.Representation.Aubert.General.RationalStandardParabolicTransport
import Langlands.Representation.Aubert.General.RationalOppositeJacquetFiniteLength
import Langlands.Representation.Aubert.General.DynamicLeviContragredientFiniteLengthProof
import Langlands.Representation.Aubert.General.DynamicLeviFiniteLengthAdmissibleProof
import Langlands.Endoscopy.CoTempered.AubertInductionSelfAdjoint
import Langlands.Representation.Aubert.General.RationalAubertAdjunction

/-!
# Theorem B.2.3(5) from the self-adjunction of the Aubert functor
-/

noncomputable section

universe u v uA uB vA vB uG uM uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.CoTempered

variable {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]

/-- An equivalence `e : A ≌ B` restricts to an equivalence of full subcategories `P` of `A`
and `Q` of `B` when its functor sends `P` into `Q` and its inverse sends `Q` into `P`. -/
@[simps]
def restrictFullSubcategoryEquivalence (e : A ≌ B) (P : ObjectProperty A)
    (Q : ObjectProperty B) (hF : ∀ X, P X → Q (e.functor.obj X))
    (hG : ∀ Y, Q Y → P (e.inverse.obj Y)) : P.FullSubcategory ≌ Q.FullSubcategory where
  functor := Q.lift (P.ι ⋙ e.functor) (fun X => hF _ X.2)
  inverse := P.lift (Q.ι ⋙ e.inverse) (fun Y => hG _ Y.2)
  unitIso := (P.fullyFaithfulι.whiskeringRight _).preimageIso
    (P.ι.isoWhiskerLeft e.unitIso)
  counitIso := (Q.fullyFaithfulι.whiskeringRight _).preimageIso
    (Q.ι.isoWhiskerLeft e.counitIso)
  functor_unitIso_comp X :=
    ObjectProperty.hom_ext _ (e.functor_unit_comp X.obj)

/-- A natural isomorphism `F ≅ G` of functors `Aᵒᵖ ⥤ B` gives `F.rightOp ≅ G.rightOp`. -/
def rightOpIso {F G : Aᵒᵖ ⥤ B} (α : F ≅ G) : F.rightOp ≅ G.rightOp :=
  NatIso.ofComponents (fun X => (α.app (Opposite.op X)).op.symm)
    (fun f => Quiver.Hom.unop_inj (α.inv.naturality f.op).symm)

/-- For an equivalence `e : A ≌ B` preserving full subcategories `P` and `Q` in both
directions and an endofunctor `D` of `A` preserving `P`, the lift of `e ∘ D ∘ e⁻¹` to `Q`
is the conjugate of the lift of `D` to `P` by the restricted equivalence. -/
def liftConjugateIso (e : A ≌ B) (P : ObjectProperty A) (Q : ObjectProperty B)
    (hF : ∀ X, P X → Q (e.functor.obj X)) (hG : ∀ Y, Q Y → P (e.inverse.obj Y))
    (D : A ⥤ A) (hD : ∀ X, P X → P (D.obj X)) :
    Q.lift (Q.ι ⋙ e.inverse ⋙ D ⋙ e.functor) (fun Y => hF _ (hD _ (hG _ Y.2))) ≅
      (restrictFullSubcategoryEquivalence e P Q hF hG).inverse ⋙
        P.lift (P.ι ⋙ D) (fun X => hD _ X.2) ⋙
          (restrictFullSubcategoryEquivalence e P Q hF hG).functor :=
  Iso.refl _

/-- **Transport of a self-adjunction.** Let `E : A ≌ B` be an equivalence, `VA`, `VB`
contravariant functors with `E ∘ VA ≅ VB ∘ E`, and `DB ≅ E ∘ DA ∘ E⁻¹`. If
`(VA ∘ DA)ᵒᵖ ⊣ VA ∘ DA`, then `(VB ∘ DB)ᵒᵖ ⊣ VB ∘ DB`. -/
def selfAdjunctionOfEquivalence (E : A ≌ B) (VA : Aᵒᵖ ⥤ A) (VB : Bᵒᵖ ⥤ B)
    (DA : A ⥤ A) (DB : B ⥤ B) (c : E.functor.op ⋙ VB ≅ VA ⋙ E.functor)
    (d : DB ≅ E.inverse ⋙ DA ⋙ E.functor)
    (sA : (DA.op ⋙ VA).rightOp ⊣ DA.op ⋙ VA) :
    (DB.op ⋙ VB).rightOp ⊣ DB.op ⋙ VB :=
  let φ : DB.op ⋙ VB ≅ E.inverse.op ⋙ (DA.op ⋙ VA) ⋙ E.functor :=
    Functor.isoWhiskerRight (NatIso.op d).symm VB ≪≫
      Functor.isoWhiskerLeft (E.inverse.op ⋙ DA.op) c
  (((E.symm.toAdjunction.comp sA).comp E.op.toAdjunction).ofNatIsoRight φ.symm).ofNatIsoLeft
    (rightOpIso φ).symm

end Langlands.Endoscopy.CoTempered

namespace Langlands.SmoothRep

variable {H : Type uG} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M : Type uM} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]

/-- A family of isomorphisms `(F A)∨ ≅ F (A∨)`, indexed by admissible `A` and natural in
`A`, gives a natural isomorphism of functors on finite-length representations, provided
finite length implies admissibility and `F` and both contragredients preserve finite
length. -/
def finiteLengthDualityNatIso
    (F : SmoothRep.{0, uM, uV} ℂ M ⥤ SmoothRep.{0, uG, uV} ℂ H)
    (hF : PreservesFiniteLength F)
    (hcM : Aubert.General.ContragredientPreservesFiniteLength.{uM, uV} M)
    (hcH : Aubert.General.ContragredientPreservesFiniteLength.{uG, uV} H)
    (ha : ∀ A : SmoothRep.{0, uM, uV} ℂ M, A.HasFiniteLength → A.IsAdmissible)
    (E : ∀ A : SmoothRep.{0, uM, uV} ℂ M, A.IsAdmissible →
      ((F.obj A).contragredient ≅ F.obj A.contragredient))
    (hE : ∀ (A B : SmoothRep.{0, uM, uV} ℂ M) (hA : A.IsAdmissible) (hB : B.IsAdmissible)
      (f : A ⟶ B), contragredientHom (F.map f) ≫ (E A hA).hom =
        (E B hB).hom ≫ F.map (contragredientHom f)) :
    ((finiteLengthProperty.{uG, uV} H).lift ((finiteLengthProperty.{uM, uV} M).ι ⋙ F)
        (fun Y => hF _ Y.2)).op ⋙
        finiteLengthContragredient hcH ⋙ (finiteLengthProperty.{uG, uV} H).ι ≅
      finiteLengthContragredient hcM ⋙ (finiteLengthProperty.{uM, uV} M).ι ⋙ F :=
  NatIso.ofComponents (fun X => E X.unop.obj (ha _ X.unop.property))
    (fun {X Y} f => hE Y.unop.obj X.unop.obj _ _ f.unop.hom)

end Langlands.SmoothRep

namespace Langlands.Aubert.General.RationalPointFamily

set_option backward.isDefEq.respectTransparency.types false

open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The smooth contragredient of a finite-length representation of a standard Levi
subgroup `M_K(k)` has finite length. -/
theorem standardLevi_contragredientPreservesFiniteLength (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : IsTopologicalGroup (RationalPoint k G.X) := rationalPoint_isTopologicalGroup k G
    ∀ K : Finset (SimpleRoot i ν),
      ContragredientPreservesFiniteLength.{u, uV} (levi i ν K) := by
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : IsTopologicalGroup (RationalPoint k G.X) := rationalPoint_isTopologicalGroup k G
  intro K
  obtain ⟨⟨ζ, hζ⟩, hcompare⟩ :=
    standardCocharacter k G hG T i hi ν hν (rootSet i ν K) (rootSet_subset i ν K)
  have hM := (hcompare ζ hζ).2.1
  change ContragredientPreservesFiniteLength.{u, uV}
    ((standardLevi i ν (rootSet i ν K)).carrier (Over.mk (𝟙 _)) :
      Subgroup (RationalPoint k G.X))
  rw [hM]
  exact dynamicLeviContragredientFiniteLength.{u, uV} k G hG (CommGroupScheme.groupHom ζ ≫ i)

/-- Self-adjointness of the connected Aubert functor on finite-length representations:
writing `D` for the Aubert functor on the finite-length subcategory of `G(k)` and `V` for
the smooth contragredient on it, the composite `V ∘ D`, read as a functor to the opposite
category, is left adjoint to itself read back. -/
def RationalAubertSelfAdjunctionStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)
    [LinearOrder (aubertRoots hG i ν)],
    Nonempty (((rationalAubertAction.{u, v} hG i ν hi hν).op ⋙
        rationalFiniteLengthContragredient.{u, max (u + 1) v} hG).rightOp ⊣
      (rationalAubertAction.{u, v} hG i ν hi hν).op ⋙
        rationalFiniteLengthContragredient.{u, max (u + 1) v} hG)

set_option maxHeartbeats 1800000 in
/-- Self-adjointness and Jacquet compatibility of the connected Aubert functors give
Theorem B.2.3(5). -/
theorem rationalAubertOppositeInductionStatement_of_selfAdjunction_of_jacquet
    (hS : RationalAubertSelfAdjunctionStatement.{u, v})
    (hJac : RationalAubertFunctorJacquetStatement.{u, v}) :
    RationalAubertOppositeInductionStatement.{u, v} := by
  intro k _ _ _ _ G hG T i ν hi hν _ K _ ζ hζ
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  have hM := aubertLeviScheme_isConnectedReductive hG i ν hi hν K
  have := hM.isAffineHom
  let : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    pointTopology
  let : IsAffine (Standard.leviScheme i ν (rootSet i ν K)).X.left :=
    isAffine_of_isAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom
  let : Smooth (Standard.leviScheme i ν (rootSet i ν K)).X.hom := hM.smooth
  let : IsTopologicalGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    rationalPoint_isTopologicalGroup k _
  obtain ⟨sG⟩ := hS k G hG T i ν hi hν
  obtain ⟨sL⟩ := hS k _ hM T (leviAubertTorus hG i ν K) ν
    (leviAubertTorus_isMaximalSplitTorus hG i ν hi K)
    (leviAubertTorus_isGenericCocharacter hG i ν hi hν K)
  obtain ⟨J⟩ := hJac k G hG T i ν hi hν K ζ hζ
  let e := leviRationalPointHomeomorph i ν K
  let PC := SmoothRep.finiteLengthProperty.{u, max (u + 1) v} (RationalPoint k G.X)
  let PM := SmoothRep.finiteLengthProperty.{u, max (u + 1) v} (levi i ν K)
  let PL := SmoothRep.finiteLengthProperty.{u, max (u + 1) v}
    (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)
  have hcC := rationalPointsContragredientFiniteLength.{u, max (u + 1) v} k G hG
  have hcM := standardLevi_contragredientPreservesFiniteLength.{u, max (u + 1) v}
    hG i ν hi hν K
  have hcofM := standardLevi_compactOpenCofinal i ν standardCocharacter hG hi hν K
  have haM : ∀ A : SmoothRep.{0, u, max (u + 1) v} ℂ (levi i ν K),
      A.HasFiniteLength → A.IsAdmissible := fun A hA =>
    standardLevi_isAdmissible_of_hasFiniteLength i ν standardCocharacter hG hi hν
      dynamicLeviFiniteLengthAdmissible.{u, max (u + 1) v} K A hA
  let VC := rationalFiniteLengthContragredient.{u, max (u + 1) v} hG
  let VL := rationalFiniteLengthContragredient.{u, max (u + 1) v} hM
  let VM := SmoothRep.finiteLengthContragredient hcM
  have ηC : 𝟭 _ ≅ VC.rightOp ⋙ VC :=
    (rationalFiniteLengthContragredientEquivalence.{u, max (u + 1) v} hG).unitIso
  have ηM : 𝟭 _ ≅ VM.rightOp ⋙ VM := SmoothRep.finiteLengthBidualIso hcM hcofM haM
  let DG := rationalAubertFunctor.{u, v} hG i ν hi hν
  let DM := rationalLeviAubertFunctor.{u, v} hG i ν hi hν K
  have hDG : ∀ X, PC X → PC (DG.obj X) := fun X hX =>
    rationalAubertFunctor_preservesFiniteLength.{u, v} hG i ν hi hν X hX
  have hDM : ∀ Y, PM Y → PM (DM.obj Y) := fun Y hY =>
    rationalLeviAubertFunctor_preservesFiniteLength.{u, v} hG i ν hi hν K Y hY
  -- The self-adjunction on `M_K(k)`, transported from the Levi scheme.
  let EL := Langlands.Endoscopy.CoTempered.restrictFullSubcategoryEquivalence
    (SmoothRep.pullbackEquivalence.{u, u, max (u + 1) v} e).symm PL PM
    (fun X hX => SmoothRep.pullbackFunctor_preservesFiniteLength e.symm X hX)
    (fun Y hY => SmoothRep.pullbackFunctor_preservesFiniteLength e Y hY)
  have c : EL.functor.op ⋙ VM ≅ VL ⋙ EL.functor :=
    NatIso.ofComponents
      (fun X => PM.fullyFaithfulι.preimageIso
        (contragredientPullbackIso e.symm X.unop.obj))
      (fun f => ObjectProperty.hom_ext _
        (contragredientPullbackIso_natural e.symm f.unop.hom))
  let DLl := rationalAubertAction.{u, v} hM (leviAubertTorus hG i ν K) ν
    (leviAubertTorus_isMaximalSplitTorus hG i ν hi K)
    (leviAubertTorus_isGenericCocharacter hG i ν hi hν K)
  have d := Langlands.Endoscopy.CoTempered.liftConjugateIso
    (SmoothRep.pullbackEquivalence.{u, u, max (u + 1) v} e).symm PL PM
    (fun X hX => SmoothRep.pullbackFunctor_preservesFiniteLength e.symm X hX)
    (fun Y hY => SmoothRep.pullbackFunctor_preservesFiniteLength e Y hY)
    (rationalAubertFunctor.{u, v} hM (leviAubertTorus hG i ν K) ν
      (leviAubertTorus_isMaximalSplitTorus hG i ν hi K)
      (leviAubertTorus_isGenericCocharacter hG i ν hi hν K))
    (fun X hX => rationalAubertFunctor_preservesFiniteLength.{u, v} hM
      (leviAubertTorus hG i ν K) ν (leviAubertTorus_isMaximalSplitTorus hG i ν hi K)
      (leviAubertTorus_isGenericCocharacter hG i ν hi hν K) X hX)
  have sM := Langlands.Endoscopy.CoTempered.selfAdjunctionOfEquivalence EL VL VM DLl _ c d sL
  -- Frobenius reciprocity for both parabolics.
  let dP := isSemidirectDecomposition_of_standardCocharacterStatement
    i ν standardCocharacter hG hi hν K
  let hUP := canonicalStandardUnipotent_isClosed hG i ν hi hν K
  let dO := opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ
  let hUO := isClosed_oppositeUnipotent_localField i ζ
  have hδP := standardUnipotent_isUnimodular_of_standardCocharacterStatement
    i ν standardCocharacter hG hi hν K hUP
  have hδO : IsUnimodularModulus (oppositeUnipotent i ζ) hUO :=
    DynamicNormalization.dynamicUnipotent_isUnimodular k G hG _ hUO
  have hI : ∀ Y, PM Y → PC ((canonicalStandardInductionFunctor.{u, max (u + 1) v}
      hG i ν hi hν K).obj Y) := fun Y hY =>
    canonicalStandardInduction_preservesFiniteLength.{u, max (u + 1) v} hG i ν hi hν K Y hY
  have hI' : ∀ Y, PM Y → PC ((canonicalOppositeInductionFunctor.{u, max (u + 1) v}
      hG i ν hi hν K ζ hζ).obj Y) := fun Y hY =>
    canonicalOppositeInduction_preservesFiniteLength.{u, max (u + 1) v}
      hG i ν hi hν K ζ hζ Y hY
  -- Duality of standard and opposite induction.
  obtain ⟨EI, hEI⟩ := rationalNaturalInductionDuality.{u, v} k G hG T i hi ν hν
    standardCocharacter K hUP (isClosed_standard_parabolic i ν standardCocharacter hG hi hν K)
    (continuous_standard_projection i ν standardCocharacter hG hi hν K)
  obtain ⟨EO, hEO⟩ := canonicalOppositeInductionDuality.{u, max (u + 1) v}
    hG i ν hi hν K ζ hζ
  have dI := SmoothRep.finiteLengthDualityNatIso
    (canonicalStandardInductionFunctor.{u, max (u + 1) v} hG i ν hi hν K) hI hcM hcC haM EI hEI
  have dI' := SmoothRep.finiteLengthDualityNatIso
    (canonicalOppositeInductionFunctor.{u, max (u + 1) v} hG i ν hi hν K ζ hζ) hI' hcM hcC
    haM EO hEO
  exact ⟨Langlands.Endoscopy.CoTempered.inductionIsoOfSelfAdjointOn PC PM DG DM
    (FrobeniusAdjunction.normalizedFrobeniusAdjunction.{u, max (u + 1) v} dP hUP hδP)
    (FrobeniusAdjunction.normalizedFrobeniusAdjunction.{u, max (u + 1) v} dO hUO hδO)
    (fun X hX => canonicalStandardJacquet_preservesFiniteLength.{u, max (u + 1) v}
      hG i ν hi hν K X hX)
    (fun X hX => canonicalOppositeJacquet_preservesFiniteLength.{u, max (u + 1) v}
      hG i ν hi hν K ζ hζ X hX)
    hI hI' hDG hDM VC VM ηC ηM sG sM J dI dI'⟩

/-- `RationalAubertSelfAdjunctionStatement` holds: it is `rationalAubertAdjunction`. -/
theorem rationalAubertSelfAdjunctionStatement_holds :
    RationalAubertSelfAdjunctionStatement.{u, v} := by
  intro k _ _ _ _ G hG T i ν hi hν _
  exact rationalAubertAdjunction.{u, v} hG i ν hi hν

/-- Jacquet compatibility of the connected Aubert functors gives Theorem B.2.3(5). -/
theorem rationalAubertOppositeInductionStatement_of_jacquet
    (hJac : RationalAubertFunctorJacquetStatement.{u, v}) :
    RationalAubertOppositeInductionStatement.{u, v} :=
  rationalAubertOppositeInductionStatement_of_selfAdjunction_of_jacquet
    rationalAubertSelfAdjunctionStatement_holds hJac

end Langlands.Aubert.General.RationalPointFamily
