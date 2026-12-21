import Langlands.Representation.Aubert.General.RationalAubertFunctor
import Langlands.Representation.Aubert.General.RationalOppositeInduction
import Langlands.Representation.Aubert.General.NormalizedFrobeniusAdjunction
import Langlands.Representation.Aubert.General.RationalLeviNormTopology
import Langlands.Representation.Aubert.General.FiniteLengthAction
import Langlands.Representation.Aubert.General.CuspidalRemainderTransport
import Langlands.Representation.Aubert.General.DynamicInductionNormalization
import Langlands.Representation.Aubert.General.RationalUnipotentRegularity
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTransport
import Langlands.BruhatTits.SpecialCompact.LeviApartmentComparison
import Langlands.BruhatTits.SpecialCompact.JointBasisReductionProof
import Langlands.Geometry.Building.SpecialCompactLevi
import Langlands.Endoscopy.CoTempered.AubertInductionAdjoint

/-! # The connected Aubert functor and opposite parabolic induction -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

section Transport

universe uA uB vA vB

variable {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]

/-- An involution on a full subcategory `PB` of `B`, transported along an
equivalence `E : A ≌ B` whose functor sends `PA` into `PB`. -/
def transportedInvolutionIso (E : A ≌ B) (PA : ObjectProperty A) (PB : ObjectProperty B)
    (hE : ∀ X, PA X → PB (E.functor.obj X)) (D : B ⥤ B) (e : PB.ι ⋙ D ⋙ D ≅ PB.ι) :
    PA.ι ⋙ (E.functor ⋙ D ⋙ E.inverse) ⋙ (E.functor ⋙ D ⋙ E.inverse) ≅ PA.ι :=
  let L := PB.lift (PA.ι ⋙ E.functor) (fun X => hE _ X.2)
  let s₁ : PA.ι ⋙ (E.functor ⋙ D ⋙ E.inverse) ⋙ (E.functor ⋙ D ⋙ E.inverse) ≅
      (PA.ι ⋙ E.functor ⋙ D) ⋙ (𝟭 B ⋙ D ⋙ E.inverse) :=
    Functor.isoWhiskerLeft (PA.ι ⋙ E.functor ⋙ D)
      (Functor.isoWhiskerRight E.counitIso (D ⋙ E.inverse))
  let s₂ : (L ⋙ PB.ι ⋙ D ⋙ D) ⋙ E.inverse ≅ (L ⋙ PB.ι) ⋙ E.inverse :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft L e) E.inverse
  let s₃ : PA.ι ⋙ E.functor ⋙ E.inverse ≅ PA.ι ⋙ 𝟭 A :=
    Functor.isoWhiskerLeft PA.ι E.unitIso.symm
  s₁ ≪≫ s₂ ≪≫ s₃

end Transport

section LeviScheme

variable {k : Type u} [Field k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The standard Levi scheme `M_K` of a set `K` of simple relative roots is
connected reductive. -/
theorem aubertLeviScheme_isConnectedReductive (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)
    (K : Finset (aubertRoots hG i ν)) :
    haveI := hG.isAffineHom
    IsConnectedReductive (Standard.leviScheme i ν (rootSet i ν K)) := by
  have := hG.isAffineHom
  exact BruhatTits.SpecialCompact.standardLevi_isConnectedReductive hG i hi ν hν _
    (rootSet_subset i ν K)

/-- The ambient maximal split torus, factored through the standard Levi scheme `M_K`. -/
abbrev leviAubertTorus (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (K : Finset (aubertRoots hG i ν)) :
    T.toGrp ⟶ (haveI := hG.isAffineHom; Standard.leviScheme i ν (rootSet i ν K)) :=
  haveI := hG.isAffineHom
  Standard.leviTorusHom i ν (rootSet i ν K)

theorem leviAubertTorus_isMaximalSplitTorus (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (K : Finset (aubertRoots hG i ν)) :
    IsMaximalSplitTorus (leviAubertTorus hG i ν K) := by
  have := hG.isAffineHom
  exact Standard.isMaximalSplitTorus_leviTorusHom i ν (rootSet i ν K) hi

theorem leviAubertTorus_isGenericCocharacter (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)
    (K : Finset (aubertRoots hG i ν)) :
    haveI := (aubertLeviScheme_isConnectedReductive hG i ν hi hν K).isAffineHom
    IsGenericCocharacter (leviAubertTorus hG i ν K) ν := by
  have := hG.isAffineHom
  have := (aubertLeviScheme_isConnectedReductive hG i ν hi hν K).isAffineHom
  exact BruhatTits.SpecialCompact.isGenericCocharacter_leviTorusHom hν (rootSet i ν K)

end LeviScheme

section Levi

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}

/-- The connected Aubert functor of the standard Levi subgroup `M_K(k) = levi i ν K`
of `G(k)`: the functor `rationalAubertFunctor` of the standard Levi scheme `M_K`, with
the same torus and cocharacter, transported along the canonical topological group
isomorphism `leviRationalPointHomeomorph : M_K(k) ≃ₜ* levi i ν K`. -/
def rationalLeviAubertFunctor (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)
    (K : Finset (aubertRoots hG i ν))
    [LinearOrder (aubertRoots (aubertLeviScheme_isConnectedReductive hG i ν hi hν K)
      (leviAubertTorus hG i ν K) ν)] :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    SmoothRep.{0, u, max (u + 1) v} ℂ (levi i ν K) ⥤
      SmoothRep.{0, u, max (u + 1) v} ℂ (levi i ν K) := by
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  have := (aubertLeviScheme_isConnectedReductive hG i ν hi hν K).isAffineHom
  let : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    pointTopology
  exact SmoothRep.pullbackFunctor (leviRationalPointHomeomorph i ν K) ⋙
    rationalAubertFunctor.{u, v} (aubertLeviScheme_isConnectedReductive hG i ν hi hν K)
      (leviAubertTorus hG i ν K) ν (leviAubertTorus_isMaximalSplitTorus hG i ν hi K)
      (leviAubertTorus_isGenericCocharacter hG i ν hi hν K) ⋙
    SmoothRep.pullbackFunctor (leviRationalPointHomeomorph i ν K).symm

/-- The connected Aubert functor of `M_K(k)` preserves finite length. -/
theorem rationalLeviAubertFunctor_preservesFiniteLength (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)
    (K : Finset (aubertRoots hG i ν))
    [LinearOrder (aubertRoots (aubertLeviScheme_isConnectedReductive hG i ν hi hν K)
      (leviAubertTorus hG i ν K) ν)] :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    SmoothRep.PreservesFiniteLength (rationalLeviAubertFunctor.{u, v} hG i ν hi hν K) := by
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  have := (aubertLeviScheme_isConnectedReductive hG i ν hi hν K).isAffineHom
  let : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    pointTopology
  exact ((SmoothRep.pullbackFunctor_preservesFiniteLength _).comp
    (rationalAubertFunctor_preservesFiniteLength.{u, v} _ _ _ _ _)).comp
    (SmoothRep.pullbackFunctor_preservesFiniteLength _)

/-- The normalized Jacquet functor of the standard parabolic `P_K` preserves
finite length. -/
theorem canonicalStandardJacquet_preservesFiniteLength (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    ∀ K : Finset (SimpleRoot i ν),
      SmoothRep.PreservesFiniteLength (jacquetFunctor.{u, w}
        (isSemidirectDecomposition_of_standardCocharacterStatement
          i ν standardCocharacter hG hi hν K)
        (canonicalStandardUnipotent_isClosed hG i ν hi hν K)) := by
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  exact standardJacquet_preservesFiniteLength_of_dynamic i ν standardCocharacter hG hi hν
    (canonicalStandardUnipotent_isClosed hG i ν hi hν) dynamicJacquetFiniteLength

/-- The normalized Jacquet functor of the opposite parabolic `P̄ = M_K ⋉ Ū`
preserves finite length: `P̄` is the dynamic parabolic of the inverse of a
standard cocharacter `ζ` of `K`, whose centralizer is `M_K`. -/
theorem canonicalOppositeJacquet_preservesFiniteLength (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    ∀ (K : Finset (SimpleRoot i ν)) (ζ : cocharacterLattice T)
      (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ),
      SmoothRep.PreservesFiniteLength (jacquetFunctor.{u, w}
        (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
        (isClosed_oppositeUnipotent_localField i ζ)) := by
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  intro K ζ hζ
  have hM := ((standardCocharacter k G hG T i hi ν hν (rootSet i ν K)
    (rootSet_subset i ν K)).2 ζ hζ).2.1
  have eM : levi i ν K = (Dynamic.centralizer (Dynamic.inverseCocharacter
      (CommGroupScheme.groupHom ζ ≫ i))).carrier (Over.mk (𝟙 _)) := by
    change (standardLevi i ν (rootSet i ν K)).carrier _ = _
    rw [hM, Dynamic.centralizer_inverseCocharacter]
  have hU : IsClosed ((Dynamic.unipotent (Dynamic.inverseCocharacter
      (CommGroupScheme.groupHom ζ ≫ i))).carrier (Over.mk (𝟙 _)) :
        Set (RationalPoint k G.X)) :=
    isClosed_oppositeUnipotent_localField i ζ
  exact jacquetFunctor_preservesFiniteLength_of_eq _ _
    (dynamic_isSemidirectDecomposition _ _) hU rfl eM rfl
    (dynamicJacquetFiniteLength k G hG _ hU)

end Levi

/-- Natural involutivity of the connected Aubert functor on finite-length
representations: `D_G ∘ D_G ≅ id` naturally on the full subcategory of
finite-length complex smooth representations of `G(k)`. -/
def RationalAubertFunctorInvolutivityStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)
    [LinearOrder (aubertRoots hG i ν)],
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    Nonempty
      ((SmoothRep.finiteLengthProperty.{u, max (u + 1) v} (RationalPoint k G.X)).ι ⋙
          rationalAubertFunctor.{u, v} hG i ν hi hν ⋙ rationalAubertFunctor.{u, v} hG i ν hi hν ≅
        (SmoothRep.finiteLengthProperty.{u, max (u + 1) v} (RationalPoint k G.X)).ι)

/-- Compatibility of the connected Aubert functors with normalized Jacquet
functors: `r_{P_K} ∘ D_G ≅ D_{M_K} ∘ r_{P̄}` naturally on finite-length
representations of `G(k)`, where `P̄ = M_K ⋉ Ū` is the opposite parabolic given by
a standard cocharacter `ζ` of `K`. -/
def RationalAubertFunctorJacquetStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)
    [LinearOrder (aubertRoots hG i ν)] (K : Finset (aubertRoots hG i ν))
    [LinearOrder (aubertRoots (aubertLeviScheme_isConnectedReductive hG i ν hi hν K)
      (leviAubertTorus hG i ν K) ν)]
    (ζ : cocharacterLattice T)
    (hζ : haveI := hG.isAffineHom; IsStandardCocharacter i ν (rootSet i ν K) ζ),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    Nonempty
      ((SmoothRep.finiteLengthProperty.{u, max (u + 1) v} (RationalPoint k G.X)).ι ⋙
          rationalAubertFunctor.{u, v} hG i ν hi hν ⋙
          jacquetFunctor.{u, max (u + 1) v}
            (isSemidirectDecomposition_of_standardCocharacterStatement
              i ν standardCocharacter hG hi hν K)
            (canonicalStandardUnipotent_isClosed hG i ν hi hν K) ≅
        (SmoothRep.finiteLengthProperty.{u, max (u + 1) v} (RationalPoint k G.X)).ι ⋙
          jacquetFunctor.{u, max (u + 1) v}
            (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
            (isClosed_oppositeUnipotent_localField i ζ) ⋙
          rationalLeviAubertFunctor.{u, v} hG i ν hi hν K)

/-- AGIKMS Theorem B.2.3(5) for the connected Aubert functor: for the standard
parabolic `P_K = M_K ⋉ U_K` and the opposite parabolic `P̄ = M_K ⋉ Ū` given by a
standard cocharacter `ζ` of `K`, the Aubert dual of `i_{P_K} σ` is isomorphic to
`i_{P̄}` of the Aubert dual of `σ`, naturally in finite-length `σ`. -/
def RationalAubertOppositeInductionStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i)
    (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)
    [LinearOrder (aubertRoots hG i ν)] (K : Finset (aubertRoots hG i ν))
    [LinearOrder (aubertRoots (aubertLeviScheme_isConnectedReductive hG i ν hi hν K)
      (leviAubertTorus hG i ν K) ν)]
    (ζ : cocharacterLattice T)
    (hζ : haveI := hG.isAffineHom; IsStandardCocharacter i ν (rootSet i ν K) ζ),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    Nonempty
      ((SmoothRep.finiteLengthProperty.{u, max (u + 1) v} (levi i ν K)).ι ⋙
          canonicalStandardInductionFunctor.{u, max (u + 1) v} hG i ν hi hν K ⋙
          rationalAubertFunctor.{u, v} hG i ν hi hν ≅
        (SmoothRep.finiteLengthProperty.{u, max (u + 1) v} (levi i ν K)).ι ⋙
          rationalLeviAubertFunctor.{u, v} hG i ν hi hν K ⋙
          canonicalOppositeInductionFunctor.{u, max (u + 1) v} hG i ν hi hν K ζ hζ)

/-- Natural involutivity and Jacquet compatibility of the connected Aubert
functors give Theorem B.2.3(5): both sides are right adjoints of isomorphic
functors on finite-length representations. -/
theorem rationalAubertOppositeInductionStatement_of_involutivity_of_jacquet
    (hInv : RationalAubertFunctorInvolutivityStatement.{u, v})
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
  have hM := aubertLeviScheme_isConnectedReductive hG i ν hi hν K
  have := hM.isAffineHom
  let : TopologicalSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X) :=
    pointTopology
  obtain ⟨eG⟩ := hInv k G hG T i ν hi hν
  obtain ⟨eL⟩ := hInv k _ hM T (leviAubertTorus hG i ν K) ν
    (leviAubertTorus_isMaximalSplitTorus hG i ν hi K)
    (leviAubertTorus_isGenericCocharacter hG i ν hi hν K)
  obtain ⟨J⟩ := hJac k G hG T i ν hi hν K ζ hζ
  let e := leviRationalPointHomeomorph i ν K
  let eM := transportedInvolutionIso (SmoothRep.pullbackEquivalence e)
    (SmoothRep.finiteLengthProperty.{u, max (u + 1) v} (levi i ν K))
    (SmoothRep.finiteLengthProperty.{u, max (u + 1) v}
      (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X))
    (fun X hX => SmoothRep.pullbackFunctor_preservesFiniteLength e X hX) _ eL
  let dP := isSemidirectDecomposition_of_standardCocharacterStatement
    i ν standardCocharacter hG hi hν K
  let hUP := canonicalStandardUnipotent_isClosed hG i ν hi hν K
  let dO := opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ
  let hUO := isClosed_oppositeUnipotent_localField i ζ
  have hδP := standardUnipotent_isUnimodular_of_standardCocharacterStatement
    i ν standardCocharacter hG hi hν K hUP
  have hδO : IsUnimodularModulus (oppositeUnipotent i ζ) hUO :=
    DynamicNormalization.dynamicUnipotent_isUnimodular k G hG _ hUO
  exact ⟨Langlands.Endoscopy.CoTempered.inductionIsoOfInvolutionOn
    (SmoothRep.finiteLengthProperty.{u, max (u + 1) v} (RationalPoint k G.X))
    (SmoothRep.finiteLengthProperty.{u, max (u + 1) v} (levi i ν K))
    (rationalAubertFunctor.{u, v} hG i ν hi hν) (rationalLeviAubertFunctor.{u, v} hG i ν hi hν K)
    (FrobeniusAdjunction.normalizedFrobeniusAdjunction.{u, max (u + 1) v} dP hUP hδP)
    (FrobeniusAdjunction.normalizedFrobeniusAdjunction.{u, max (u + 1) v} dO hUO hδO)
    (fun X hX => canonicalStandardJacquet_preservesFiniteLength.{u, max (u + 1) v}
      hG i ν hi hν K X hX)
    (fun X hX => canonicalOppositeJacquet_preservesFiniteLength.{u, max (u + 1) v}
      hG i ν hi hν K ζ hζ X hX)
    (fun Y hY => canonicalStandardInduction_preservesFiniteLength.{u, max (u + 1) v}
      hG i ν hi hν K Y hY)
    (fun Y hY => canonicalOppositeInduction_preservesFiniteLength.{u, max (u + 1) v}
      hG i ν hi hν K ζ hζ Y hY)
    (fun X hX => rationalAubertFunctor_preservesFiniteLength.{u, v} hG i ν hi hν X hX)
    (fun Y hY => rationalLeviAubertFunctor_preservesFiniteLength.{u, v} hG i ν hi hν K Y hY)
    eG eM J⟩

end Langlands.Aubert.General.RationalPointFamily
