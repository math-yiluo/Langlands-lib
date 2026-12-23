import Langlands.Representation.Aubert.General.RationalAubertFaceIso

/-! # Lengths of the two Jacquet restrictions of the Aubert dual -/

noncomputable section
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open scoped Classical

universe u v

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.SmoothRep

universe uG uH uV

variable {G : Type uG} {H : Type uH} [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H]

/-- Pullback along a continuous group equivalence preserves composition length. -/
theorem repLength_pullback (e : H ≃ₜ* G) (A : SmoothRep.{0, uG, uV} ℂ G) :
    repLength (pullback e A).representation = repLength A.representation := by
  let ρ := A.representation
  let f : H →* G := e.toMonoidHom
  have hf : Function.Surjective f := e.surjective
  let o : Subrepresentation ρ ≃o Subrepresentation (ρ.comp f) :=
    { toFun := fun S => ⟨S.toSubmodule, fun h _ hv => S.apply_mem_toSubmodule (f h) hv⟩
      invFun := fun S => ⟨S.toSubmodule, fun g _ hv => by
        obtain ⟨h, rfl⟩ := hf g
        exact S.apply_mem_toSubmodule h hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hl : Module.length (MonoidAlgebra ℂ G) ρ.asModule =
      Module.length (MonoidAlgebra ℂ H) (Representation.asModule (ρ.comp f)) := by
    apply WithBot.coe_injective
    rw [Module.coe_length, Module.coe_length]
    exact Order.krullDim_eq_of_orderIso
      (Subrepresentation.subrepresentationSubmoduleOrderIso.symm.trans
        (o.trans Subrepresentation.subrepresentationSubmoduleOrderIso))
  exact hl.symm

/-- The pullback functor along a continuous group equivalence preserves
composition length. -/
theorem repLength_pullbackFunctor_obj (e : H ≃ₜ* G) (A : SmoothRep.{0, uG, uV} ℂ G) :
    repLength ((pullbackFunctor e).obj A).representation = repLength A.representation :=
  repLength_pullback e A

/-- Isomorphic smooth representations have the same composition length. -/
theorem repLength_eq_of_iso {A B : SmoothRep.{0, uG, uV} ℂ G} (e : A ≅ B) :
    repLength A.representation = repLength B.representation :=
  repLength_congr (equivOfIso e)

/-- The target of a surjective intertwiner has at most the length of its source. -/
theorem repLength_le_of_surjective {A B : SmoothRep.{0, uG, uV} ℂ G} (f : A ⟶ B)
    (hf : Function.Surjective (hom f)) :
    repLength B.representation ≤ repLength A.representation :=
  Module.length_le_of_surjective
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom f)) hf

end Langlands.SmoothRep

namespace Langlands.Aubert.General

universe uG uV

/-- Conjugation transport preserves composition length. -/
theorem repLength_conjugationFunctor_obj {G : Type uG} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (g : G) {M N : Subgroup G}
    (hMN : ∀ x : G, x ∈ N ↔ g⁻¹ * x * g ∈ M) (A : SmoothRep.{0, uG, uV} ℂ M) :
    repLength ((conjugationFunctor g hMN).obj A).representation = repLength A.representation :=
  SmoothRep.repLength_pullback (conjugationEquiv g hMN) A

end Langlands.Aubert.General

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme Group.RelativeWeylIndexing SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

section Conjugation

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)

local notation "roots" => relativeRootSystem k G hG T i hi
local notation "normCmp" => canonicalPointNormalizerComparison hG i hi
local notation "centCmp" => canonicalPointCentralizerComparison hG i hi
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "decP" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν

/-- Conjugation by lifts of longest representatives matches the opposite
parabolic `M_K ⋉ Ū` of a standard cocharacter `ζ` of `K` with the standard
parabolic of a subset `K*`, and an opposite parabolic of `K*` with the standard
parabolic of `K`; the corresponding normalized Jacquet modules have equal
lengths. -/
theorem exists_oppositeJacquet_repLength (K : Finset (aubertRoots hG i ν))
    (ζ : cocharacterLattice T)
    (hζ : haveI := hG.isAffineHom; IsStandardCocharacter i ν (rootSet i ν K) ζ) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : Smooth G.X.hom := hG.smooth
    letI : T2Space k := BruhatTits.localField_t2Space k
    letI : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
    letI : NonarchimedeanGroup (RationalPoint k G.X) :=
      Plancherel.rationalPoints_nonarchimedeanGroup G
    ∃ Ks : Finset (aubertRoots hG i ν),
      (∀ X : aubertReps.{u,v} hG,
        repLength ((jacquetFunctor.{u, max (u + 1) v}
          (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
          (isClosed_oppositeUnipotent_localField i ζ)).obj X).representation =
        repLength ((jacquetFunctor.{u, max (u + 1) v} (decP Ks) (closedU Ks)).obj
          X).representation) ∧
      ∃ (ζs : cocharacterLattice T) (hζs : IsStandardCocharacter i ν (rootSet i ν Ks) ζs),
        ∀ X : aubertReps.{u,v} hG,
          repLength ((jacquetFunctor.{u, max (u + 1) v}
            (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν Ks ζs hζs)
            (isClosed_oppositeUnipotent_localField i ζs)).obj X).representation =
          repLength ((jacquetFunctor.{u, max (u + 1) v} (decP K) (closedU K)).obj
            X).representation := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let := canonicalWeylFintype hG i hi ν hν
  let cs := canonicalCoxeterSystem hG i hi ν hν
  have hLength := canonicalRootLengthComparison hG i hi ν hν
  have hSimple := canonicalPositiveSimpleReflectionComparison hG i hi ν hν
  have hMin := canonicalMinimalityLengthCriterion hG i hi ν hν
  have hAssoc := canonicalAssociatedSubsetLaws hG i hi ν hν
  have key : ∀ (K : Finset (SimpleRoot i ν)) (ζ : cocharacterLattice T)
      (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ) (X : aubertReps.{u,v} hG),
      repLength ((jacquetFunctor.{u, max (u + 1) v}
          (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
          (isClosed_oppositeUnipotent_localField i ζ)).obj X).representation =
        repLength ((jacquetFunctor.{u, max (u + 1) v} (decP (associatedSubset cs K))
          (closedU (associatedSubset cs K))).obj X).representation := by
    intro K ζ hζ X
    obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (longestRep cs K)
    have hOpp := associatedOpposite_mem_of_pointRootSigns i ν normCmp centCmp cs hLength
      hSimple hMin hAssoc hG hi hν roots standardCocharacter K n hn ζ hζ
    let m : RationalPoint k G.X := (n : RationalPoint k G.X)⁻¹
    have hMg (x : RationalPoint k G.X) :
        x ∈ levi i ν (associatedSubset cs K) ↔ m⁻¹ * x * m ∈ levi i ν K := by
      simp only [m, inv_inv]
      exact (hOpp x).2.1
    have hUg (x : RationalPoint k G.X) :
        x ∈ unipotent i ν (associatedSubset cs K) ↔ m⁻¹ * x * m ∈ oppositeUnipotent i ζ := by
      simp only [m, inv_inv]
      exact (hOpp x).2.2
    exact (repLength_conjugationFunctor_obj m hMg _).symm.trans
      (repLength_eq_of_iso (jacquetConjugationIsoApp
        (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
        (decP (associatedSubset cs K)) m hMg hUg (isClosed_oppositeUnipotent_localField i ζ)
        (closedU (associatedSubset cs K)) X))
  obtain ⟨ζs, hζs⟩ := (standardCocharacter k G hG T i hi ν hν
    (rootSet i ν (associatedSubset cs K)) (rootSet_subset i ν _)).1
  refine ⟨associatedSubset cs K, key K ζ hζ, ζs, hζs, fun X => ?_⟩
  have h2 := key (associatedSubset cs K) ζs hζs X
  rwa [associatedSubset_involutive cs K] at h2

end Conjugation

section Face

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  [LinearOrder (SimpleRoot i ν)]

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

variable (K : Finset (SimpleRoot i ν))
  [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]
  [LinearOrder (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)]
  (ζ : cocharacterLattice T) (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)

variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]

variable [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
  [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]

local notation "std" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "DG" => rationalAubertFunctor hG i ν hi hν

omit [LinearOrder (SimpleRoot i ν)]
    [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
    [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)] in
/-- On a finite-length representation, the Aubert dual on the Levi scheme of the
opposite Jacquet module has the length of the opposite Jacquet module itself. -/
theorem aubertFaceSource_repLength (hex : RationalAubertExactStatement.{u,v})
    (Y : aubertReps.{u,v} hG) (hY : Y.HasFiniteLength) :
    repLength ((FaceStage.coarseJacquet
        (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
        (isClosed_oppositeUnipotent_localField i ζ) (leviRationalPointHomeomorph i ν K) ⋙
      rationalAubertFunctor.{u,v} (aubertLeviScheme_isConnectedReductive hG i ν hi hν K)
        (Standard.leviTorusHom i ν (rootSet i ν K)) ν
        (leviAubertTorus_isMaximalSplitTorus hG i ν hi K)
        (leviAubertTorus_isGenericCocharacter hG i ν hi hν K)).obj Y).representation =
    repLength ((jacquetFunctor.{u, max (u + 1) v}
      (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
      (isClosed_oppositeUnipotent_localField i ζ)).obj Y).representation := by
  have hJ := canonicalOppositeJacquet_preservesFiniteLength.{u,max (u+1) v} hG i ν hi hν K ζ
    hζ Y hY
  have hQ := pullbackFunctor_preservesFiniteLength.{u,u,max (u+1) v}
    (leviRationalPointHomeomorph i ν K) _ hJ
  exact (rationalAubertFunctor_length (aubertLeviScheme_isConnectedReductive hG i ν hi hν K)
    (Standard.leviTorusHom i ν (rootSet i ν K)) ν
    (leviAubertTorus_isMaximalSplitTorus hG i ν hi K)
    (leviAubertTorus_isGenericCocharacter hG i ν hi hν K) hex _ hQ).trans
    (repLength_pullbackFunctor_obj (leviRationalPointHomeomorph i ν K) _)

omit [LinearOrder (SimpleRoot i ν)]
    [LinearOrder (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)]
    [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
    [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)] in
/-- Transport to the Levi scheme does not change the length of the standard
Jacquet module. -/
theorem aubertFaceTarget_repLength (Y : aubertReps.{u,v} hG) :
    repLength ((FaceStage.coarseJacquet (std K) (closedU K)
      (leviRationalPointHomeomorph i ν K)).obj Y).representation =
    repLength ((jacquetFunctor.{u, max (u + 1) v} (std K) (closedU K)).obj Y).representation :=
  repLength_pullbackFunctor_obj (leviRationalPointHomeomorph i ν K) _

/-- For an irreducible `X`, the Aubert dual on the Levi scheme of the opposite
Jacquet module `r_{P̄}(X)` and the standard Jacquet module `r_{P_K}(D_G X)` have
the same length, provided the comparison maps between them are surjective for
every subset of simple roots and every irreducible representation. -/
theorem rationalAubertFace_length (hex : RationalAubertExactStatement.{u,v})
    (hsurj : ∀ (K' : Finset (SimpleRoot i ν))
      [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K')).X.hom]
      [LinearOrder (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K')) ν)]
      [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K')).X)]
      [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K')).X)]
      (ζ' : cocharacterLattice T) (hζ' : IsStandardCocharacter i ν (rootSet i ν K') ζ')
      (X : aubertReps.{u,v} hG), X.IsIrreducible →
      ∃ f : (FaceStage.coarseJacquet
              (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K' ζ' hζ')
              (isClosed_oppositeUnipotent_localField i ζ')
              (leviRationalPointHomeomorph i ν K') ⋙
            rationalAubertFunctor.{u,v} (aubertLeviScheme_isConnectedReductive hG i ν hi hν K')
              (Standard.leviTorusHom i ν (rootSet i ν K')) ν
              (leviAubertTorus_isMaximalSplitTorus hG i ν hi K')
              (leviAubertTorus_isGenericCocharacter hG i ν hi hν K')).obj X ⟶
          (DG ⋙ FaceStage.coarseJacquet (std K') (closedU K')
            (leviRationalPointHomeomorph i ν K')).obj X,
        Function.Surjective (SmoothRep.hom f))
    (X : aubertReps.{u,v} hG) (hX : X.IsIrreducible) :
    repLength ((FaceStage.coarseJacquet
        (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
        (isClosed_oppositeUnipotent_localField i ζ) (leviRationalPointHomeomorph i ν K) ⋙
      rationalAubertFunctor.{u,v} (aubertLeviScheme_isConnectedReductive hG i ν hi hν K)
        (Standard.leviTorusHom i ν (rootSet i ν K)) ν
        (leviAubertTorus_isMaximalSplitTorus hG i ν hi K)
        (leviAubertTorus_isGenericCocharacter hG i ν hi hν K)).obj X).representation =
    repLength ((DG ⋙ FaceStage.coarseJacquet (std K) (closedU K)
      (leviRationalPointHomeomorph i ν K)).obj X).representation := by
  have hexG := hex k G hG T i ν hi hν
  have hDX := hexG.2.2.2.2.2.1 X hX
  obtain ⟨Ks, hQ, ζs, hζs, hQs⟩ := exists_oppositeJacquet_repLength.{u,v} hG i ν hi hν K ζ hζ
  -- Instances on the Levi scheme of `Ks`.
  have hLs := aubertLeviScheme_isConnectedReductive hG i ν hi hν Ks
  let := hLs.isAffineHom
  let : Smooth (Standard.leviScheme i ν (rootSet i ν Ks)).X.hom := hLs.smooth
  let : LinearOrder (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν Ks)) ν) :=
    IsWellOrder.linearOrder WellOrderingRel
  let : LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν Ks)).X) :=
    rationalPoint_locallyCompactSpace k _
  let : NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν Ks)).X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup _
  obtain ⟨f₁, hf₁⟩ := hsurj K ζ hζ X hX
  obtain ⟨f₂, hf₂⟩ := hsurj Ks ζs hζs _ hDX
  have l₁ := repLength_le_of_surjective f₁ hf₁
  have l₂ := repLength_le_of_surjective f₂ hf₂
  obtain ⟨sq⟩ := rationalAubertSquare_of_irreducible hG i ν hi hν X hX
  have e₄ := repLength_eq_of_iso
    ((jacquetFunctor.{u, max (u + 1) v} (std Ks) (closedU Ks)).mapIso sq)
  have a₁ := aubertFaceSource_repLength hG i ν hi hν K ζ hζ hex X
    (hasFiniteLength_of_isIrreducible hX)
  have a₂ := aubertFaceTarget_repLength hG i ν hi hν Ks
    ((DG).obj ((DG).obj X))
  have a₃ := aubertFaceSource_repLength hG i ν hi hν Ks ζs hζs hex _
    (hasFiniteLength_of_isIrreducible hDX)
  have a₄ := aubertFaceTarget_repLength hG i ν hi hν K ((DG).obj X)
  refine le_antisymm ?_ l₁
  exact (a₁.trans ((hQ X).trans (e₄.symm.trans a₂.symm))).trans_le
    (l₂.trans_eq (a₃.trans ((hQs _).trans a₄.symm)))

variable [Mono i.hom.hom.left] [Fintype (Weyl i)]
  (n : Group.RelativeWeyl.normalizer (torusPoints i))
  (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
  [T2Space (RationalPoint k G.X)]

/-- Assuming the exactness statement for the Aubert functors, the supportwise
comparison `D_{M_K}(r_{P̄}(A)) ≅ r_{P_K}(D_G A)` on a finite-length `A` supported
in a single cuspidal-support class, with the equality of lengths at irreducibles
supplied by `rationalAubertFace_length`. -/
def rationalAubertFaceIsoOfExact (hex : RationalAubertExactStatement.{u,v})
    (I : Finset (SimpleRoot i ν)) (A : aubertReps.{u,v} hG)
    (hA : rationalAubertSupport hG i ν hi hν I A) (hfl : A.HasFiniteLength) :
    (aubertFaceSource.{u,v} hG i ν hi hν K ζ hζ).obj A ≅
      (aubertFaceTarget.{u,v} hG i ν hi hν K).obj A :=
  rationalAubertFaceIso hG i ν hi hν K n hn ζ hζ hex
    (fun X hX => rationalAubertFace_length hG i ν hi hν K ζ hζ hex
      (fun K' _ _ _ _ ζ' hζ' => rationalAubertFace_exists.{u,v} hG i ν hi hν K' ζ' hζ') X hX)
    I A hA hfl

end Face

end Langlands.Aubert.General.RationalPointFamily
