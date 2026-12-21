import Langlands.Endoscopy.Global.QuasiSplitAuxiliary

/-! # Morphisms of auxiliary data and change of auxiliary data -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F]

namespace Realization.QuasiSplitAuxiliary

variable {S : Setting F} {D : S.Datum} {R : Realization D}

/-- The Weil form `ᴸG̃'` of the L-group of `G̃'`, inflated along `W → Gal(F̄/F)`. -/
abbrev weilL (A : R.QuasiSplitAuxiliary) : MatrixLGroup S.W :=
  A.galoisL.weilPullback S.projection.toMonoidHom

theorem embedding_mem (A : R.QuasiSplitAuxiliary) (x : D.datum.group) :
    A.embedding x ∈ A.weilL.group :=
  A.mem x

/-- The L-embedding `ξ̃' : 𝒢' → ᴸG̃'` with values in the Weil form. -/
def lEmbedding (A : R.QuasiSplitAuxiliary) : D.datum.group →* A.weilL.group :=
  A.embedding.codRestrict A.weilL.group A.embedding_mem

@[simp] theorem coe_lEmbedding (A : R.QuasiSplitAuxiliary) (x : D.datum.group) :
    (A.lEmbedding x : ComplexGL A.galoisL.n × S.W) = A.embedding x :=
  rfl

/-- A morphism `A → B` of auxiliary data of the same realization:
* a homomorphism `map : G̃'_A → G̃'_B` over `G'`, restricting to a homomorphism `kernelMap` of the
  kernels `C̃'_A → C̃'_B`;
* a continuous L-homomorphism `lmap : ᴸG̃'_B → ᴸG̃'_A` over `W` with `ξ̃'_A = lmap ∘ ξ̃'_B`, dual to
  `map` on maximal tori;
* the characters satisfy `λ̃'_A = λ̃'_B ∘ kernelMap` on `C̃'_A(𝔸)`. -/
structure Hom (A B : R.QuasiSplitAuxiliary) where
  map : (A.H.component A.index).G ⟶ (B.H.component B.index).G
  projection_comp : map ≫ B.projection B.index = A.projection A.index
  kernelMap : A.extension.globalKernel.Z ⟶ B.extension.globalKernel.Z
  kernel_comp : CommGroupScheme.groupHom kernelMap ≫ B.extension.globalKernel.embed B.index =
    A.extension.globalKernel.embed A.index ≫ map
  lmap : B.weilL.group →* A.weilL.group
  continuous : Continuous lmap
  lies_over : ∀ x, (lmap x : ComplexGL A.galoisL.n × S.W).2 = (x : ComplexGL B.galoisL.n × S.W).2
  embedding_comp : ∀ x, A.lEmbedding x = lmap (B.lEmbedding x)
  dual : ∃ (a : Choice F (A.H.component A.index).G) (b : Choice F (B.H.component B.index).G)
    (f : a.torus ⟶ b.torus),
    CommGroupScheme.groupHom f ≫ b.inclusion = a.inclusion ≫ map ∧
    ∀ (z : TorusDualPoints b)
      (hz : ((B.dualModel B.index).embed b z, (1 : S.W)) ∈ B.weilL.group),
      (lmap ⟨_, hz⟩ : ComplexGL A.galoisL.n × S.W).1 = (A.dualModel A.index).embed a
        (dualPullback a b ((CommGroupScheme.baseChange
          (algebraBaseMap F (AlgebraicClosure F))).map f) z)
  character_comp : ∀ c : A.KernelPoints, A.kernelCharacter.character c =
    B.kernelCharacter.character (affinePointsTarget A.extension.globalKernel.Z.toGrp
      (CommGroupScheme.groupHom kernelMap) (CommAlgCat.of F (Adeles F)) c)

omit [NumberField F] in
theorem rationalPoints_map_map {K : Type} [Field K] {X Y Z : GroupScheme (Spec (CommRingCat.of K))}
    (f : X ⟶ Y) (g : Y ⟶ Z) (y : rationalPoints X) :
    rationalPoints.map g (rationalPoints.map f y) = rationalPoints.map (f ≫ g) y := by
  simp only [rationalPoints.map_apply]
  exact Category.assoc _ _ _

namespace Hom

variable {A B : R.QuasiSplitAuxiliary} (φ : Hom A B)

/-- The morphism on `F_v`-points `G̃'_A(F_v) → G̃'_B(F_v)`. -/
def localMap (v : Place F) : (A.localTarget v).points →* (B.localTarget v).points :=
  rationalPoints.map ((A.localIso v).inv ≫
    (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map φ.map ≫ (B.localIso v).hom)

/-- The morphism of local groups lies over `G'_v`. -/
theorem localMap_projection (v : Place F) (x : (A.localTarget v).points) :
    B.localProjectionPoints v (φ.localMap v x) = A.localProjectionPoints v x := by
  have h : ((A.localIso v).inv ≫
      (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map φ.map ≫
        (B.localIso v).hom) ≫ B.localProjection v = A.localProjection v := by
    simp only [localProjection]
    rw [← φ.projection_comp, Functor.map_comp]
    erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  simp only [localProjectionPoints, localMap]
  rw [rationalPoints_map_map, h]

end Hom

/-- Any two auxiliary data of a realization are dominated by a third, unramified outside every
finite set outside which both are unramified (Arthur, *A stable trace formula I*, §4, p. 58;
Langlands–Shelstad, §4.4): the fibre product `G̃'_A ×_{G'} G̃'_B`, with kernel
`C̃'_A × C̃'_B`, L-embedding induced by `(ξ̃'_A, ξ̃'_B)` and character `λ̃'_A ⊗ λ̃'_B`. -/
def DominationStatement : Prop :=
  ∀ (S : Setting F) (D : S.Datum) (R : Realization D) (A B : R.QuasiSplitAuxiliary),
    ∃ C : R.QuasiSplitAuxiliary, Nonempty (Hom C A) ∧ Nonempty (Hom C B) ∧
      ∀ V : Finset (Place F), A.IsUnramifiedOutside V → B.IsUnramifiedOutside V →
        C.IsUnramifiedOutside V

/-- Existence of auxiliary data (Langlands–Shelstad, §4.4 and §6.2; Arthur, *A stable trace
formula I*, §4, p. 58): every realization of a global datum admits auxiliary data, and when the
datum is unramified outside a finite set `V` containing the places where `G'` ramifies, the
auxiliary data can be chosen unramified outside `V`. The ramification of `G'` enters through
the hypothesis that the local groups `G'_v` are unramified outside `V`. -/
def ExistenceStatement : Prop :=
  ∀ (S : Setting F) (D : S.Datum) (R : Realization D),
    Nonempty R.QuasiSplitAuxiliary ∧
    ∀ V : Finset (Place F), S.IsUnramifiedOutside D V →
      (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → IsUnramifiedGroup v (R.localGroup (.inr v))) →
      ∃ A : R.QuasiSplitAuxiliary, A.IsUnramifiedOutside V

end Realization.QuasiSplitAuxiliary

end Langlands.Endoscopy.Global
