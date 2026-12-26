import Langlands.Endoscopy.Global.AuxiliaryChange

/-! # Comparison of auxiliary L-embeddings up to the centre -/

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

namespace UpToCenter

/-- A morphism `A → B` of auxiliary data of the same realization:
* a homomorphism `map : G̃'_A → G̃'_B` over `G'`, restricting to a homomorphism `kernelMap` of the
  kernels `C̃'_A → C̃'_B`;
* a continuous L-homomorphism `lmap : ᴸG̃'_B → ᴸG̃'_A` over `W`, dual to `map` on maximal tori;
* `ξ̃'_A` and `lmap ∘ ξ̃'_B` differ pointwise by the centre of `Ĝ̃'_A`: for every `x`,
  `ξ̃'_A(x) = c(x) · lmap(ξ̃'_B(x))` with `c(x)` central in `Ĝ̃'_A`. This is weaker than an
  exact equality and weaker than asking for a central cocycle of `W`. In Arthur, *A stable trace
  formula I*, §6, p. 82, the comparison map `ε̃'` is chosen so that composition is exact. It
  differs from the standard embedding by a 1-cocycle of `W_F` with values in the centre.

The characters `λ̃'_A` and `λ̃'_B` are not compared. -/
structure Hom (A B : R.QuasiSplitAuxiliary) where
  map : (A.H.component A.index).G ⟶ (B.H.component B.index).G
  projection_comp : map ≫ B.projection B.index = A.projection A.index
  kernelMap : A.extension.globalKernel.Z ⟶ B.extension.globalKernel.Z
  kernel_comp : CommGroupScheme.groupHom kernelMap ≫ B.extension.globalKernel.embed B.index =
    A.extension.globalKernel.embed A.index ≫ map
  lmap : B.weilL.group →* A.weilL.group
  continuous : Continuous lmap
  lies_over : ∀ x, (lmap x : ComplexGL A.galoisL.n × S.W).2 = (x : ComplexGL B.galoisL.n × S.W).2
  embedding_comp : ∀ x, ∃ c ∈ A.galoisL.dual, (∀ y ∈ A.galoisL.dual, c * y = y * c) ∧
    (A.embedding x).1 = c * (lmap (B.lEmbedding x) : ComplexGL A.galoisL.n × S.W).1
  dual : ∃ (a : Choice F (A.H.component A.index).G) (b : Choice F (B.H.component B.index).G)
    (f : a.torus ⟶ b.torus),
    CommGroupScheme.groupHom f ≫ b.inclusion = a.inclusion ≫ map ∧
    ∀ (z : TorusDualPoints b)
      (hz : ((B.dualModel B.index).embed b z, (1 : S.W)) ∈ B.weilL.group),
      (lmap ⟨_, hz⟩ : ComplexGL A.galoisL.n × S.W).1 = (A.dualModel A.index).embed a
        (dualPullback a b ((CommGroupScheme.baseChange
          (algebraBaseMap F (AlgebraicClosure F))).map f) z)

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
finite set outside which both are unramified. The proposed witness is the fibre product
`G̃'_A ×_{G'} G̃'_B`, with kernel `C̃'_A × C̃'_B` and the L-embedding `ξ̃'_A` followed by the
standard L-map `ᴸG̃'_A → ᴸG̃'_C`. Arthur, *A stable trace formula I*, §6, p. 82, uses such a
fibre product as a common refinement of auxiliary data for a Levi subgroup. The statement
here, for two arbitrary auxiliary data with the unramified condition at every finite set,
generalizes that use; it is not stated in this form in the sources. -/
def DominationStatement : Prop :=
  ∀ (S : Setting F) (D : S.Datum) (R : Realization D) (A B : R.QuasiSplitAuxiliary),
    ∃ C : R.QuasiSplitAuxiliary, Nonempty (Hom C A) ∧ Nonempty (Hom C B) ∧
      ∀ V : Finset (Place F), A.IsUnramifiedOutside V → B.IsUnramifiedOutside V →
        C.IsUnramifiedOutside V

end UpToCenter

end Realization.QuasiSplitAuxiliary

end Langlands.Endoscopy.Global
