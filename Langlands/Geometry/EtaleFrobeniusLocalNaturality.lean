import Langlands.Geometry.EtaleCorrespondenceCoefficientRefinement
import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

/-! # Naturality of the local Lefschetz trace -/

noncomputable section

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open EtaleDerivedSections EtaleInverseImage EtaleCorrespondenceCoefficientRefinement

universe u

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

variable {R : Type u} [CommRing R]
variable {X C : Scheme.{u}} {c₁ c₂ : C ⟶ X} {F : X ⟶ X}
variable {S T : ℕᵒᵖ ⥤ ModuleSheaf X R}

local notation "I[" f "]" => inverseImage f R

/-- An isomorphism of coefficient diagrams induces an isomorphism on sections
after inverse image along a correspondence leg and a geometric point. -/
def pointCoefficientSectionsIso {Ω : Type u} [Field Ω] (e : S ≅ T)
    (c : C ⟶ X) (y : Spec (.of Ω) ⟶ C) :
    ((S ⋙ I[c]) ⋙ I[y]) ⋙ sections (Spec (.of Ω)) R ≅
      ((T ⋙ I[c]) ⋙ I[y]) ⋙ sections (Spec (.of Ω)) R :=
  isoWhiskerRight (isoWhiskerRight (isoWhiskerRight e I[c]) I[y]) (sections (Spec (.of Ω)) R)

/-- An isomorphism of coefficient diagrams preserving Frobenius and the correspondence
map preserves the fixed-point sum. -/
theorem fixedPointSum_eq_of_iso (K : Type u) [Field K] [Algebra R K]
    {Ω : Type u} [Field Ω] (s : X ⟶ Spec (.of Ω)) (e : S ≅ T)
    (φ : S ⋙ I[F] ⟶ S) (ψ : T ⋙ I[F] ⟶ T)
    (α : S ⋙ I[c₂] ⟶ S ⋙ I[c₁]) (β : T ⋙ I[c₂] ⟶ T ⋙ I[c₁])
    (hφ : whiskerRight e.hom I[F] ≫ ψ = φ ≫ e.hom)
    (hα : whiskerRight e.hom I[c₂] ≫ β = α ≫ whiskerRight e.hom I[c₁]) :
    fixedPointSum K s φ α = fixedPointSum K s ψ β := by
  unfold fixedPointSum
  refine finsum_congr fun point => ?_
  let y := point.1
  have hy : y ≫ c₁ = (y ≫ c₂) ≫ F := point.2.2
  let Q := sections (Spec (.of Ω)) R
  apply trace_baseChange_limMap_eq_of_intertwines K (pointCoefficientSectionsIso e c₁ y)
  refine NatTrans.ext (funext fun k => ?_)
  have hr := congrArg (fun t => t.app k) hφ
  have hc := congrArg (fun t => t.app k) hα
  have hs := (inverseImageSquare R c₁ F y (y ≫ c₂) hy).hom.naturality (e.hom.app k)
  have ht := (inverseImageComp R c₂ y).inv.naturality (e.hom.app k)
  simp only [NatTrans.comp_app, whiskerRight_app, Functor.comp_map] at hr hc hs ht
  simp only [localOperator, pointCoefficientSectionsIso, isoWhiskerRight_hom, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app]
  change Q.map _ ≫ Q.map _ = Q.map _ ≫ Q.map _
  rw [← Q.map_comp, ← Q.map_comp]
  apply congrArg Q.map
  simp only [Category.assoc]
  rw [reassoc_of% hs, ← I[y ≫ c₂].map_comp_assoc, hr, I[y ≫ c₂].map_comp,
    Category.assoc, reassoc_of% ht,
    ← I[y].map_comp (I[c₂].map (e.hom.app k)) (β.app k), hc, I[y].map_comp]

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
