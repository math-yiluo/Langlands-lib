import Langlands.Stabilization.Geometric.Descent.GlobalFrameCenter
import Langlands.Stabilization.Geometric.Descent.LocalizeDescendant
import Langlands.Stabilization.Geometric.Descent.InvariantTermConstruction

/-! # The Jordan slice on the inherited central torus -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {i : G.Index} {l : H.Index}
    {s : (G.component i).points}

namespace GlobalDescendant

variable (E : GlobalDescendant q s H l) (χ : q.globalKernel.Character)

/-- The original character on the torus equipped with its descendant embeddings. -/
def character : E.center.Character := χ.comap (Z := E.center) (𝟙 _)

theorem character_eq : (E.character χ).character = χ.character := by
  apply ContinuousMonoidHom.ext
  intro z
  change χ.character (AdelicGroupPoints.map F _ _ (𝟙 _) z) = χ.character z
  rw [AdelicGroupPoints.map_apply, affinePointsTarget_apply, Grp.id_hom_hom, Category.comp_id]

theorem character_unitary_iff : (E.character χ).IsUnitary ↔ χ.IsUnitary := by
  unfold GlobalCentralTorus.Character.IsUnitary
  rw [E.character_eq]
  rfl

theorem character_onPlaces (S : Finset (Place F)) (z : q.globalKernel.Points S) :
    (E.character χ).onPlaces S z = χ.onPlaces S z := by
  simp only [GlobalCentralTorus.Character.onPlaces, MonoidHom.coe_mk, OneHom.coe_mk,
    GlobalCentralTorus.Character.localCharacter, GlobalCentralTorus.Character.atPlace,
    E.character_eq]
  rfl

theorem center_respects : E.center.embed l ≫ E.inclusion =
    (Iso.refl q.globalKernel.Z.toGrp).hom ≫ q.globalKernel.embed i := by
  rw [E.center_embed_comp, Iso.refl_hom, Category.id_comp]

end GlobalDescendant

variable {χ : q.globalKernel.Character} {K : ∀ i, Levels (G.component i).G}
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)

namespace RationalFibre.BoundedRep

variable {c : χ.SS S} {a : RationalFibre q c} (p : BoundedRep K a)
    (E : GlobalDescendant q p.s H l)

/-- The semisimple rational point and the descendant model determine a
slice, using the identity on the underlying torus. -/
def descendantSlice : JordanSlice (E.localDescendant S) χ (E.character χ) :=
  p.jordanSlice (Z := E.center) (eZ := Iso.refl _) hS (E.isLocalization S) E.center_respects

theorem localizes_descendantSlice : E.Localizes (p.descendantSlice hS E) :=
  ⟨E.center_respects, E.isLocalization S⟩

end RationalFibre.BoundedRep

variable {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {a : RationalFibre q (A.semisimple e)}

/-- The remaining test, distribution, coefficient and germ data on the
descendant of a bounded representative. -/
structure InvariantSliceData (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (p : RationalFibre.BoundedRep K a) (E : GlobalDescendant q p.s H l) where
  U : GeometricTests (E.character χ) S
  D : DistributionBasis (E.character χ) S U
  C : CoefficientFamilies.{u,v,w,r} D
  compatible : ConjugationCompatible ((E.localDescendant S).testValues U)
    (D.invariantUnipAt (H.indices S l))
  R : (p.descendantSlice hS E).GermTransport A D .ordinary
  basis : R.BasisOn ((p.descendantSlice hS E).ordinaryFamily A e.1)

namespace InvariantSliceData

variable {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    {p : RationalFibre.BoundedRep K a} {E : GlobalDescendant q p.s H l}
    (B : InvariantSliceData.{u,v,w,r} hS p E)

/-- The term supported by these data at the given rational representative. -/
def term : InvariantTerm.{u,v,w,r} A e :=
  p.invariantTerm (Z := E.center) (eZ := Iso.refl _) hS (E.isLocalization S)
    E.center_respects B.C B.compatible B.R B.basis

theorem atRep : B.term.AtRep p := rfl

theorem fibre : B.term.fibre = a := B.atRep.spec.1

end InvariantSliceData

end Langlands.Stabilization.Geometric.Descent
