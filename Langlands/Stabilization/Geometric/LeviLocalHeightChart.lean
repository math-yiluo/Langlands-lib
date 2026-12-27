import Langlands.Stabilization.Geometric.LocalFactorTopology
import Langlands.Stabilization.Geometric.LeviComponentEmbedding
import Langlands.Stabilization.Geometric.SL2ParabolicTrace

/-! # Intrinsic local heights and the height bounds on all global components -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open scoped CategoryTheory.MonObj Classical Pointwise

universe u

namespace Langlands.Stabilization.Geometric

attribute [local instance] Component.pointTopology

theorem ac_eq_of_height_equiv {X A B : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    [AddCommGroup A] [AddCommGroup B] (C : HeightChart X A) (D : HeightChart X B)
    (e : A ≃ B) (he : ∀ x, e (C.height x) = D.height x) : C.ac = D.ac := by
  have hc (y : A) (f : X → ℂ) : C.cut (point y) f = D.cut (point (e y)) f := by
    funext x
    change point y (C.height x) * f x = point (e y) (D.height x) * f x
    simp only [point, ← he, e.injective.eq_iff]
  ext f
  constructor
  · intro h
    refine ⟨h.1, fun y => ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [← hc]
    exact h.2 z
  · intro h
    exact ⟨h.1, fun y => by rw [hc]; exact h.2 _⟩

def heightEquiv {S : Scheme.{u}} {A B : GroupScheme S} (e : A ≅ B) :
    HeightSpace A ≃ₗ[ℝ] HeightSpace B where
  toLinearMap := ambientHeight e.hom
  invFun := ambientHeight e.inv
  left_inv x := by
    change ambientHeight e.inv (ambientHeight e.hom x) = x
    rw [← ambientHeight_comp, Iso.hom_inv_id, ambientHeight_id]
  right_inv x := by
    change ambientHeight e.hom (ambientHeight e.inv x) = x
    rw [← ambientHeight_comp, Iso.inv_hom_id, ambientHeight_id]

section Local

variable {k : Type u} [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The local chart uses the rational characters of the local component
itself, independently of a choice of global component over it. -/
def Component.padicChart (C : Component k) : HeightChart C.points (RealCharacterDual k C.G) where
  linear := (Endoscopy.localHeight C.G).toAdditive
  origin := 0
  loc := by
    have : IsAffine C.G.X.left := RationalTest.component_affine C
    have : LocallyOfFiniteType C.G.X.hom := RationalTest.component_finiteType C
    exact isLocallyConstant_padicHeight C.G

theorem Component.padicChart_height (C : Component k) (x : C.points) :
    C.padicChart.height x = padicHeight C.G x := zero_add _

end Local

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
  (i : M.Index) (v : FinitePlace F)

private local instance : ValuativeRel (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).localField
private local instance : ValuativeRel (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).localField
private local instance : IsTopologicalRing (AtPlace F (.inr v)) :=
  inferInstanceAs (IsTopologicalRing (FiniteCompletion F v))
private local instance : T2Space (AtPlace F (.inr v)) :=
  Langlands.BruhatTits.localField_t2Space (AtPlace F (.inr v))

attribute [local instance] RationalTest.component_group RationalTest.component_hausdorff
  RationalTest.component_locallyCompact RationalTest.component_disconnected
  GlobalKGroup.factorPoints_isTopologicalGroup GlobalKGroup.factorPoints_t2Space
  GlobalKGroup.factorPoints_locallyCompactSpace GlobalKGroup.factorPoints_totallyDisconnectedSpace

theorem GlobalKGroup.factorHeight_eq (x : M.factorPoints i (.inr v)) :
    ambientHeight ((M.localization (.inr v)).component i).iso.inv
      (((M.localGroup (.inr v)).component ((M.localization (.inr v)).index i)).padicChart.height x) =
        M.factorHeight i v x := by
  rw [Component.padicChart_height]
  exact DFunLike.ext _ _ fun χ => Endoscopy.localHeight_restrict _ x χ

theorem GlobalKGroup.factorHeightChart_ac :
    (((M.localGroup (.inr v)).component ((M.localization (.inr v)).index i)).padicChart).ac =
      (M.factorHeightChart i v).ac := by
  refine ac_eq_of_height_equiv _ _
    (heightEquiv ((M.localization (.inr v)).component i).iso.symm).toEquiv fun x => ?_
  exact (M.factorHeight_eq i v x).trans (M.factorHeightChart_height i v x).symm

namespace GlobalLeviEmbedding

variable (m : GlobalLeviEmbedding M G)

/-- Identify the ambient local component of the localized Levi with
the base change of the global ambient component. -/
def ambientIso :
    ((G.localGroup (.inr v)).component
      ((m.localLevi (.inr v)).index ((M.localization (.inr v)).index i))).G ≅
    (GroupScheme.baseChange (algebraBaseMap F (AtPlace F (.inr v)))).obj
      (G.component (m.index i)).G :=
  eqToIso (congrArg (fun j => ((G.localGroup (.inr v)).component j).G)
    (m.localizes (.inr v) i).choose) ≪≫ ((G.localization (.inr v)).component (m.index i)).iso.symm

private theorem height_square {S : Scheme.{u}} {A B C D E : GroupScheme S}
    (a : A ≅ B) (b : C ≅ D) (d : E ≅ D) (j : B ⟶ E) (l : A ⟶ C)
    (h : a.hom ≫ j ≫ d.hom = l ≫ b.hom) (x : HeightSpace B) :
    ambientHeight (d ≪≫ b.symm).hom (ambientHeight j x) =
      ambientHeight l (ambientHeight a.inv x) := by
  have he : j ≫ (d ≪≫ b.symm).hom = a.inv ≫ l := by
    apply (cancel_epi a.hom).mp
    rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc j, ← Category.assoc, h]
    simp
  rw [← ambientHeight_comp, he, ambientHeight_comp]

theorem ambientIso_height (x : M.factorPoints i (.inr v)) :
    ambientHeight (m.ambientIso i v).hom (ambientHeight
      ((m.localLevi (.inr v)).map ((M.localization (.inr v)).index i))
      (((M.localGroup (.inr v)).component ((M.localization (.inr v)).index i)).padicChart.height x)) =
    ambientHeight ((GroupScheme.baseChange (algebraBaseMap F (AtPlace F (.inr v)))).map
      (m.map i)) (M.factorHeight i v x) := by
  rw [← M.factorHeight_eq i v]
  exact height_square ((M.localization (.inr v)).component i).iso
    ((G.localization (.inr v)).component (m.index i)).iso
    (eqToIso (congrArg (fun j => ((G.localGroup (.inr v)).component j).G)
      (m.localizes (.inr v) i).choose)) _ _ (m.atComponent_eq i (.inr v)) _

theorem bounds_of_local {Z : Subgroup (M.factorPoints i (.inr v))}
    {f : M.factorPoints i (.inr v) → ℂ}
    (ha : f ∈ (((M.localGroup (.inr v)).component
      ((M.localization (.inr v)).index i)).padicChart).ac)
    {S : Set (RealCharacterDual (AtPlace F (.inr v)) ((G.localGroup (.inr v)).component
      ((m.localLevi (.inr v)).index ((M.localization (.inr v)).index i))).G)}
    (hs : IsCompact S)
    (ht : ∀ x ∈ tsupport f, ∃ z : Z, z.val * x ∈ tsupport f ∧
      ambientHeight ((m.localLevi (.inr v)).map ((M.localization (.inr v)).index i))
        (((M.localGroup (.inr v)).component ((M.localization (.inr v)).index i)).padicChart.height
          (z.val * x)) ∈ S) :
    M.FiniteSupportBounds i (m.map i) v Z f := by
  rw [M.factorHeightChart_ac i v] at ha
  have := finiteDimensional_height ((G.localGroup (.inr v)).component
    ((m.localLevi (.inr v)).index ((M.localization (.inr v)).index i))).reductive
  refine M.finiteSupportBounds_of_fibres i (m.map i) v Z ?_
    (hs.image (realCharacterDualMap (AtPlace F (.inr v)) _ _
      (m.ambientIso i v).hom).continuous_of_finiteDimensional) ?_
  · intro y
    rw [← funext (M.factorHeightChart_height i v)]
    exact isCompact_tsupport_inter_heightFibre _ ⟨f, ha⟩ y
  intro x hx
  obtain ⟨z, hz, h⟩ := ht x hx
  exact ⟨z, hz, _, h, m.ambientIso_height i v (z.val * x)⟩

end GlobalLeviEmbedding
end Langlands.Stabilization.Geometric
