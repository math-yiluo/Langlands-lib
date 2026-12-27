import Langlands.Stabilization.Geometric.LeviLocalHeightChart
import Langlands.Stabilization.Geometric.LeviFactorSpan
import Langlands.Stabilization.Geometric.UnipotentOrbitProof
import Langlands.Group.UnitaryCharacterExtension

/-! # The distinguished factor on a local multiple group -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.TraceFormula.Ordinary
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Group.UnitaryCharacterExtension
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open scoped CategoryTheory.MonObj Classical Pointwise

universe u w

namespace Langlands.Stabilization.Geometric
namespace LocalLeviTests

attribute [local instance] Component.pointTopology

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {ζ : W.Character} (hζ : ζ.IsUnitary)

def centralImage (W : GlobalCentralTorus M) (p : Place F) (j : (M.localGroup p).Index) :
    Subgroup ((M.localGroup p).component j).points :=
  (rationalPoints.map ((W.localTorus p).embed j)).range

def identify (W : GlobalCentralTorus M) (p : Place F) (j : (M.localGroup p).Index) :
    W.LocalPoints p ≃* centralImage W p j :=
  MonoidHom.ofInjective ((W.localTorus p).embed_injective j)

theorem norm_local (hζ : ζ.IsUnitary) (p : Place F) (z : W.LocalPoints p) :
    ‖(ζ.localCharacter p z : ℂ)‖ = 1 := by
  let : IsAffine W.Z.toGrp.X.left := W.induced.isAffine
  exact hζ (ofPlace F W.Z.toGrp p (W.toPlacePoints p z))

/-- Restrict the character to a place and transport along the central embedding. -/
def imageCharacter (hζ : ζ.IsUnitary) (p : Place F) (j : (M.localGroup p).Index) :
    centralImage W p j →* Circle :=
  (toCircle (ζ.localCharacter p) (norm_local hζ p)).comp (identify W p j).symm.toMonoidHom

theorem imageCharacter_apply (p : Place F) (j : (M.localGroup p).Index) (z : W.LocalPoints p) :
    (imageCharacter hζ p j (identify W p j z) : ℂ) = (ζ.localCharacter p z : ℂ) := by
  simp [imageCharacter]

variable (m : GlobalLeviEmbedding M G) (v : FinitePlace F)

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

def part (M : GlobalKGroup F) (v : FinitePlace F) (i : M.Index) :
    ((M.localGroup (.inr v)).toMultipleGroup.points → ℂ) →ₗ[ℂ] (M.factorPoints i (.inr v) → ℂ) :=
  LinearMap.pi fun x => LinearMap.proj ⟨(M.localization (.inr v)).index i, x⟩

/-- Impose the distinguished bounds simultaneously over all global lifts. -/
def special (hζ : ζ.IsUnitary) (m : GlobalLeviEmbedding M G) (v : FinitePlace F) :
    Submodule ℂ ((M.localGroup (.inr v)).toMultipleGroup.points → ℂ) :=
  ⨅ i, ((M.factorHeightChart i v).ac ⊓
    M.finiteSupportSubmodule i (m.map i) v (W.factorImage i (.inr v))
      (imageCharacter hζ (.inr v) ((M.localization (.inr v)).index i))).comap (part M v i)

theorem special_component {V : Finset (Place F)} (hv : Sum.inr v ∈ V) (i : M.Index)
    {f : (M.localGroup (.inr v)).toMultipleGroup.points → ℂ} (hf : f ∈ special hζ m v) :
    M.FiniteSupportBounds i (m.map i) v (W.factorImage i (.inr v)) (part M v i f) ∧
      GeometricTests.FactorCentral ζ i (⟨.inr v, hv⟩ : V) (part M v i f) ∧
      part M v i f ∈ (M.factorHeightChart i v).ac := by
  have h := (Submodule.mem_iInf _).mp hf i
  refine ⟨h.2.2, ?_, h.1⟩
  intro x z
  have e := h.2.1 (identify W (.inr v) ((M.localization (.inr v)).index i) z) x
  exact e.trans (congrArg (fun a : ℂ => a⁻¹ * part M v i f x)
    (imageCharacter_apply hζ (.inr v) ((M.localization (.inr v)).index i) z))

variable {I : (M.localGroup (.inr v)).Index → Type w}
  (O : ∀ j, OrbitalChart (((M.localGroup (.inr v)).component j).padicChart) (I j))
  (frame : HaarFrame.{u})

def componentTests (hζ : ζ.IsUnitary)
    (O : ∀ j, OrbitalChart (((M.localGroup (.inr v)).component j).padicChart) (I j))
    (j : (M.localGroup (.inr v)).Index) : Tests.{u,w} :=
  centralTests (O j) (centralImage W (.inr v) j) (imageCharacter hζ (.inr v) j)

/-- The local orbital family retains the component of every argument. -/
def tests (hζ : ζ.IsUnitary)
    (O : ∀ j, OrbitalChart (((M.localGroup (.inr v)).component j).padicChart) (I j))
    (frame : HaarFrame.{u}) : Tests.{u,w} where
  Test := ∀ j, (componentTests v hζ O j).Test
  haar := frame
  Index := Σ j, I j
  orbital y := ((componentTests v hζ O y.1).orbital y.2).comp (LinearMap.proj y.1)

def embed (hζ : ζ.IsUnitary)
    (O : ∀ j, OrbitalChart (((M.localGroup (.inr v)).component j).padicChart) (I j))
    (frame : HaarFrame.{u}) :
    (tests v hζ O frame).Test →ₗ[ℂ] ((M.localGroup (.inr v)).toMultipleGroup.points → ℂ) where
  toFun f x := (f x.1).val.val x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem embed_injective : Function.Injective (embed v hζ O frame) := by
  intro f g h
  funext j
  exact Subtype.ext (Subtype.ext (funext (fun x => congrFun h ⟨j, x⟩)))

/-- Compact ambient height support of the orbital class, allowing central
translations of the argument. -/
def Projected (hζ : ζ.IsUnitary) (m : GlobalLeviEmbedding M G)
    (O : ∀ j, OrbitalChart (((M.localGroup (.inr v)).component j).padicChart) (I j))
    (frame : HaarFrame.{u}) (x : (tests v hζ O frame).Q) : Prop :=
  ∀ j, ∃ S : Set (RealCharacterDual (AtPlace F (.inr v))
    ((G.localGroup (.inr v)).component ((m.localLevi (.inr v)).index j)).G),
    IsCompact S ∧ ∀ k : I j, (∀ z : centralImage W (.inr v) j,
      ambientHeight ((m.localLevi (.inr v)).map j)
        ((O j).ht k + ((M.localGroup (.inr v)).component j).padicChart.linear
          (Additive.ofMul z.val)) ∉ S) → (tests v hζ O frame).eval ⟨j, k⟩ x = 0

theorem representative (x : (tests v hζ O frame).Q) (hx : Projected v hζ m O frame x) :
    ∃ f : (tests v hζ O frame).Test, embed v hζ O frame f ∈ special hζ m v ∧
      (tests v hζ O frame).classOf f = x := by
  obtain ⟨a, rfl⟩ : ∃ a, (tests v hζ O frame).classOf a = x := Submodule.mkQ_surjective _ x
  choose S hS hs using hx
  choose f hf he hK hfib hb ht using fun j =>
    exists_centralRepresentative_ambientHeight (O j)
      (ambientHeight ((m.localLevi (.inr v)).map j)) (S j)
      ((componentTests v hζ O j).classOf (a j)) (hs j)
  refine ⟨f, ?_, (orbitalQuotient _).1 _ _ |>.mpr ?_⟩
  · apply (Submodule.mem_iInf _).mpr
    intro i
    let j := (M.localization (.inr v)).index i
    refine ⟨?_, he j, ?_⟩
    · exact (M.factorHeightChart_ac i v) ▸ (f j).val.property
    exact m.bounds_of_local i v (f j).val.property (hS j) (ht j)
  rintro ⟨j, k⟩
  exact congrArg ((componentTests v hζ O j).eval k) (hf j)

/-- Extend the distinguished submodule by zero at infinite places. -/
def specialAt (hζ : ζ.IsUnitary) (m : GlobalLeviEmbedding M G) :
    ∀ p, Submodule ℂ ((M.localGroup p).toMultipleGroup.points → ℂ)
  | .inl _ => ⊥
  | .inr p => special hζ m p

variable {V : Finset (Place F)} {s : Finset V} {K : GeometricTests.ArchCompact W V}

theorem factors {A : ∀ u : s, Submodule ℂ ((M.localGroup u.val.val).toMultipleGroup.points → ℂ)}
    {B : ∀ w : V, Submodule ℂ ((M.localGroup w.val).toMultipleGroup.points → ℂ)}
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (m.map i) V)
    (ha : ∀ u, A u ≤ specialAt hζ m u.val.val)
    (hb : ∀ i w, ∀ f ∈ B w, GeometricTests.OrdinaryFactor ζ K i w (localPart M i w f)) :
    LeviFactors m ζ K s A B := by
  refine ⟨hp, ?_, ?_, hb⟩
  · rintro i ⟨⟨p | p, hv⟩, hu⟩ f hf
    · have h := (Finset.mem_filter.mp (hp i hu)).2
      simp at h
    have h := special_component hζ m p hv i (ha _ hf)
    exact ⟨h.1, h.2.1⟩
  · intro i p hv hu f hf
    exact (special_component hζ m p hv i (ha _ hf)).2.2

end LocalLeviTests
end Langlands.Stabilization.Geometric
