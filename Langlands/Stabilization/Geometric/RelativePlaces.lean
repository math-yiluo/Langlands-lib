import Langlands.Stabilization.Geometric.LocalProduct
import Langlands.GroupScheme.Rational.CharacterBaseChange
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # Relative height spaces and the places in geometric splitting -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

variable {B S : Scheme.{u}} {M G : GroupScheme B}

/-- The real dual of the rational character group. -/
abbrev HeightSpace (H : GroupScheme B) := rationalCharacters H →+ ℝ

/-- Restriction to the characters coming from the ambient group. -/
def ambientHeight (i : M ⟶ G) : HeightSpace M →ₗ[ℝ] HeightSpace G where
  toFun x := x.comp (characterRestrict i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Arthur's `𝔞_M^G` for the given inclusion. -/
def relativeHeight (i : M ⟶ G) : Submodule ℝ (HeightSpace M) :=
  LinearMap.ker (ambientHeight i)

/-- The local-to-global projection on absolute height spaces, for base change by `b`. -/
def projectHeight (b : S ⟶ B) (H : GroupScheme B) :
    HeightSpace ((GroupScheme.baseChange b).obj H) →ₗ[ℝ] HeightSpace H where
  toFun x := x.comp (rationalCharacters.baseChange b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ambientHeight_projectHeight (b : S ⟶ B) (i : M ⟶ G)
    (x : HeightSpace ((GroupScheme.baseChange b).obj M)) :
    ambientHeight i (projectHeight b M x) =
      projectHeight b G (ambientHeight ((GroupScheme.baseChange b).map i) x) := by
  ext χ
  exact congrArg x (rationalCharacters.baseChange_characterRestrict b i χ)

/-- The canonical projection on relative height spaces. -/
def projectRelative (b : S ⟶ B) (i : M ⟶ G) :
    relativeHeight ((GroupScheme.baseChange b).map i) →ₗ[ℝ] relativeHeight i :=
  (projectHeight b M).restrict fun x hx => by
    rw [relativeHeight, LinearMap.mem_ker, ambientHeight_projectHeight]
    rw [relativeHeight, LinearMap.mem_ker] at hx
    rw [hx, map_zero]

private theorem bijective_iff_ker {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (f : X →ₗ[ℝ] Y) (hs : Function.Surjective f) :
    Function.Bijective f ↔ LinearMap.ker f = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  exact ⟨fun hj => hj.1, fun hk => ⟨hk, hs⟩⟩

private theorem bijective_iff_dim {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (f : X →ₗ[ℝ] Y) (hs : Function.Surjective f) :
    Function.Bijective f ↔ Module.finrank ℝ X = Module.finrank ℝ Y :=
  ⟨fun h => (LinearEquiv.ofBijective f h).finrank_eq, fun he =>
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs, hs⟩⟩

theorem projectRelative_bijective_iff_ker_eq_bot (b : S ⟶ B) (i : M ⟶ G)
    (hs : Function.Surjective (projectRelative b i)) :
    Function.Bijective (projectRelative b i) ↔ LinearMap.ker (projectRelative b i) = ⊥ := by
  have h := bijective_iff_ker (X := relativeHeight ((GroupScheme.baseChange b).map i))
    (Y := relativeHeight i)
  exact h (projectRelative b i) hs

theorem projectRelative_bijective_iff_finrank_eq (b : S ⟶ B) (i : M ⟶ G)
    [FiniteDimensional ℝ (relativeHeight ((GroupScheme.baseChange b).map i))]
    [FiniteDimensional ℝ (relativeHeight i)]
    (hs : Function.Surjective (projectRelative b i)) :
    Function.Bijective (projectRelative b i) ↔
      Module.finrank ℝ (relativeHeight ((GroupScheme.baseChange b).map i)) =
        Module.finrank ℝ (relativeHeight i) := by
  have h := bijective_iff_dim (X := relativeHeight ((GroupScheme.baseChange b).map i))
    (Y := relativeHeight i)
  exact h (projectRelative b i) hs

section NumberField

variable {F : Type u} [Field F] [NumberField F]
  {M G : GroupScheme (Spec (CommRingCat.of F))}

open Classical in
/-- The finite places of `V` at which the relative projection is an isomorphism. -/
def geometricPlaces (V : Finset (Place F)) (i : M ⟶ G) : Finset (Place F) :=
  V.filter fun v => v.isRight ∧
    Function.Bijective (projectRelative (algebraBaseMap F (AtPlace F v)) i)

@[simp] theorem mem_geometricPlaces (V : Finset (Place F)) (i : M ⟶ G) (v : Place F) :
    v ∈ geometricPlaces V i ↔ v ∈ V ∧ v.isRight ∧
      Function.Bijective (projectRelative (algebraBaseMap F (AtPlace F v)) i) := by
  classical
  exact Finset.mem_filter

theorem exists_ne_zero_of_notMem_geometricPlaces {V : Finset (Place F)} (i : M ⟶ G)
    {v : Place F} (hv : v ∈ V) (hf : v.isRight)
    (hs : Function.Surjective (projectRelative (algebraBaseMap F (AtPlace F v)) i))
    (hn : v ∉ geometricPlaces V i) :
    ∃ x, x ≠ 0 ∧ projectRelative (algebraBaseMap F (AtPlace F v)) i x = 0 := by
  have hk : LinearMap.ker (projectRelative (algebraBaseMap F (AtPlace F v)) i) ≠ ⊥ :=
    fun h => hn ((mem_geometricPlaces V i v).mpr
      ⟨hv, hf, (projectRelative_bijective_iff_ker_eq_bot _ i hs).mpr h⟩)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨x, hx0, LinearMap.mem_ker.mp hx⟩

end NumberField

end Langlands.Stabilization.Geometric
