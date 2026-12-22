import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelOrbit
import Langlands.Stabilization.Geometric.OrbitalLift
import Langlands.GroupScheme.Rational.CharacterRestrictionProof

/-! # The height domains of the split pair and quarter-turn centralizer -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme.TorusExistence
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F]

theorem HasTrivialSplitCenter.characters {A : GroupScheme (Spec (CommRingCat.of F))}
    (hz : HasTrivialSplitCenter A) (hA : IsConnectedReductive A) :
    Subsingleton (rationalCharacters A) := by
  have hj := TrivialQuotient.splitComponent_of_trivial_central_cocharacters hA hz
  have hi := (characterRestriction F A hA (trivialTorus F) _ hj).1
  refine ⟨fun a b => hi ?_⟩
  apply Additive.toMul.injective
  exact TrivialQuotient.hom_ext _ _

variable [NumberField F] {G : GlobalKGroup F}

theorem domain_eq_top_of_trivial_split_center (Z : GlobalCentralTorus G)
    (hz : ∀ i, HasTrivialSplitCenter (G.component i).G)
    (S : Finset (Place F)) (j : G.Indices S) : Z.domain S j = ⊤ := by
  have hd (i : G.Index) : Z.componentDomain S i = ⊤ := by
    have := (hz i).characters (G.component i).reductive
    have hsub : Subsingleton (RealCharacterDual F (G.component i).G) := by
      change Subsingleton (rationalCharacters (G.component i).G →+ ℝ)
      exact ⟨fun a b => AddMonoidHom.ext fun χ => by rw [Subsingleton.elim χ 0, map_zero, map_zero]⟩
    apply top_unique
    intro x _
    change G.height S i x ∈ Z.heightImage i
    rw [Subsingleton.elim (G.height S i x) 1]
    exact (Z.heightImage i).one_mem
  have h (i : G.Index) (he : G.indices S i = j) :
      (he ▸ Z.componentDomain S i : Subgroup (G.ComponentPoints S j)) = ⊤ := by
    subst j
    exact hd i
  exact h _ (G.onto S j).choose_spec

theorem TrivialQuotient.pointsAt (S : Finset (Place F)) (j : G.Indices S)
    (a : G.ComponentPoints S j) : (TrivialQuotient.globalExtension G).pointsAt S j a = a := by
  funext v
  change rationalPoints.map (𝟙 ((G.localGroup v.val).component (j v)).G) (a v) = _
  rw [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]

namespace SL2Pair

attribute [local instance 2000] AtPlace.algebra

variable (hc : CentralizerStatement) (h : Hilbert90Statement.{0})
    (hr : RestrictedProductStatement.{0}) (S : Finset (Place ℚ))
    (hj : JordanStatement.{0}) (hS : essentialPlaces ℚ ⊆ S)

local notation "G₀" => globalGroup ℚ h hr
local notation "H₀" => modelGlobal hc h hr
local notation "Z₀" => TrivialQuotient.globalTorus (globalGroup ℚ h hr)
local notation "W₀" => TrivialQuotient.globalTorus (modelGlobal hc h hr)

theorem ambientDomain : (Z₀).domain S ((G₀).indices S ()) = ⊤ :=
  domain_eq_top_of_trivial_split_center (Z₀) (fun _ =>
    TrivialQuotient.trivial_central_cocharacters (simplyConnected ℚ).isSemisimple) _ _

theorem modelDomain : (W₀).domain S ((H₀).indices S ()) = ⊤ :=
  domain_eq_top_of_trivial_split_center (W₀) (fun _ => hc.2.2.2.2.1) _ _

/-- Inclusion of the centralizer on height-domain points. -/
def heightInclusion : (W₀).domain S ((H₀).indices S ()) →* (Z₀).domain S ((G₀).indices S ()) :=
  ((modelDescendant hc h hr S).inclusion.comp ((W₀).domain S ((H₀).indices S ())).subtype).codRestrict
    _ (by intro y; rw [ambientDomain]; exact Subgroup.mem_top _)

theorem heightInclusion_injective : Function.Injective (heightInclusion hc h hr S) := by
  intro a b hab
  exact Subtype.ext ((modelDescendant hc h hr S).inclusion_injective (congrArg Subtype.val hab))

/-- The lift of the semisimple part. -/
def rotationLift : (Z₀).domain S ((G₀).indices S ()) :=
  ⟨(G₀).rationalAt S () (c ℚ), by rw [ambientDomain]; exact Subgroup.mem_top _⟩

include hj in
theorem rotationLift_semisimple (v : S) :
    (((G₀).localGroup v.val).component ((G₀).indices S () v)).Semisimple
      ((rotationLift h hr S).val v) :=
  (gamma_jordan_local ℚ (AtPlace ℚ v.val) hj).1

theorem height_jordan :
    rotationLift h hr S * heightInclusion hc h hr S (modelOrbit hc h hr S hj hS).heightPoint =
      (quarterTurnOrbit h hr S hj hS).heightPoint := by
  apply Subtype.ext
  change (G₀).rationalAt S () (c ℚ) * (modelDescendant hc h hr S).inclusion
    ((H₀).rationalAt S () (modelOrbit hc h hr S hj hS).x) = (G₀).rationalAt S () (gamma ℚ)
  rw [modelOrbit_x]
  exact modelDescendant_jordan hc h hr S

end SL2Pair
end Langlands.Stabilization.Geometric.Descent
