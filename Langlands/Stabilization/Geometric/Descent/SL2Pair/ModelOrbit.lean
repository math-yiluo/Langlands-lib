import Langlands.Stabilization.Geometric.Descent.SL2Pair.ModelGlobal
import Langlands.Stabilization.Geometric.Descent.SL2Pair.ShearDescent
import Langlands.Stabilization.Geometric.CoefficientFamilies

/-! # The shear term for the global model of the quarter-turn centralizer -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

set_option backward.isDefEq.respectTransparency false

attribute [local instance 2000] AtPlace.algebra

variable (hc : CentralizerStatement) (h : Hilbert90Statement.{0})
    (hr : RestrictedProductStatement.{0}) (S : Finset (Place ℚ))
    (hj : JordanStatement.{0}) (hS : essentialPlaces ℚ ⊆ S)

local notation "G₀" => globalGroup ℚ h hr
local notation "H₀" => modelGlobal hc h hr
local notation "e₀" => modelGlobalIso hc h hr
local notation "h∞" => (fun w => hS (infinite_mem_essentialPlaces ℚ w))

theorem modelEmbedding_eq : shearEmbedding (e₀) = modelι ℚ := by
  change 𝟙 _ ≫ modelι ℚ = _
  exact Category.id_comp _

theorem modelEmbedding_represents :
    (SubgroupFunctor.range (descendantι (component ℚ).reductive (c ℚ) (𝟙 _))).IsRepresentedBy
      (shearEmbedding (e₀)) :=
  TrivialQuotient.represents_descendant (G := G₀) (H := H₀) (i := ()) (j := ())
    (c ℚ) (shearEmbedding_represents (e₀) hc)

/-- Local descendant with source the global model and target the split pair. -/
def modelDescendant : LocalDescendant (TrivialQuotient.globalExtension (G₀))
    (j := (G₀).indices S ()) ((G₀).rationalAt S () (c ℚ)) ((H₀).indices S ()) :=
  shearDescendant (e₀) h hr S hc

theorem modelDescendant_map (v : S) :
    rationalPoints.map ((modelDescendant hc h hr S).map v) = modelLocalMap hc v.val := by
  exact congrArg (fun f : model ℚ ⟶ group ℚ => rationalPoints.map
    ((modelLocalization hc (AtPlace ℚ v.val)).mapHom
      (componentLocalization ℚ (AtPlace ℚ v.val)) f)) (modelEmbedding_eq hc h hr)

/-- The rational shear, viewed in the actual global centralizer. -/
def modelOrbit : RationalOrbit (TrivialQuotient.globalCharacter (H₀)) S :=
  shearOrbit ℚ h hr S hj h∞ (e₀)

theorem modelOrbit_x : (modelOrbit hc h hr S hj hS).x = modelShear ℚ := by
  unfold modelOrbit
  rw [shearOrbit_x]
  change rationalPoints.map (𝟙 (model ℚ)) (modelShear ℚ) = _
  rw [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]

theorem modelDescendant_inclusion :
    (modelDescendant hc h hr S).inclusion ((H₀).rationalAt S () (modelShear ℚ)) =
      (G₀).rationalAt S () (u ℚ) := by
  unfold modelDescendant shearDescendant
  rw [TrivialQuotient.inclusion_rationalAt, modelEmbedding_eq]
  exact congrArg ((G₀).rationalAt S ()) (modelι_shear ℚ)

theorem modelDescendant_jordan :
    (G₀).rationalAt S () (c ℚ) * (modelDescendant hc h hr S).inclusion
      ((H₀).rationalAt S () (modelShear ℚ)) = (G₀).rationalAt S () (gamma ℚ) := by
  rw [modelDescendant_inclusion, ← map_mul]
  apply congrArg ((G₀).rationalAt S ())
  apply (coordinates ℚ).injective
  simp [c, u, gamma]

variable {T : GeometricTests (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S}
    (D : DistributionBasis (TrivialQuotient.globalCharacter (modelGlobal hc h hr)) S T)

/-- The basis label for the shear on the centralizer model. -/
def modelIndex : D.Γ := D.orbital (modelOrbit hc h hr S hj hS).orbitalClass

theorem modelIndex_admissible : D.admissibleΓ (modelIndex hc h hr S hj hS D) :=
  shearIndex_admissible ℚ h hr S hj h∞ (e₀) D

theorem modelIndex_mem_ΓellUnip : modelIndex hc h hr S hj hS D ∈ D.ΓellUnip :=
  shearIndex_mem_ΓellUnip h hr S hj h∞ (e₀) D hc

variable (ha : ConjugationCompatible ((modelDescendant hc h hr S).testValues T)
      (D.invariantUnipAt ((modelGlobal hc h hr).indices S ()))) (C : CoefficientFamilies D)

theorem modelTerm_aEndEll :
    shearTerm (e₀) h hr S hj h∞ hc D ha C.aEndEll = C.aEndEll (modelIndex hc h hr S hj hS D) :=
  shearTerm_eq (e₀) h hr S hj h∞ hc D ha C.aEndEll

theorem modelTerm_aEll :
    shearTerm (e₀) h hr S hj h∞ hc D ha C.aEll = C.aEll (modelIndex hc h hr S hj hS D) :=
  shearTerm_eq (e₀) h hr S hj h∞ hc D ha C.aEll

end Langlands.Stabilization.Geometric.Descent.SL2Pair
