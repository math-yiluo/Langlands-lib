import Langlands.BaseChange.InducedKappaStableMultiplicityOneStatement
import Langlands.BaseChange.InducedKappaTwistedTraceDecompositionReduction
import Langlands.BaseChange.CyclicInductionInducedIntertwiner
import Langlands.AllFieldBZ.Representation.Derivative.DetectedTwistStableConstituent

/-!
# Reduction of the `κ`-stable multiplicity-one constituent to irreducibility of highest derivatives

`InducedKappaStableMultiplicityOneFromHighestDerivativeIrreducibilityStatement` states that the
irreducibility of highest derivatives over every nonarchimedean local field
(`GeneralLinearHighestDerivativeIrreducibility`, the first assertion of Zelevinsky 1980,
Theorem 8.1) implies `InducedKappaStableMultiplicityOneStatement`, and
`inducedKappaStableMultiplicityOneFromHighestDerivativeIrreducibility` proves it. The constituent
`ρ₀` is the one detected by the exact functor of a tower of highest derivatives; the induced
operator of the `κ`-intertwiners of the blocks identifies the product with its twist by
`κ ∘ det`, and the uniqueness of the detected constituent gives a `κ`-intertwiner of `ρ₀`. See
the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear SmoothRep.IrreducibleGrothendieckProof CategoryTheory
open Langlands.AllFieldBZ.Derivative.CharacterTwist

universe u uV

/-- If highest positive derivatives of irreducible representations of `GL_N` over every
nonarchimedean local field are irreducible, then `InducedKappaStableMultiplicityOneStatement`
holds. -/
def InducedKappaStableMultiplicityOneFromHighestDerivativeIrreducibilityStatement : Prop :=
  (∀ (F : AllFieldBZ.LocalFieldPackage.{u}) (T : F.TopologicalData),
    AllFieldBZ.Derivative.GeneralLinearHighestDerivativeIrreducibility.{u, uV} F T) →
  InducedKappaStableMultiplicityOneStatement.{u, uV}

/-- The field `F` as a package. -/
private abbrev pkg (F : Type u) [Field F] : AllFieldBZ.LocalFieldPackage.{u} :=
  AllFieldBZ.LocalFieldPackage.ofField F

/-- The supplied local-field structures of `F`, as local-field data of its package. -/
private abbrev data (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : (pkg F).TopologicalData :=
  LocalFieldData.ofInstances F

/-- The kernel of a continuous `Circle`-valued character of `Fˣ` is open. -/
private theorem isOpen_ker_circleCharacter {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (κ : Fˣ →* Circle)
    (hκ : Continuous κ) :
    IsOpen (((Circle.toUnits.comp κ : Fˣ →* ℂˣ).ker : Subgroup Fˣ) : Set Fˣ) := by
  convert (isLocallyConstant_circleCharacter κ hκ).isOpen_fiber (1 : ℂ) using 1
  ext z
  change (Circle.toUnits.comp κ) z = 1 ↔ ((Circle.toUnits.comp κ z : ℂˣ) : ℂ) = 1
  exact Units.val_eq_one.symm

/-- Irreducibility of highest derivatives implies the existence of a `κ`-stable constituent of
multiplicity one in a normalized product of `κ`-stable irreducible representations. -/
theorem inducedKappaStableMultiplicityOneFromHighestDerivativeIrreducibility :
    InducedKappaStableMultiplicityOneFromHighestDerivativeIrreducibilityStatement.{u, uV} := by
  intro hI F _ _ _ _ n hn B κ hκ π hirr _ hA
  let _ : TopologicalSpace (pkg F).Carrier := (data F).topology
  choose A hA' using hA
  obtain ⟨D, hD, hmult, hstable⟩ :=
    AllFieldBZ.Derivative.exists_twistStable_constituent (data F) (hI (pkg F) (data F)) hn B π
      hirr
  -- `κ` as a smooth character of `Fˣ`, and `κ ∘ det`.
  let η : Induction.SmoothCharacter ℂ (pkg F).Carrierˣ :=
    ⟨Circle.toUnits.comp κ, isOpen_ker_circleCharacter κ hκ⟩
  let χ := determinantCharacter (data F) η n
  let hχ := isOpen_ker_determinantCharacter (data F) η n
  -- The induced operator identifies the product with its twist by `κ ∘ det`.
  let P : SmoothRep.{0, u, max u uV} ℂ (GeneralLinear n F) :=
    ((LocalFieldData.ofInstances F).normalizedProductInductionFunctor B).obj π
  let Top : Module.End ℂ P :=
    inducedKappaIntertwiner B κ hκ (fun a => (π a).representation) A hA'
  have hTop : Function.Bijective Top :=
    inducedKappaIntertwiner_bijective B κ hκ (fun a => (π a).representation) A hA' hirr
  let eTop : P ≃ₗ[ℂ] P := LinearEquiv.ofBijective Top hTop
  let eP : (Langlands.twist χ P.representation).Equiv P.representation :=
    Representation.Equiv.mk eTop fun g => LinearMap.ext fun v => by
      have h := LinearMap.congr_fun
        (inducedKappaIntertwiner_comp B κ hκ (fun a => (π a).representation) A hA' g) v
      change Top (((χ g : ℂˣ) : ℂ) • P.representation g v) = P.representation g (Top v)
      rw [map_smul]
      exact h.symm
  obtain ⟨f⟩ := hstable η ⟨SmoothRep.mkIso eP⟩
  refine ⟨D, f.toLinearMap, hD, ⟨fun h0 => ?_, fun g => LinearMap.ext fun v => ?_⟩,
    fun hfin => ?_⟩
  · have : Nontrivial D :=
      Langlands.Derivative.OrderedCuspidalProductNondegeneracy.nontrivial_of_isIrreducible
        D.representation hD
    obtain ⟨x, hx⟩ := exists_ne (0 : D)
    exact hx ((LinearEquiv.map_eq_zero_iff f.toLinearEquiv).mp (LinearMap.congr_fun h0 x))
  · change D.representation g (f.toLinearMap v) =
      ((κ (determinant g) : Circle) : ℂ) • f.toLinearMap (D.representation g v)
    have h : f.toLinearMap (((χ g : ℂˣ) : ℂ) • D.representation g v) =
        D.representation g (f.toLinearMap v) :=
      LinearMap.congr_fun (f.isIntertwining' g) v
    rw [← h]
    exact LinearMap.map_smul _ _ _
  · exact HasJordanHolderMultiplicity.unique (compositionMultiplicity_witness ⟨P, hfin⟩ D) hmult

end Langlands.BaseChange
