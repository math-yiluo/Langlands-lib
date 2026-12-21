import Langlands.Stabilization.Singular.DualCentre
import Langlands.Stabilization.Elliptic.KottwitzBoundary
import Mathlib.RepresentationTheory.Subrepresentation

/-! # The elliptic Kottwitz group for a reductive centralizer -/

noncomputable section

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Galois GaloisCohomology ProfiniteCohomology
open Endoscopy.LocalDuality NumberField IsDedekindDomain Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))}
  (hI : IsConnectedReductive I) (hG : IsConnectedReductive G) (i : I ⟶ G)

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- The Galois module of characters of the dual centre. -/
abbrev centreAction := fundamentalGroupGalois F I K hI

theorem piMap_galois (σ : Γ) (x : fundamentalGroup F I K hI) :
    fundamentalGroupMap F K I G hI hG i (centreAction hI σ x) =
      centreAction hG σ (fundamentalGroupMap F K I G hI hG i x) :=
  (algebraicFundamentalGroupMap F K I G hI hG (chosenChoice F I hI)
    (chosenChoice F G hG) i).2.2.1 σ x

/-- Characters of the quotient of dual centres, in the integral fundamental group. -/
def relativeCharacters : Subrepresentation (centreAction hI) where
  toSubmodule := LinearMap.ker (fundamentalGroupMap F K I G hI hG i)
  apply_mem_toSubmodule σ x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [piMap_galois, hx, map_zero]

abbrev relativeAction := (relativeCharacters hI hG i).toRepresentation

/-- The quotient of the dual centres has no nonzero invariant cocharacters. -/
def IsElliptic : Prop :=
  ∀ l : (relativeCharacters hI hG i).toSubmodule →ₗ[ℤ] ℤ,
    (∀ σ x, l (relativeAction hI hG i σ x) = l x) → l = 0

/-- Restriction along the map of fundamental groups on fixed points. -/
def fixedInclusion : fixedDual (centreAction hG) →* fixedDual (centreAction hI) where
  toFun z := ⟨z.val.comp (fundamentalGroupMap F K I G hI hG i).toAddMonoidHom.toMultiplicative,
    fun σ x => by
      change z.val (ofAdd (fundamentalGroupMap F K I G hI hG i (centreAction hI σ x))) = _
      rw [piMap_galois]
      exact z.property σ _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Projection of complex points to the quotient of centres. -/
def project : (Multiplicative (fundamentalGroup F I K hI) →* ℂˣ) →*
    (Multiplicative (relativeCharacters hI hG i).toSubmodule →* ℂˣ) where
  toFun z := z.comp (relativeCharacters hI hG i).toSubmodule.subtype.toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Local lifting condition, also used with the trivial group for geometric lifting. -/
def liftableAt {Δ : Type} [Group Δ] (d : Δ →* Γ) :
    Subgroup (fixedDual (relativeAction hI hG i)) :=
  ((fixedDual ((centreAction hI).comp d)).map (project hI hG i)).comap
    (fixedDual (relativeAction hI hG i)).subtype

/-- Global fixed classes with lifts over the algebraic closure and every completion. -/
def kottwitzGroup : Subgroup (fixedDual (relativeAction hI hG i)) :=
  liftableAt hI hG i (1 : Unit →* Γ) ⊓
  (⨅ v : HeightOneSpectrum (𝓞 F), liftableAt hI hG i
    (decompositionMonoidHom (v.adicCompletion F) ((PlaceEmbeddings.standard F).finite v))) ⊓
  (⨅ w : {w : InfinitePlace F // w.IsReal}, liftableAt hI hG i
    (decompositionMonoidHom w.1.Completion ((PlaceEmbeddings.standard F).infinite w.1)))

/-- Every global fixed point projects to a class with all the required lifts. -/
def fixedProjection : fixedDual (centreAction hI) →* kottwitzGroup hI hG i where
  toFun z := ⟨⟨project hI hG i z.val, fun σ x => z.property σ x.val⟩, by
    have h (Δ : Type) [Group Δ] (d : Δ →* Γ) :
        (⟨project hI hG i z.val, fun σ x => z.property σ x.val⟩ :
          fixedDual (relativeAction hI hG i)) ∈ liftableAt hI hG i d :=
      ⟨z.val, fun σ x => z.property (d σ) x, rfl⟩
    exact ⟨⟨h _ _, Subgroup.mem_iInf.mpr fun _ => h _ _⟩, Subgroup.mem_iInf.mpr fun _ => h _ _⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The coboundary of a geometric lift represents the specified Hasse class. -/
def HasBoundary (κ : kottwitzGroup hI hG i) (c : DualCentreSha hG) : Prop :=
  ∃ (t : dualCentreRep hI) (z : cocycles (dualCentreRep hG) 1),
    project hI hG i (AddMonoidHom.toMultiplicativeLeft
      (t : fundamentalGroup F I K hI →ₗ[ℤ] Additive ℂˣ).toAddMonoidHom) = κ.val.val ∧
    (cohomologyπ (dualCentreRep hG) 1).hom z = c.val ∧
    ∀ σ : Γ, (dualCentreMap hI hG i).hom
      ((((cochains (dualCentreRep hG)).iCycles 1).hom z).1 (fun _ => σ)) =
      (dualCentreRep hI).ρ σ t - t

end Langlands.Stabilization.Singular
