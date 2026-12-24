import Langlands.Endoscopy.Rigid.Global.FiniteDecomposition
import Langlands.Endoscopy.Rigid.Global.TateComponents
import Langlands.GaloisCohomology.Global.BrauerSequence.Hasse
import Langlands.ClassFieldTheory.Global.FundamentalClassProof
import Langlands.ClassFieldTheory.Global.LocalClassExtension
import Langlands.ClassFieldTheory.Local.FundamentalConsequencesProof

/-! # The global and finite-place inputs to Tate's diagram

Arithmetic fundamental classes in the full idèle version of the diagram
in Kaletha, *Global rigid inner forms*, §3.1.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField IsDedekindDomain Galois GaloisCohomology ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open ClassFieldTheory.Local FundamentalClass
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u

/-- The global family for the arithmetic normalization of the Brauer invariants. -/
def tateFamily : ClassFamily.{u} :=
  (fundamentalClass_exists brauerInvariantFamily.{u} brauerInvariantFamily_spec).choose

theorem tateFamily_spec : Generates tateFamily.{u} ∧ Restriction tateFamily.{u} ∧
    Inflation tateFamily.{u} ∧ LocalCompatibility brauerInvariantFamily.{u} tateFamily.{u} :=
  (fundamentalClass_exists brauerInvariantFamily.{u} brauerInvariantFamily_spec).choose_spec

namespace Index

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

local notation "E" => i.field

attribute [local instance] relativeIdeleClassAction localIdeleAction localClassAction

/-- A normalized representative of the global component. -/
def tateGlobal : RelativeIdeleCocycle F E := ClassExtension.representative (tateFamily F E)

theorem tateGlobal_spec : i.tateGlobal.cohomologyClass = tateFamily F E :=
  ClassExtension.cohomologyClass_representative _

variable (v : HeightOneSpectrum (𝓞 F))

local notation "w" => Subtype.val (i.finiteAbove ι v)
local notation "Ew" => HeightOneSpectrum.adicCompletion E w
local notation "D" => Level.Quot (i.atPlace ι (Sum.inr v))
local notation "j" => IdeleGroup.ofAdicCompletion (𝓞 E) E w
local notation "ρ" => i.finiteDecomposition ι v

set_option synthInstance.maxHeartbeats 80000 in
theorem finite_entry_smul (d : D) (x : Ewˣ) :
    d • j x = j (ρ d • x : Ewˣ) := by
  change relativeIdeleAut F E (i.toGal ι (.inr v) d) (j x) = _
  rw [← i.finiteDecomposition_spec ι v d]
  exact relativeIdeleAut_decompositionHom_ofAdicCompletion v w (ρ d) x

/-- Put a normalized cocycle on the completed extension in its single idèle coordinate. -/
def finiteEntry (z : CompletionUnitCocycle v w) : i.LocalIdeleCocycle ι (.inr v) where
  toFun p := j (z (ρ p.1, ρ p.2))
  normalized := by simp only [map_one, z.normalized]
  cocycle d e f := by
    dsimp only
    rw [map_mul, map_mul, ← map_mul, z.cocycle, map_mul, ← finite_entry_smul]

theorem finiteEntry_congr {z z' : CompletionUnitCocycle v w}
    (h : z.cohomologyClass = z'.cohomologyClass) :
    (i.finiteEntry ι v z).cohomologyClass = (i.finiteEntry ι v z').cohomologyClass := by
  obtain ⟨b, hb⟩ := NormalizedTwoCocycle.exists_cochain_of_cohomologyClass_eq h
  refine NormalizedTwoCocycle.cohomologyClass_eq_of_cochain _ _ (fun d => j (b (ρ d))) ?_
  intro d e
  change j (z (ρ d, ρ e)) * j (b (ρ (d * e))) = j (b (ρ d)) * (d • j (b (ρ e))) *
    j (z' (ρ d, ρ e))
  rw [map_mul, ← map_mul, hb, map_mul, map_mul, ← finite_entry_smul]

local instance completedFinite : FiniteDimensional (padicField v).Carrier Ew :=
  FiniteExtension.local_finite v w

local instance completedGalois : IsGalois (padicField v).Carrier Ew :=
  isGalois_adicCompletion v w

local notation "invv" => InvariantFamily.relative (brauerInvariantFamily (residuePrime v))
  (padicField v) Ew

theorem fundamental_unique : HasUniqueFundamentalClass (padicField v).Carrier Ew invv :=
  (InvariantFamily.fundamentalClasses_of_relativeImages _
    (brauerInvariantFamily_spec.{u} (residuePrime v)).1.2.1 (padicField v) Ew).1

/-- A cocycle of invariant the reciprocal of the local degree. -/
def finiteFundamental : CompletionUnitCocycle v w :=
  CompletionClassExtension.representative v w (i.fundamental_unique ι v).exists.choose

theorem finiteFundamental_spec : IsFundamentalClass (padicField v).Carrier Ew invv
    (i.finiteFundamental ι v).cohomologyClass := by
  rw [finiteFundamental, CompletionClassExtension.cohomologyClass_representative]
  exact (i.fundamental_unique ι v).exists.choose_spec

/-- The finite component of Tate's second class at the chosen lift. -/
def tateFinite : i.LocalIdeleCocycle ι (.inr v) := i.finiteEntry ι v (i.finiteFundamental ι v)

theorem tateFinite_eq {z : CompletionUnitCocycle v w}
    (hz : IsFundamentalClass (padicField v).Carrier Ew invv z.cohomologyClass) :
    (i.finiteEntry ι v z).cohomologyClass = (i.tateFinite ι v).cohomologyClass :=
  i.finiteEntry_congr ι v ((i.fundamental_unique ι v).unique hz (i.finiteFundamental_spec ι v))

theorem tateFinite_compatible (hv : Sum.inr v ∈ i.places) :
    (restrictGlobal (ι := ι) (i := i) ⟨.inr v, hv⟩ i.tateGlobal).cohomologyClass =
      (projectLocal (ι := ι) (i := i) ⟨.inr v, hv⟩ (i.tateFinite ι v)).cohomologyClass := by
  obtain ⟨b, hb⟩ := tateFamily_spec.{u}.2.2.2 F E v w
    (i.finiteFundamental ι v).toCocycle₂ i.tateGlobal (i.finiteFundamental_spec ι v) i.tateGlobal_spec
  symm
  refine NormalizedTwoCocycle.cohomologyClass_eq_of_cochain _ _ (fun d => b (ρ d)) ?_
  intro d e
  have h := hb (ρ d) (ρ e)
  rw [finiteDecomposition_spec, finiteDecomposition_spec, ← map_mul] at h
  exact h

end Index

end Langlands.Endoscopy.Rigid.Global
