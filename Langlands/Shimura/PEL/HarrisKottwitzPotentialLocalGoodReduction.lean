import Langlands.AbelianScheme.FiniteDvrExtensionSpectralIntegers
import Langlands.Global.CompletionResidueAdic
import Langlands.Shimura.PEL.HarrisKottwitzLocalPointWeight
import Langlands.Shimura.PEL.HarrisTaylorCMDivisionPotentialReduction

/-! # Potential good reduction at finite descents of Harris points -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.LocalGalois
open Langlands.Cohomology.EtaleSmoothProperInertia
open scoped Valued

set_option autoImplicit false

namespace Langlands.Global.CompletionResidue

universe u

instance normIntegers_isDiscreteValuationRing {F : Type u} [Field F] [NumberField F]
    (v : FinitePlace F) : IsDiscreteValuationRing (baseIntegers (FiniteCompletion F v)) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (normIntegersEquivAdic F v).symm

end Langlands.Global.CompletionResidue

namespace Langlands.Shimura.PEL.HarrisKottwitz

variable {F : Type} [Field F] [NumberField F] (v : Global.FinitePlace F)

local notation "Kv" => Global.FiniteCompletion F v
local notation "Ω" => AlgebraicClosure Kv
local notation "O" => v.valuationSubringAtPrime F
local notation "OΩ" => localClosureIntegers v

/-- The place localization embeds into the spectral integers of an algebraic
extension of the completion. -/
def valuationSubringToSpectralIntegers {M : Type} [Field M] [Algebra Kv M]
    [Algebra.IsAlgebraic Kv M] :
    O →+* extensionIntegers Kv M :=
  ((algebraMap Kv M).comp ((FinitePlace.embedding v).comp (O).subtype)).codRestrict _ fun x => by
    change spectralNorm Kv M (algebraMap Kv M (FinitePlace.embedding v (x : F))) ≤ 1
    rw [spectralNorm_extends]
    exact norm_embedding_le_one_of_mem_valuationSubringAtPrime v x

/-- Potential good reduction of a finite descent of a geometric point gives a
finite local good model with the prescribed embedding into the local closure. -/
theorem hasFiniteLocalGoodReduction_of_potentialGoodReduction
    {S : Scheme.{0}} {s : Spec (.of Ω) ⟶ S} (B : AbelianScheme S)
    {L : Type} [Field L] [Algebra Kv L] [FiniteDimensional Kv L]
    (i : L →ₐ[Kv] Ω) (f : Spec (.of L) ⟶ S)
    (hf : Spec.map (CommRingCat.ofHom i.toRingHom) ≫ f = s)
    (hgood : HasPotentialGoodReduction (V := extensionIntegers Kv L) ((baseChange f).obj B)) :
    HasFiniteLocalGoodReduction v s B := by
  obtain ⟨E, G, ⟨hG⟩⟩ := hgood
  let M := E.fractionField
  let : Algebra Kv M := ((algebraMap L M).comp (algebraMap Kv L)).toAlgebra
  let : IsScalarTower Kv L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module.Finite L M := E.finite
  let : Module.Finite Kv M := Module.Finite.trans L M
  obtain ⟨iM, hiM⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := M) i
  have hi : iM.toRingHom.comp (algebraMap L M) = i.toRingHom :=
    RingHom.ext fun x => DFunLike.congr_fun hiM x
  let e := E.spectralIntegersEquiv
  let r : E.ring →+* OΩ := (extensionIntegersMap iM).comp e.toRingHom
  have hr : IsLocalHom r := by
    have : IsLocalHom e := isLocalHom_equiv e
    have : IsLocalHom e.toRingHom := ⟨fun x hx => (isUnit_map_iff e x).mp hx⟩
    exact RingHom.isLocalHom_comp (extensionIntegersMap iM) e.toRingHom
  let oR : O →+* E.ring := e.symm.toRingHom.comp (valuationSubringToSpectralIntegers (M := M) v)
  let : Algebra O E.ring := oR.toAlgebra
  have hcomp : r.comp (algebraMap O E.ring) = valuationSubringToLocalClosureIntegers v := by
    ext x
    change (extensionIntegersMap iM (e (e.symm (valuationSubringToSpectralIntegers v x))) : Ω) =
      algebraMap Kv Ω (FinitePlace.embedding v (x : F))
    rw [e.apply_symm_apply, extensionIntegersMap_coe]
    exact iM.commutes _
  have : IsLocalHom (r.comp (algebraMap O E.ring)) :=
    hcomp ▸ inferInstanceAs (IsLocalHom (valuationSubringToLocalClosureIntegers v))
  have ho : IsLocalHom (algebraMap O E.ring) := isLocalHom_of_comp _ r
  have hfin : Finite (ResidueField (extensionIntegers Kv M)) :=
    ResidueField.finite_of_finite (Global.CompletionResidue.finite_residueField F v)
  let : Finite (ResidueField E.ring) :=
    Finite.of_equiv _ (ResidueField.mapEquiv e).toEquiv.symm
  let fM := Spec.algebraMap L M ≫ f
  refine ⟨M, inferInstance, inferInstance, inferInstance, iM, fM, ?_,
    E.ring, inferInstance, inferInstance, inferInstance, inferInstance, ho, r, hr,
    Fintype.ofFinite _, ?_, hcomp, G, ?_⟩
  · change Spec.map (CommRingCat.ofHom iM.toRingHom) ≫ (Spec.map
        (CommRingCat.ofHom (algebraMap L M)) ≫ f) = s
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hi, hf]
  · ext x
    change (extensionIntegersMap iM (e x) : Ω) = iM (algebraMap E.ring M x)
    rw [extensionIntegersMap_coe, FiniteDvrExtension.spectralIntegersEquiv_coe]
  · exact ⟨baseChangeCompIso f (Spec.algebraMap L M) B ≪≫ hG⟩

end Langlands.Shimura.PEL.HarrisKottwitz
