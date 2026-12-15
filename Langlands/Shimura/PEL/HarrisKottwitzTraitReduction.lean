import Langlands.Shimura.PEL.HarrisKottwitzCMResidueEmbedding
import Langlands.Shimura.PEL.HarrisKottwitzTraitFixedPointHom
import Langlands.Shimura.PEL.HarrisKottwitzLefschetzResidueFields
import Langlands.Shimura.Unitary.KottwitzGeometricDescent
import Langlands.AbelianScheme.CMType.Padic

/-! # Comparing the geometric residue maps at the Harris place -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open IsDedekindDomain IsLocalRing NumberField
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.LocalGalois
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open KottwitzLocal KottwitzUnramified
open private isAlgClosure_over_field_of_finite_base from Langlands.Shimura.PEL.HarrisKottwitzLefschetzResidueFields
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    (v : FinitePlacesAbove K (rationalPrimePlace p))
local notation "O" => CMIntegralTraitRing v.1
local notation "κ" => LocalResidueClosure v.1
local notation "G" => ResidueField (geometricIntegers p)

/-- The composite prime-local structure map of the geometric residue point. -/
def traitReduction : PrimeLocalRingOfIntegers K p →+* κ :=
  ((localGeometricResidueMap v.1).comp (residue O)).comp (primeLocalToTrait v)

theorem traitReduction_spec : (traitGeometricBase v).obj.hom =
    Spec.map (CommRingCat.ofHom (traitReduction v)) := by
  unfold traitGeometricBase traitToPrimeLocal
  dsimp only [Over.mk_hom]
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

theorem traitReduction_zero (x : 𝓞 K) :
    traitReduction v (algebraMap (𝓞 K) _ x) = 0 ↔ x ∈ v.1.asIdeal := by
  rw [traitReduction, RingHom.comp_apply, primeLocalToTrait, IsLocalization.lift_eq,
    RingHom.comp_apply, map_eq_zero_iff _ (localGeometricResidueMap v.1).injective,
    residue_eq_zero_iff]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff O v.1.asIdeal x

private theorem geometricResidue_lift {F : Type} [Field F] {k : Type} [Field k] [IsAlgClosed k]
    (i : F →+* G) (j : F →+* k) : ∃ r : G →+* k, ∀ x, r (i x) = j x := by
  let T := extensionIntegers ℚ_[p] (PadicAlgCl p)
  let e : G ≃+* ResidueField T := ResidueField.mapEquiv (RingEquiv.subringCongr
    (show geometricIntegers p = T.toSubring by
      ext x
      change x ∈ geometricIntegers p ↔ spectralNorm ℚ_[p] (PadicAlgCl p) x ≤ 1
      rw [mem_geometricIntegers_iff_norm_le_one, PadicAlgCl.spectralNorm_eq]))
  let e₀ := (ResidueField.mapEquiv (AbelianScheme.CM.padicIntegers p)).trans PadicInt.residueField
  let : Finite (ResidueField (baseIntegers ℚ_[p])) := Finite.of_equiv _ e₀.symm.toEquiv
  let : IsAlgClosure (ResidueField (baseIntegers ℚ_[p])) (ResidueField T) :=
    residueExtension_isAlgClosure ℚ_[p] (PadicAlgCl p)
  let : Algebra F (ResidueField T) := (e.toRingHom.comp i).toAlgebra
  let : Algebra F k := j.toAlgebra
  let : IsAlgClosure F (ResidueField T) := isAlgClosure_over_field_of_finite_base F
    (ResidueField (baseIntegers ℚ_[p])) (ResidueField T)
  let a := (IsAlgClosed.lift : ResidueField T →ₐ[F] k)
  exact ⟨a.toRingHom.comp e.toRingHom, a.commutes⟩

/-- The prescribed CM reduction extends to a map of geometric residue fields. -/
theorem exists_traitReduction (θ : ℂ →+* PadicAlgCl p) (i : K →+* ℂ)
    (hv : v = harrisPlace p θ i) :
    ∃ r : G →+* κ, ∀ x : 𝓞 K,
      traitReduction v (algebraMap (𝓞 K) _ x) = r (cmResidueEmbedding θ i x) := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed (ResidueField O)
  let := v.1.isMaximal
  let : Field (𝓞 K ⧸ v.1.asIdeal) := Ideal.Quotient.field _
  let f := Ideal.Quotient.lift v.1.asIdeal (cmResidueEmbedding θ i)
    (fun x hx => (cmResidueEmbedding_eq_zero θ i x).mpr (hv ▸ hx))
  let g := Ideal.Quotient.lift v.1.asIdeal ((traitReduction v).comp (algebraMap (𝓞 K) _))
    (fun x hx => (traitReduction_zero v x).mpr hx)
  obtain ⟨r, hr⟩ := geometricResidue_lift (F := 𝓞 K ⧸ v.1.asIdeal) (k := κ) (p := p) f g
  exact ⟨r, fun x => (hr (Ideal.Quotient.mk _ x)).symm⟩

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
