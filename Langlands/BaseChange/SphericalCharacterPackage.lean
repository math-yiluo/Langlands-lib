import Langlands.BaseChange.SphericalDistributionTrace
import Langlands.BaseChange.UnramifiedBaseChangeAdjoint
import Langlands.BaseChange.ExternalSphericalTraceWeights
import Langlands.Representation.Unitary.IntegratedHeckeScalarControl

/-!
# The spherical character of an unramified representation

For an irreducible admissible representation of `GL_{r+1}` of a p-adic field with spherical
Hecke spectrum `s`, `SphericalCharacterPackageStatement` gives the character of the spherical
Hecke algebra through which that algebra acts on the spherical vectors: it is the Satake
character at `s`, the operator of a spherical function is its character value times the
operator of the unit of the spherical Hecke algebra, so every twisted trace of a spherical
function is its character value times the twisted trace of the unit, and for a unitarizable
representation the character is bounded by the `L¹` norm and sends adjoints to complex
conjugates. `sphericalCharacterPackage` proves it. See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace Langlands.BaseChange

open Correspondence HarmonicAnalysis Unramified

universe u v

/-- If the operator of a test function `t` is `c` times the operator of a test function `u`,
then every twisted trace of `t` is `c` times the twisted trace of `u`. -/
theorem twistedDistribution_eq_mul_of_integratedAction_eq_smul
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (T : Module.End ℂ V)
    (t u : SchwartzBruhat G) (c : ℂ)
    (h : Hecke.integratedAction μ ρ hρ.1 t = c • Hecke.integratedAction μ ρ hρ.1 u) :
    twistedDistribution μ ρ hρ T t = c * twistedDistribution μ ρ hρ T u := by
  rw [← smul_eq_mul, ← LinearMap.smul_apply, ← twistedDistribution_smul,
    twistedDistribution_apply, twistedDistribution_apply]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  change (Hecke.integratedAction μ ρ hρ.1 t).comp T =
    (Hecke.integratedAction μ ρ hρ.1 u).comp (c • T)
  rw [h, LinearMap.smul_comp, LinearMap.comp_smul]

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace F.Carrier n

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) (n : ℕ) :
    TotallyDisconnectedSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier n

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField p) (r : ℕ) :
    Measure.IsInvInvariant (sphericalHaar F r) :=
  sphericalHaar_isInvInvariant F r

set_option backward.isDefEq.respectTransparency false

/-- **The spherical character of an unramified representation.** Let `F` be a p-adic field,
`A` an irreducible admissible representation of `GL_{r+1}(F)` and `s` a family of `r + 1`
nonzero complex numbers such that `A` has spherical Hecke spectrum `s`: its space of vectors
fixed by `GL_{r+1}(𝒪_F)` is nonzero and the standard Hecke operators act on it by the scalars
`standardHeckeScalar F s i`. Let `μ = sphericalHaar F r` be the Haar measure giving
`GL_{r+1}(𝒪_F)` mass one. Then there is a character `χ` of the spherical Hecke algebra such
that:

* `χ` is the Satake character at `s` (`IsSatakeCharacter`);
* for every spherical function `h`, the operator `A(h) = ∫ h(g) A(g) dμ(g)` is `χ h` times
  the operator of the unit of the spherical Hecke algebra;
* for every endomorphism `T` of the space of `A` and every spherical function `h`, the
  twisted trace `tr(A(h) ∘ T)` for `μ` is `χ h` times the twisted trace of the unit of the
  spherical Hecke algebra;
* if `A` is unitarizable, then `‖χ h‖ ≤ ∫ ‖h g‖ dμ(g)` and `χ (star h)` is the complex
  conjugate of `χ h` for every spherical function `h`, where `star h (g)` is the conjugate
  of `h (g⁻¹)`. -/
def SphericalCharacterPackageStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (r : ℕ)
    (A : AutomorphicObject.{u, v} F r.succPNat) (s : Eigenvalues (r + 1)),
    HasSphericalHeckeSpectrum F A s →
    ∃ χ : SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ,
      IsSatakeCharacter F r s χ ∧
      (∀ h : SphericalHeckeAlgebra F r,
        Hecke.integratedAction (sphericalHaar F r) A.obj.representation A.obj.isSmooth h.val =
          χ h • Hecke.integratedAction (sphericalHaar F r) A.obj.representation A.obj.isSmooth
            (1 : SphericalHeckeAlgebra F r).val) ∧
      (∀ (T : Module.End ℂ A.obj) (h : SphericalHeckeAlgebra F r),
        twistedDistribution (sphericalHaar F r) A.obj.representation A.property.2 T h.val =
          χ h * twistedDistribution (sphericalHaar F r) A.obj.representation A.property.2 T
            (1 : SphericalHeckeAlgebra F r).val) ∧
      (IsUnitarizable A.obj.representation →
        (∀ h : SphericalHeckeAlgebra F r, ‖χ h‖ ≤ ∫ g, ‖h g‖ ∂(sphericalHaar F r)) ∧
        ∀ h : SphericalHeckeAlgebra F r, χ (star h) = conj (χ h))

/-- The spherical Hecke algebra acts on the spherical line by scalars; the integrated
operator of a spherical function is that scalar times the projection on the line, and a
spherical vector is an eigenvector to which the unitary scalar bounds apply. -/
theorem sphericalCharacterPackage : SphericalCharacterPackageStatement.{u, v} := by
  intro p _ F r A s hA
  obtain ⟨χ, hχ, hact⟩ := exists_isSatakeCharacter_of_hasSphericalHeckeSpectrum hA
  have hscalar (h : SphericalHeckeAlgebra F r)
      (x : fixedVectors A.obj.representation (sphericalSubgroup F r)) :
      Hecke.cornerAction (sphericalHaar F r) A.obj.representation A.obj.isSmooth
        (sphericalOpenSubgroup F r) (sphericalOpenSubgroup_isCompact F r) h x = χ h • x := by
    have h1 := LinearMap.congr_fun (hact h) x
    rw [Module.algebraMap_end_apply] at h1
    exact h1
  have hop (h : SphericalHeckeAlgebra F r) :
      Hecke.integratedAction (sphericalHaar F r) A.obj.representation A.obj.isSmooth h.val =
        χ h • Hecke.integratedAction (sphericalHaar F r) A.obj.representation A.obj.isSmooth
          (1 : SphericalHeckeAlgebra F r).val :=
    Hecke.integratedAction_corner_eq_smul_unit (sphericalHaar F r)
      A.obj.representation A.obj.isSmooth (sphericalOpenSubgroup F r)
      (sphericalOpenSubgroup_isCompact F r) h (χ h) (hscalar h)
  refine ⟨χ, hχ, hop, fun T h => ?_, ?_⟩
  · exact twistedDistribution_eq_mul_of_integratedAction_eq_smul (sphericalHaar F r)
      A.obj.representation A.property.2 T h.val (1 : SphericalHeckeAlgebra F r).val (χ h) (hop h)
  · rintro ⟨b⟩
    obtain ⟨x, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.1
    have hval (h : SphericalHeckeAlgebra F r) :
        Hecke.integratedAction (sphericalHaar F r) A.obj.representation A.obj.isSmooth
          (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra _ _ _ h) x = χ h • x :=
      congrArg Subtype.val (hscalar h ⟨x, hx.1⟩)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (integratedHeckeScalarControl (sphericalHaar F r) A.obj.isSmooth b
        (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra _ _ _ h) hx.2 (hval h)).1
    · exact (integratedHeckeScalarControl (sphericalHaar F r) A.obj.isSmooth b
        (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra _ _ _ h) hx.2 (hval h)).2 (hval (star h))

end Langlands.BaseChange
