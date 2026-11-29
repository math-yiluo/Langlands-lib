import Langlands.BaseChange.RegularElementaryTraceReduction
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! # Common compact open levels for the distinguished base change tests -/

noncomputable section

universe u v

namespace Langlands.BaseChange

open Langlands.Conductor Langlands.HarmonicAnalysis Langlands.Hecke.TestFunction
open Langlands.Unramified

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private local instance {p : ℕ} [Fact p.Prime] (D : PadicField p) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n D.Carrier) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace D.Carrier n

private local instance {p : ℕ} [Fact p.Prime] (D : PadicField p) (n : ℕ) :
    TotallyDisconnectedSpace (GeneralLinear n D.Carrier) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace D.Carrier n

/-- One compact open refinement of the first congruence subgroup fixes the
calibration test and all spherical tests on the given field. -/
theorem exists_calibration_spherical_level {p : ℕ} [Fact p.Prime] (D : PadicField.{u} p)
    (r : ℕ) (calibration : SchwartzBruhat (GeneralLinear (r + 1) D.Carrier)) :
    ∃ J : OpenSubgroup (GeneralLinear (r + 1) D.Carrier),
      IsCompact (J : Set (GeneralLinear (r + 1) D.Carrier)) ∧
      J.toSubgroup ≤ principalLevelSubgroup D.Carrier r 1 ∧
      calibration ∈ biInvariant J.toSubgroup J.toSubgroup ∧
      ∀ f : SphericalHeckeAlgebra D r,
        f.val ∈ biInvariant J.toSubgroup J.toSubgroup := by
  classical
  let U := principalLevelOpenSubgroup D.Carrier r 1
  obtain ⟨J, hJU, hJ, hFix⟩ := commonCompactOpenBiInvariance _ {calibration} U
  have hFirst : J.toSubgroup ≤ principalLevelSubgroup D.Carrier r 1 := hJU
  have hSphere : principalLevelSubgroup D.Carrier r 1 ≤ (sphericalOpenSubgroup D r).toSubgroup := by
    change principalLevelSubgroup D.Carrier r 1 ≤
      integralSubgroup (ValuativeRel.valuation D.Carrier).integer r
    rw [← principalLevelSubgroup_zero]
    exact principalLevelSubgroup_antitone D.Carrier r (Nat.zero_le 1)
  refine ⟨J, hJ, hFirst, hFix calibration (by simp), fun f => ?_⟩
  exact biInvariant_antitone (hFirst.trans hSphere) (hFirst.trans hSphere) f.property

/-- The two distinguished local groups have compact open levels that fix
all strict-weight elementary tests, all spherical tests, and the prescribed
calibration pair. -/
def BaseChangeTestLevelStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (l r : ℕ) (hσ : IsCyclicAlgebra σ l)
    (he : E.canonicalTopologicalData.ramificationIndex = F.canonicalTopologicalData.ramificationIndex)
    (calF : SchwartzBruhat (GeneralLinear (r + 1) F.Carrier))
    (calE : SchwartzBruhat (GeneralLinear (r + 1) E.Carrier)),
    ∃ (JF : OpenSubgroup (GeneralLinear (r + 1) F.Carrier))
      (JE : OpenSubgroup (GeneralLinear (r + 1) E.Carrier)),
      IsCompact (JF : Set (GeneralLinear (r + 1) F.Carrier)) ∧
      IsCompact (JE : Set (GeneralLinear (r + 1) E.Carrier)) ∧
      calF ∈ biInvariant JF.toSubgroup JF.toSubgroup ∧
      calE ∈ biInvariant JE.toSubgroup JE.toSubgroup ∧
      (∀ f : SphericalHeckeAlgebra F r, f.val ∈ biInvariant JF.toSubgroup JF.toSubgroup) ∧
      (∀ f : SphericalHeckeAlgebra E r, f.val ∈ biInvariant JE.toSubgroup JE.toSubgroup) ∧
      ∀ (ν : Fin (r + 1) → ℤ) (hν : StrictAnti ν),
        let tests := regularElementaryBaseChangeTests F E σ l hσ he ν hν
        tests.1 ∈ biInvariant JE.toSubgroup JE.toSubgroup ∧
        tests.2 ∈ biInvariant JF.toSubgroup JF.toSubgroup

theorem baseChangeTestLevel : BaseChangeTestLevelStatement.{u, v} := by
  intro p _ F E _ _ σ l r hσ he calF calE
  obtain ⟨JF, hJF, hFirstF, hCalF, hSphericalF⟩ := exists_calibration_spherical_level F r calF
  obtain ⟨JE, hJE, hFirstE, hCalE, hSphericalE⟩ := exists_calibration_spherical_level E r calE
  refine ⟨JF, JE, hJF, hJE, hCalF, hCalE, hSphericalF, hSphericalE, fun ν hν => ?_⟩
  obtain ⟨hUpper, hLower⟩ :=
    regularElementaryBaseChangeTests_mem_firstCongruence_biInvariant F E σ l r hσ he ν hν
  exact ⟨biInvariant_antitone hFirstE hFirstE hUpper, biInvariant_antitone hFirstF hFirstF hLower⟩

end Langlands.BaseChange
