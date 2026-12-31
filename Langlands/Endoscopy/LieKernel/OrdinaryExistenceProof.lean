import Langlands.Endoscopy.LieKernel.OrdinaryExistence
import Langlands.Endoscopy.LieKernel.OrdinaryPairingsProof
import Langlands.Endoscopy.LieKernel.ExistenceProof
import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof
import Langlands.Endoscopy.LieKernel.SelfDualCompatibility

/-! # Compatible kernels for ordinary endoscopic data from pairings and kernel existence -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

namespace OrdinaryExistenceProof

/-- Combine `ordinaryPairings` and `orbitMeasures` with kernel existence for each
of the three groups to obtain compatible kernels for ordinary endoscopy. -/
theorem ordinaryExistence_of_kernelExistence
    (hKer : KernelExistenceStatement.{u}) : OrdinaryExistenceStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ _ G S H _ _ _ _ _ _ hG hS hH C hC dg ds dh ψ
  obtain ⟨⟨B⟩, hB⟩ := ordinaryPairings G S H hG hS hH C hC
  obtain ⟨D, E, hInner, hImage⟩ := hB B
  obtain ⟨ndG, hmG⟩ := orbitMeasures G hG ψ B
  obtain ⟨ndS, hmS⟩ := orbitMeasures S hS ψ D
  obtain ⟨ndH, hmH⟩ := orbitMeasures H hH ψ E
  obtain ⟨mG, cG, eG⟩ := hmG dg
  obtain ⟨mS, cS, eS⟩ := hmS ds
  obtain ⟨mH, cH, eH⟩ := hmH dh
  obtain ⟨kG, hkG, -⟩ := hKer G hG ψ B dg mG cG
  obtain ⟨kS, hkS, -⟩ := hKer S hS ψ D ds mS cS
  obtain ⟨kH, hkH, -⟩ := hKer H hH ψ E dh mH cH
  let P : Kernel G ψ := ⟨B, dg, mG, kG⟩
  let R : Kernel S ψ := ⟨D, ds, mS, kS⟩
  let Q : Kernel H ψ := ⟨E, dh, mH, kH⟩
  have xG : ∀ x (hx : Regular G x), CartanExponential G x (P.dZ x) (P.measures x hx).dh :=
    fun x hx => (eG x hx).2
  have xS : ∀ z (hz : Regular S z), CartanExponential S z (R.dZ z) (R.measures z hz).dh :=
    fun z hz => (eS z hz).2
  have xH : ∀ y (hy : Regular H y), CartanExponential H y (Q.dZ y) (Q.measures y hy).dh :=
    fun y hy => (eH y hy).2
  refine ⟨P, R, Q, rfl, rfl, rfl, ⟨hkG, hkS, hkH, ?_, ?_⟩, xG, xS, xH⟩
  · intro x z X Z a h hXZ
    obtain ⟨e, hInd, hiso⟩ := hInner X Z a h hXZ
    exact ⟨e, hInd, SelfDualCompatibility.compatibleAt P R X.regular Z.regular
      (ndG x X.regular) (ndS z Z.regular) (xG x X.regular) (xS z Z.regular) e hiso⟩
  · intro y z Y
    obtain ⟨e, hInd, hiso⟩ := hImage Y
    exact ⟨e, hInd, SelfDualCompatibility.compatibleAt Q R Y.Y.regular Y.Z.regular
      (ndH y Y.Y.regular) (ndS z Y.Z.regular) (xH y Y.Y.regular) (xS z Y.Z.regular) e hiso⟩

end OrdinaryExistenceProof

/-- Choose compatible kernels for ordinary endoscopy with the prescribed group measures
and the self-dual measures in every regular Cartan exponential chart. -/
theorem ordinaryExistence : OrdinaryExistenceStatement.{u} :=
  OrdinaryExistenceProof.ordinaryExistence_of_kernelExistence kernelExistence

end Langlands.Endoscopy.LieKernel
