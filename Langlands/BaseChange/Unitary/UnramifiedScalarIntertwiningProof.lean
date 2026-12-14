import Langlands.BaseChange.Unitary.UnramifiedStabilizerGeneration
import Langlands.BaseChange.Unitary.UnramifiedNormalizedIntertwinerExistenceProof
import Langlands.BaseChange.Unitary.UnramifiedNormalizedIntertwinerProductProof
import Langlands.BaseChange.Unitary.UnramifiedCommutingAlgebraSpanProof
import Langlands.BaseChange.Unitary.UnramifiedRankOneScalarTestProof
import Langlands.BaseChange.Unitary.UnramifiedRelativeWeylReflectionsProof
import Langlands.BaseChange.Unitary.AdjointRelativeRootLatticeProof

/-! # Scalar intertwining for unitary unramified characters -/

noncomputable section

open Langlands.GroupScheme

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)

/-- A multipliable root is twice an integral functional on the coordinate lattice: the half
of the relative root, paired with cocharacters. -/
theorem RationalRootModel.exists_two_nsmul_eq_root {M : RationalBorelModel k B}
    (RR : RationalRootModel M R) (i : Fin R.count) (f : ℕ)
    (hf : R.kind i = .multipliable f) : ∃ a : T.Lattice →+ ℤ, 2 • a = R.root i := by
  obtain ⟨α, hα⟩ := RR.halfRoot_exists i f hf
  refine ⟨(latticePairing RR.split α).toAddMonoidHom.comp RR.lattice.symm.toAddMonoidHom,
    AddMonoidHom.ext fun τ => ?_⟩
  have h := RR.pairing i (RR.lattice.symm τ)
  rw [AddEquiv.apply_symm_apply] at h
  show 2 • latticePairing RR.split α (RR.lattice.symm τ) = R.root i τ
  rw [h, ← hα, map_nsmul, LinearMap.smul_apply]

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- Normalized self-intertwiners and generation of the stabilizer in the adjoint case. -/
theorem unramifiedUnitaryScalarIntertwining (M : RationalBorelModel k B)
    (RR : RationalRootModel M R) :
    UnramifiedUnitaryScalarIntertwining R M RR := by
  classical
  intro χ hχ
  have hE := unramifiedNormalizedSelfIntertwinerExistence R M RR
  have hP := unramifiedNormalizedSelfIntertwinerProduct R M RR
  have hS := unramifiedUnitaryCommutingAlgebraSpan R M RR
  have hT := unramifiedRankOneScalarTest R M RR
  have hhalf := RR.exists_two_nsmul_eq_root
  let A : B.W → Endomorphism χ := fun w =>
    if h : w ∈ χ.stabilizer then (hE χ hχ w h).choose else 0
  have hspec : ∀ w ∈ χ.stabilizer, IsNormalizedSelfIntertwiner R χ w (A w) ∧
      ∀ f, B.IsStandardSphericalVector χ f → A w f = f := by
    intro w h
    have hA : A w = (hE χ hχ w h).choose := dite_eq_left h
    rw [hA]
    exact (hE χ hχ w h).choose_spec
  refine ⟨⟨A, hspec, hS χ hχ A fun w h => (hspec w h).1, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw v hv
    have hwv : w * v ∈ χ.stabilizer := (stabilizerSubgroup R χ).mul_mem hw hv
    exact hP χ hχ w hw v hv (A w) (A v) (A (w * v)) (hspec w hw).1 (hspec v hv).1
      (hspec _ hwv).1
  · rintro _ ⟨i, rfl, hi⟩
    exact reflection_mem_stabilizer R χ hhalf i hi
  · intro i hi
    exact hT χ hχ i hi _ (hspec _ hi).1
  · intro hadj
    obtain ⟨hinj, hgen, hkind⟩ := unramifiedRelativeWeylReflections R M RR
    exact R.stabilizer_eq_closure_scalarReflections hinj hgen hkind hhalf
      (adjointRelativeRootLattice R M RR hadj) χ hχ

end Langlands.BaseChange.Unitary.PrincipalSeries
