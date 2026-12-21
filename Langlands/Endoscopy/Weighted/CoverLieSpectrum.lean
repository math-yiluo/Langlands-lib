import Langlands.Endoscopy.Weighted.CoverLieWeights
import Langlands.Endoscopy.Weighted.LocalExponential.LieSpectrum
import Langlands.Endoscopy.Weighted.LocalExponential.TorusBaseChange
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Lie.TorusRegularElement
import Langlands.GroupScheme.Lie.AdjointDifferentialBaseChange
import Langlands.GroupScheme.Lie.AffineBracketAdjoint

/-! # Spectral bounds for the derived covering group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix TensorProduct

namespace Langlands.Endoscopy.Weighted.RationalLie.CoverDifferential

open GroupScheme GroupScheme.Lie LocalExp Langlands.LinearAlgebra

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

section Jordan

variable {E : Type*} [Field E] {n : ℕ}

private theorem root_add_nilpotent {A B : Matrix (Fin n) (Fin n) E}
    (hn : IsNilpotent (A - B)) (hc : Commute (A - B) B) {z : E}
    (hz : A.charpoly.IsRoot z) : B.charpoly.IsRoot z := by
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff] at hz ⊢
  intro h
  apply hz
  have hd := (Algebra.commute_algebraMap_right z (A - B)).sub_right hc
  convert hn.neg.isUnit_add_left_of_commute h hd.neg_left using 1
  abel

private theorem jordan_iff [PerfectField E] {A B : Matrix (Fin n) (Fin n) E}
    (hb : Matrix.toLin' B = jordanSemisimplePart (Matrix.toLin' A)) (z : E) :
    A.charpoly.IsRoot z ↔ B.charpoly.IsRoot z := by
  obtain ⟨_, hn, _, hc⟩ := jordanSemisimplePart_properties (Matrix.toLin' A)
  unfold jordanNilpotentPart at hn hc
  rw [← hb] at hn hc
  have hn' := hn.map LinearMap.toMatrixAlgEquiv'
  have hc' := hc.map LinearMap.toMatrixAlgEquiv'
  simp only [map_sub, show ∀ C : Matrix (Fin n) (Fin n) E,
    LinearMap.toMatrixAlgEquiv' (Matrix.toLin' C) = C from fun C =>
      LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' C] at hn' hc'
  refine ⟨root_add_nilpotent hn' hc', root_add_nilpotent ?_ ?_⟩
  · rw [← neg_sub]; exact hn'.neg
  · have h := (Commute.refl (A - B)).add_right hc'
    rw [sub_add_cancel] at h
    rw [← neg_sub]; exact h.neg_left

end Jordan

section Geometric

variable {E : Type u} [NormedField E] [IsUltrametricDist E] [IsAlgClosed E] [CharZero E]
    {H : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom H.X.hom]
    {p : ℕ} [Fact p.Prime] {R : ℝ} {d n : ℕ}

/-- All geometric tangent eigenvalues are bounded once the adjoint eigenvalues are.
Use the same toral semisimple part in both representations. -/
theorem geometric_bound (hH : IsSimplyConnected H) (hp : ‖(p : E)‖ < 1)
    (hd : Module.finrank E (Additive (lieKernel H E)) + 1 < p) (hR : 0 < R)
    (c : FiniteCoordinates H d) (X : lieKernel H E)
    (ha : ∀ z, ((adjointRepresentation c).tangentMatrix E X).charpoly.IsRoot z → ‖z‖ < R)
    (ρ : MatrixRepresentation H (Fin n)) (z : E)
    (hz : (ρ.tangentMatrix E X).charpoly.IsRoot z) : ‖z‖ < R := by
  have := hH.isSemisimple.isConnectedReductive.smooth
  have hs := isSemisimpleElement_semisimpleKernel H X
  obtain ⟨T, j, hj, h⟩ := exists_isMaximalTorus_forall_tangent_of_pairwise
    1 H [semisimpleKernel H X] rfl (by simpa using hs) (by simp)
  obtain ⟨Y, hY⟩ := h (semisimpleKernel H X) (by simp)
  have hT := hj.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  have := hT.isAffineHom
  have hz' : (((ρ.restrict j).tangentMatrix E Y).map (RingHom.id E)).charpoly.IsRoot z := by
    rw [MatrixRepresentation.tangentMatrix_restrict, hY]
    simpa using (jordan_iff (ρ.tangentMatrix_semisimpleKernel X) z).mp hz
  obtain ⟨χ, hχ⟩ := root_tangentMatrix hT (ρ.restrict j) Y (RingHom.id E) z hz'
  change z = tangentValue (T := T) Y χ at hχ
  rw [hχ]
  apply torus_bound hH hT hj hp hd _ hR _ χ
  intro α hα
  obtain ⟨U, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mem_roots.mp hα).2
  apply ha
  apply (jordan_iff ((adjointRepresentation c).tangentMatrix_semisimpleKernel X) _).mpr
  rw [← hY, root_iff_mulVec]
  let e := c.equiv (CommAlgCat.of (CommRingCat.of E) E)
  exact ⟨e U, adjointDifferentialFamily_targetMap_of_mem_weightSpace c j hu Y,
    (map_ne_zero_iff e e.injective).mpr hne⟩

end Geometric

section ScalarExtension

variable {K E : Type u} [Field K] [NormedField E] [Algebra K E]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
    {d n : ℕ}

/-- Transfer the geometric comparison to matrices defined over the ground field. -/
theorem spectral_bound [IsUltrametricDist E] [IsAlgClosed E] [CharZero E]
    (hH : IsSimplyConnected H) {p : ℕ} [Fact p.Prime] (hp : ‖(p : E)‖ < 1)
    (hd : Module.finrank K (Additive (lieKernel H K)) + 1 < p) {R : ℝ} (hR : 0 < R)
    (c : FiniteCoordinates H d) (X : lieKernel H K)
    (ha : ∀ z, (((adjointRepresentation c).tangentMatrix K X).charpoly.map
      (algebraMap K E)).IsRoot z → ‖z‖ < R)
    (ρ : MatrixRepresentation H (Fin n)) (z : E)
    (hz : ((ρ.tangentMatrix K X).charpoly.map (algebraMap K E)).IsRoot z) : ‖z‖ < R := by
  have := hH.isSemisimple.isConnectedReductive.smooth
  have he := isSimplyConnectedFieldExtension K E H hH
  have := he.isSemisimple.isConnectedReductive.isAffineHom
  let Z := (kernelBaseChangeEquiv K E H E).symm (lieKernelMap H (Algebra.ofId K E) X)
  refine geometric_bound he hp ?_ hR (c.baseChange K E) Z ?_
    (ρ.baseChange (algebraBaseMap K E)) z ?_
  · rwa [TorusExistence.finrank_lieKernel_baseChange]
  · intro t ht
    apply ha
    unfold Z at ht
    rw [adjointRepresentation_baseChange_tangentMatrix,
      MulEquiv.apply_symm_apply, MatrixRepresentation.tangentMatrix_naturality] at ht
    rwa [← Matrix.charpoly_map]
  · unfold Z
    rw [MatrixRepresentation.tangentMatrix_baseChange,
      MulEquiv.apply_symm_apply, MatrixRepresentation.tangentMatrix_naturality]
    rwa [← Matrix.charpoly_map] at hz

end ScalarExtension

end Langlands.Endoscopy.Weighted.RationalLie.CoverDifferential
