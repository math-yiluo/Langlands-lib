import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointAlgebra
import Langlands.Representation.CompactFiniteSemisimplicity
import Langlands.Representation.Category.FiniteIndexSemisimplicity

/-! # Semisimplicity of the adjoint action of twisted bounded parameters -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight PinnedRoot OppositeRoot
open Polynomial MeasureTheory
open scoped Matrix

namespace ClassicalAdjoint

variable {N : ℕ}

/-- The elements of `GL` preserving a subspace. -/
def stabilizer (p : Submodule ℂ (Fin N → ℂ)) : Subgroup (GL (Fin N) ℂ) where
  carrier := {A | ∀ v ∈ p, A.val *ᵥ v ∈ p}
  one_mem' := by intro v hv; simpa using hv
  mul_mem' := by
    intro A B hA hB v hv
    rw [Units.val_mul, ← Matrix.mulVec_mulVec]; exact hA _ (hB v hv)
  inv_mem' := by
    intro A hA v hv
    let f : p →ₗ[ℂ] p := (Matrix.toLin' A.val).restrict (fun w hw => hA w hw)
    have hinj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      have h := congrArg (fun z : p => (A⁻¹).val *ᵥ (z : Fin N → ℂ)) hxy
      change (A⁻¹).val *ᵥ (A.val *ᵥ (x : Fin N → ℂ)) =
        (A⁻¹).val *ᵥ (A.val *ᵥ (y : Fin N → ℂ)) at h
      simpa [Matrix.mulVec_mulVec, Units.inv_mul] using h
    obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨v, hv⟩
    have hu' : (A⁻¹).val *ᵥ v = u := by
      have hv' : A.val *ᵥ (u : Fin N → ℂ) = v := congrArg Subtype.val hu
      rw [← hv', Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    show (A⁻¹).val *ᵥ v ∈ p
    rw [hu']; exact u.2

theorem isClosed_stabilizer (p : Submodule ℂ (Fin N → ℂ)) :
    IsClosed (stabilizer p : Set (GL (Fin N) ℂ)) := by
  have hp : IsClosed (p : Set (Fin N → ℂ)) := p.closed_of_finiteDimensional
  have h : (stabilizer p : Set (GL (Fin N) ℂ)) =
      ⋂ v ∈ p, (fun A : GL (Fin N) ℂ => A.val *ᵥ v) ⁻¹' p := by
    ext A; simp [stabilizer]
  rw [h]
  exact isClosed_biInter fun v _ =>
    hp.preimage (Continuous.matrix_mulVec Units.continuous_val continuous_const)

/-- An invertible matrix all of whose integral powers lie in a fixed compact set
is semisimple: the closure of the cyclic group it generates is compact, and
finite-dimensional continuous representations of compact groups are completely
reducible. -/
theorem isSemisimple_of_zpow_mem (M : GL (Fin N) ℂ) {K : Set (GL (Fin N) ℂ)}
    (hK : IsCompact K) (hM : ∀ m : ℤ, M ^ m ∈ K) : Module.End.IsSemisimple (Matrix.toLin' M.val) := by
  let H : Subgroup (GL (Fin N) ℂ) := (Subgroup.zpowers M).topologicalClosure
  have hHK : (H : Set (GL (Fin N) ℂ)) ⊆ K := by
    have h : (Subgroup.zpowers M : Set (GL (Fin N) ℂ)) ⊆ K := by
      rintro _ ⟨m, rfl⟩; exact hM m
    exact (closure_mono h).trans hK.isClosed.closure_subset
  have : CompactSpace H := isCompact_iff_compactSpace.mp
    (hK.of_isClosed_subset (Subgroup.isClosed_topologicalClosure _) hHK)
  let ρ : _root_.Representation ℂ H (Fin N → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp
      ((Units.coeHom _).comp H.subtype)
  have hρ : Continuous fun q : H × (Fin N → ℂ) => ρ q.1 q.2 :=
    Continuous.matrix_mulVec
      (Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)) continuous_snd
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let U : TopologicalSpace.PositiveCompacts H := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : Measure H := Measure.haarMeasure U
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have hss := Langlands.Representation.CompactFinite.isSemisimple ρ hρ μ
  have hMH : M ∈ H := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers M)
  rw [Module.End.isSemisimple_iff]
  intro p hp
  have hstab : H ≤ stabilizer p := by
    refine Subgroup.topologicalClosure_minimal _ ?_ (isClosed_stabilizer p)
    rw [Subgroup.zpowers_le]
    intro v hv; exact hp hv
  let W : Subrepresentation ρ := ⟨p, fun h v hv => hstab h.2 v hv⟩
  obtain ⟨Q, hQ⟩ := hss.exists_isCompl W
  exact ⟨Q.toSubmodule, fun v hv => Q.apply_mem_toSubmodule ⟨M, hMH⟩ hv,
    FiniteIndexSemisimplicity.isCompl_toSubmodule hQ⟩

theorem aeval_mulLeft (A : Matrix (Fin N) (Fin N) ℂ) (p : ℂ[X]) :
    aeval (LinearMap.mulLeft ℂ A) p = LinearMap.mulLeft ℂ (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine LinearMap.ext fun Y => ?_
    simp [hp, hq, Matrix.add_mul]
  | monomial m a =>
    refine LinearMap.ext fun Y => ?_
    simp [aeval_monomial, LinearMap.pow_mulLeft, Algebra.algebraMap_eq_smul_one]

theorem aeval_mulRight (A : Matrix (Fin N) (Fin N) ℂ) (p : ℂ[X]) :
    aeval (LinearMap.mulRight ℂ A) p = LinearMap.mulRight ℂ (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine LinearMap.ext fun Y => ?_
    simp [hp, hq, Matrix.mul_add]
  | monomial m a =>
    refine LinearMap.ext fun Y => ?_
    simp [aeval_monomial, LinearMap.pow_mulRight, Algebra.algebraMap_eq_smul_one]

theorem aeval_minpoly_toLin' (A : Matrix (Fin N) (Fin N) ℂ) :
    aeval A (minpoly ℂ (Matrix.toLin' A)) = 0 := by
  rw [Matrix.minpoly_toLin']; exact minpoly.aeval ℂ A

theorem isSemisimple_mulLeft {A : Matrix (Fin N) (Fin N) ℂ}
    (h : Module.End.IsSemisimple (Matrix.toLin' A)) : Module.End.IsSemisimple (LinearMap.mulLeft ℂ A) := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree
  rw [aeval_mulLeft, aeval_minpoly_toLin']
  exact LinearMap.ext fun Y => by simp

theorem isSemisimple_mulRight {A : Matrix (Fin N) (Fin N) ℂ}
    (h : Module.End.IsSemisimple (Matrix.toLin' A)) : Module.End.IsSemisimple (LinearMap.mulRight ℂ A) := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree
  rw [aeval_mulRight, aeval_minpoly_toLin']
  exact LinearMap.ext fun Y => by simp

theorem isSemisimple_diagonal (d : Fin N → ℂ) :
    Module.End.IsSemisimple (Matrix.toLin' (Matrix.diagonal d)) := by
  classical
  let s : Finset ℂ := Finset.univ.image d
  have hsep : (∏ μ ∈ s, (X - C ((fun x : ℂ => x) μ))).Separable :=
    separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h => h
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree ?_
  refine (Pi.basisFun ℂ (Fin N)).ext fun a => ?_
  have hev : Module.End.HasEigenvector (Matrix.toLin' (Matrix.diagonal d)) (d a)
      (Pi.basisFun ℂ (Fin N) a) := by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, ?_⟩
    · funext b
      simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal, Pi.basisFun_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply]
      split_ifs with h <;> simp [h]
    · simp
  rw [Module.End.aeval_apply_of_hasEigenvector hev, eval_prod,
    Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ a)) (by simp), zero_smul,
    LinearMap.zero_apply]

variable {k : Kind} {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] {L : Levi k n}
  {t : Twist} {η : G →ₜ* ℂˣ}

theorem twistDiagonal_commute (χ : Weight n → G →ₜ* ℂˣ) (g : G) {M : Mat (size k n)}
    (hM : Blocks (fun a => restrict L (weight k n a)) false M) :
    twistDiagonal L χ g * M = M * twistDiagonal L χ g := by
  ext a b
  simp only [twistDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : M a b = 0
  · simp [h]
  · have h' := hM a b h
    simp only [Bool.false_eq_true, ↓reduceIte] at h'
    rw [h']; ring

theorem Parameter.toFun_mul_of (φ : Parameter L t η) {g : G} (hg : η g = 1) (h : G) :
    φ.toFun (g * h) = φ.toFun g * φ.toFun h := by
  rw [φ.cocycle_unit]; simp [hg]

/-- The parameter restricted to the kernel of the form character is a homomorphism. -/
def Parameter.kerHom (φ : Parameter L t η) :
    (η : G →* ℂˣ).ker →* GL (Fin (size k n)) ℂ where
  toFun g := φ.toFun g
  map_one' := φ.toFun_one
  map_mul' g h := φ.toFun_mul_of (MonoidHom.mem_ker.mp g.2) h

theorem Parameter.toFun_zpow (φ : Parameter L t η) {g : G} (hg : η g = 1) (m : ℤ) :
    φ.toFun (g ^ m) = φ.toFun g ^ m :=
  φ.kerHom.map_zpow ⟨g, MonoidHom.mem_ker.mpr hg⟩ m

theorem Parameter.toFun_inv (φ : Parameter L t η) {g : G} (hg : η g = 1) :
    φ.toFun g⁻¹ = (φ.toFun g)⁻¹ :=
  φ.kerHom.map_inv ⟨g, MonoidHom.mem_ker.mpr hg⟩

/-- A twist of a bounded parameter by characters of the restricted weights is
semisimple at the elements where the form character is trivial. -/
theorem semisimple_matrix (φ ψ : Parameter L t η) (hψ : ψ.Bounded)
    (χ : Weight n → G →ₜ* ℂˣ)
    (hφ : ∀ g, (φ.toFun g).val = twistDiagonal L χ g * (ψ.toFun g).val) {g : G}
    (hg : η g = 1) : Module.End.IsSemisimple (Matrix.toLin' (φ.toFun g).val) := by
  have hψg : Module.End.IsSemisimple (Matrix.toLin' (ψ.toFun g).val) :=
    isSemisimple_of_zpow_mem (ψ.toFun g) hψ
      (fun m => subset_closure ⟨g ^ m, ψ.toFun_zpow hg m⟩)
  have hc : Commute (Matrix.toLin' (twistDiagonal L χ g)) (Matrix.toLin' (ψ.toFun g).val) := by
    show _ * _ = _ * _
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
      twistDiagonal_commute χ g (ψ.levi g)]
  rw [hφ g, Matrix.toLin'_mul, ← Module.End.mul_eq_comp]
  exact Module.End.IsSemisimple.mul_of_commute hc (isSemisimple_diagonal _) hψg

theorem adjointRep_eq_mul (hη : η ^ 2 = 1) (φ : Parameter L t η) {g : G} (hg : η g = 1) :
    adjointRep hη φ g =
      LinearMap.mulLeft ℂ (φ.toFun g).val * LinearMap.mulRight ℂ (φ.toFun g)⁻¹.val := by
  refine LinearMap.ext fun X => ?_
  show adjoint φ g X = (φ.toFun g).val * (X * (φ.toFun g)⁻¹.val)
  simp only [adjoint, hg, ↓reduceIte, Matrix.mul_assoc]

theorem adjointLift_rep (hη : η ^ 2 = 1) (ht : t.Fits L) (φ : Parameter L t η) (g : G) :
    (adjointLift hη ht φ).val.representation g =
      (adjointRep hη φ g).restrict (fun _ hX => adjoint_mem ht φ g hX) := rfl

theorem adjointLift_isSemisimple (hη : η ^ 2 = 1) (ht : t.Fits L) (φ : Parameter L t η)
    {g : G} (hg : η g = 1) (h1 : Module.End.IsSemisimple (Matrix.toLin' (φ.toFun g).val))
    (h2 : Module.End.IsSemisimple (Matrix.toLin' (φ.toFun g)⁻¹.val)) :
    Module.End.IsSemisimple ((adjointLift hη ht φ).val.representation g) := by
  have hrep := adjointRep_eq_mul hη φ hg
  have hs : Module.End.IsSemisimple (adjointRep hη φ g) := by
    rw [hrep]
    exact Module.End.IsSemisimple.mul_of_commute (LinearMap.commute_mulLeft_right _ _)
      (isSemisimple_mulLeft h1) (isSemisimple_mulRight h2)
  have hp : lie k n ∈ Module.End.invtSubmodule (adjointRep hη φ g) :=
    (Module.End.mem_invtSubmodule _).mpr fun _ hX => adjoint_mem ht φ g hX
  rw [adjointLift_rep]
  exact hs.restrict hp

/-- The semisimplicity clause of the statement. -/
theorem adjointLift_semisimple (hη : η ^ 2 = 1) (ht : t.Fits L) (φ : Parameter L t η) :
    (∃ ψ : Parameter L t η, ψ.Bounded ∧ ∃ χ : Weight n → G →ₜ* ℂˣ,
        ∀ g, (φ.toFun g).val = twistDiagonal L χ g * (ψ.toFun g).val) →
      ∀ g, η g = 1 → Module.End.IsSemisimple ((adjointLift hη ht φ).val.representation g) := by
  rintro ⟨ψ, hψ, χ, hφ⟩ g hg
  have hg' : η g⁻¹ = 1 := by rw [map_inv, hg, inv_one]
  refine adjointLift_isSemisimple hη ht φ hg (semisimple_matrix φ ψ hψ χ hφ hg) ?_
  rw [← φ.toFun_inv hg]
  exact semisimple_matrix φ ψ hψ χ hφ hg'

end ClassicalAdjoint

end Langlands.Endoscopy.GenericIntertwining
