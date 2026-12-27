import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointParameter
import Langlands.Weil.Representation.ContinuityBridgeProof
import Langlands.Weil.Representation.SubquotientContinuity

/-! # Algebra of the dual diagram automorphisms and the adjoint action -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight PinnedRoot OppositeRoot
open scoped Matrix Classical

namespace ClassicalAdjoint

variable {k : Kind} {n : ℕ}

/-- The inverse of `unitaryGram m` used in `twistGroup`. -/
def unitaryGramInv (m : ℕ) : Mat m := (-1 : ℂ) ^ (m - 1) • unitaryGram m

theorem neg_one_pow_rev {m : ℕ} (a : Fin m) :
    (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ a.rev.val = (-1 : ℂ) ^ a.val := by
  have h : m - 1 = a.val + a.rev.val := by rw [Fin.val_rev]; omega
  rw [h, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

theorem neg_one_pow_sq (m : ℕ) : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

theorem unitaryGram_mul_inv (m : ℕ) : unitaryGram m * unitaryGramInv m = 1 := by
  ext i j
  simp only [unitaryGramInv, unitaryGram, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Matrix.one_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp only [ite_true]
    by_cases hij : i = j
    · subst hij; simp only [Fin.rev_rev, ite_true]
      rw [neg_one_pow_rev, neg_one_pow_sq]
    · simp [hij, Ne.symm hij]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem unitaryGram_inv_mul (m : ℕ) : unitaryGramInv m * unitaryGram m = 1 := by
  rw [unitaryGramInv, Matrix.smul_mul, ← Matrix.mul_smul, ← unitaryGramInv, unitaryGram_mul_inv]

theorem unitary_eq {m : ℕ} (X : Mat m) :
    PinnedRoot.unitary X = -(unitaryGram m * Xᵀ * unitaryGramInv m) := by
  ext i j
  simp only [PinnedRoot.unitary, unitaryGramInv, unitaryGram, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.neg_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single j.rev]
  · rw [Finset.sum_eq_single i.rev]
    · simp only [Fin.rev_rev, ite_true]
      rw [show (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ j.rev.val = (-1) ^ j.val from neg_one_pow_rev j,
        pow_add]; ring
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    have : ¬ j = b.rev := fun h => hb (by rw [h, Fin.rev_rev])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem unitary_unitary {m : ℕ} (X : Mat m) : PinnedRoot.unitary (PinnedRoot.unitary X) = X := by
  ext i j
  simp only [PinnedRoot.unitary, Matrix.of_apply, Fin.rev_rev]
  have h : (-1 : ℂ) ^ (j.rev.val + i.rev.val) * (-1 : ℂ) ^ (i.val + j.val) = 1 := by
    rw [← pow_add, show j.rev.val + i.rev.val + (i.val + j.val) = 2 * (m - 1) by
      simp only [Fin.val_rev]; omega, pow_mul]; simp
  linear_combination (X i j) * h

theorem unitaryGramInv_mul_cancel {m : ℕ} (A : Mat m) :
    unitaryGramInv m * (unitaryGram m * A) = A := by
  rw [← Matrix.mul_assoc, unitaryGram_inv_mul, Matrix.one_mul]

theorem twistGroup_unitary (g : GL (Fin (size k n)) ℂ) :
    twistGroup .unitary g = unitaryGram _ * (g⁻¹).valᵀ * unitaryGramInv _ := rfl

theorem twistGroup_mul (t : Twist) (g h : GL (Fin (size k n)) ℂ) :
    twistGroup t (g * h) = twistGroup t g * twistGroup t h := by
  cases t with
  | split => simp [twistGroup]
  | orthogonal =>
    simp only [twistGroup, Units.val_mul]
    exact (Matrix.submatrix_mul_equiv _ _ _ _ _).symm
  | unitary =>
    simp only [twistGroup_unitary, mul_inv_rev, Units.val_mul, Matrix.transpose_mul,
      Matrix.mul_assoc, unitaryGramInv_mul_cancel]

theorem twistGroup_one (t : Twist) : twistGroup t (1 : GL (Fin (size k n)) ℂ) = 1 := by
  cases t with
  | split => simp [twistGroup]
  | orthogonal => simp [twistGroup]
  | unitary =>
    simp only [twistGroup_unitary, inv_one, Units.val_one, Matrix.transpose_one, Matrix.mul_one,
      unitaryGram_mul_inv]

/-- The diagram automorphism of the dual group as a group endomorphism. -/
def twistUnit (t : Twist) : GL (Fin (size k n)) ℂ →* GL (Fin (size k n)) ℂ where
  toFun g := ⟨twistGroup t g, twistGroup t g⁻¹,
    by rw [← twistGroup_mul, mul_inv_cancel, twistGroup_one],
    by rw [← twistGroup_mul, inv_mul_cancel, twistGroup_one]⟩
  map_one' := Units.ext (twistGroup_one t)
  map_mul' g h := Units.ext (twistGroup_mul t g h)

@[simp] theorem twistUnit_val (t : Twist) (g : GL (Fin (size k n)) ℂ) :
    (twistUnit t g).val = twistGroup t g := rfl

@[simp] theorem twistUnit_inv_val (t : Twist) (g : GL (Fin (size k n)) ℂ) :
    ((twistUnit t g)⁻¹).val = twistGroup t g⁻¹ := rfl

theorem twistLie_conj (t : Twist) (g : GL (Fin (size k n)) ℂ) (X : Mat (size k n)) :
    twistLie t (g.val * X * (g⁻¹).val) = twistGroup t g * twistLie t X * twistGroup t g⁻¹ := by
  cases t with
  | split => rfl
  | orthogonal =>
    simp only [twistLie, twistGroup]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  | unitary =>
    simp only [twistLie, twistGroup_unitary, unitary_eq, inv_inv, Matrix.transpose_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, unitaryGramInv_mul_cancel]

theorem middle_middle (a : Fin (size k n)) : middle k n (middle k n a) = a := by
  unfold middle; split_ifs <;> simp

theorem twistLie_twistLie (t : Twist) (X : Mat (size k n)) : twistLie t (twistLie t X) = X := by
  cases t with
  | split => rfl
  | orthogonal => ext a b; simp [twistLie, middle_middle]
  | unitary => exact unitary_unitary X

theorem twistLie_add (t : Twist) (X Y : Mat (size k n)) :
    twistLie t (X + Y) = twistLie t X + twistLie t Y := by
  cases t with
  | split => rfl
  | orthogonal => rfl
  | unitary => ext i j; simp [twistLie, PinnedRoot.unitary, mul_add]

theorem twistLie_smul (t : Twist) (c : ℂ) (X : Mat (size k n)) :
    twistLie t (c • X) = c • twistLie t X := by
  cases t with
  | split => rfl
  | orthogonal => rfl
  | unitary => ext i j; simp only [twistLie, PinnedRoot.unitary, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul]; ring

theorem middle_rev_even (a : Fin (size .even n)) :
    middle .even n a.rev = (middle .even n a).rev := by
  have hs : size .even n = 2 * n := rfl
  unfold middle
  split_ifs with h
  · apply Fin.ext
    simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> simp only [Fin.val_rev] at * <;> omega
  · rfl

theorem gram_even_submatrix :
    (gram .even n).submatrix (middle .even n) (middle .even n) = gram .even n := by
  ext a b
  simp [gram, ← middle_rev_even, (middle .even n).injective.eq_iff]

theorem twistLie_mem {L : Levi k n} {t : Twist} (ht : t.Fits L) {X : Mat (size k n)}
    (hX : X ∈ lie k n) : twistLie t X ∈ lie k n := by
  cases t with
  | split => exact hX
  | orthogonal =>
    obtain ⟨rfl, -⟩ := ht
    intro hk
    have h := hX hk
    show (X.submatrix _ _)ᵀ * gram .even n + gram .even n * X.submatrix _ _ = 0
    rw [← gram_even_submatrix (n := n), Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    change (Xᵀ * gram .even n + gram .even n * X).submatrix _ _ = 0
    rw [h]; rfl
  | unitary =>
    obtain ⟨rfl, -⟩ := ht
    intro hk; exact absurd rfl hk

theorem conj_mem {g : GL (Fin (size k n)) ℂ} (hg : g ∈ group k n) {X : Mat (size k n)}
    (hX : X ∈ lie k n) : g.val * X * (g⁻¹).val ∈ lie k n := by
  intro hk
  obtain ⟨h1, -⟩ := hg hk
  have hX' := hX hk
  have e1 : (g⁻¹).valᵀ * gram k n = gram k n * g.val := by
    calc (g⁻¹).valᵀ * gram k n = (g⁻¹).valᵀ * (g.valᵀ * gram k n * g.val) := by rw [h1]
      _ = (g.val * (g⁻¹).val)ᵀ * gram k n * g.val := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [Units.mul_inv, Matrix.transpose_one, Matrix.one_mul]
  have e2 : g.valᵀ * gram k n = gram k n * (g⁻¹).val := by
    calc g.valᵀ * gram k n = g.valᵀ * gram k n * (g.val * (g⁻¹).val) := by
          rw [Units.mul_inv, Matrix.mul_one]
      _ = gram k n * (g⁻¹).val := by rw [← Matrix.mul_assoc, h1]
  show (g.val * X * (g⁻¹).val)ᵀ * gram k n + gram k n * (g.val * X * (g⁻¹).val) = 0
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  calc (g⁻¹).valᵀ * (Xᵀ * g.valᵀ) * gram k n + gram k n * (g.val * X * (g⁻¹).val)
      = (g⁻¹).valᵀ * Xᵀ * (g.valᵀ * gram k n) + ((g⁻¹).valᵀ * gram k n) * X * (g⁻¹).val := by
        rw [e1]; simp only [Matrix.mul_assoc]
    _ = (g⁻¹).valᵀ * (Xᵀ * gram k n + gram k n * X) * (g⁻¹).val := by
        rw [e2]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hX', Matrix.mul_zero, Matrix.zero_mul]

variable {G : Type} [Group G] [TopologicalSpace G] {L : Levi k n} {t : Twist}
  {η : G →ₜ* ℂˣ}

theorem Parameter.toFun_one (φ : Parameter L t η) : φ.toFun 1 = 1 := by
  have h := φ.cocycle 1 1
  simp only [mul_one, _root_.map_one, ite_true] at h
  have h' : φ.toFun 1 * φ.toFun 1 = φ.toFun 1 * 1 := by rw [mul_one]; exact Units.ext h.symm
  exact mul_left_cancel h'

theorem Parameter.cocycle_unit (φ : Parameter L t η) (g h : G) :
    φ.toFun (g * h) =
      φ.toFun g * (if η g = 1 then φ.toFun h else twistUnit t (φ.toFun h)) := by
  apply Units.ext; rw [φ.cocycle g h]; split_ifs <;> rfl

theorem val_eq_neg_one (hη : η ^ 2 = 1) {g : G} (hg : η g ≠ 1) : ((η g : ℂˣ) : ℂ) = -1 := by
  have h := DFunLike.congr_fun hη g
  rw [pow_two] at h
  have h2 : ((η g : ℂˣ) : ℂ) * ((η g : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul]; exact congrArg Units.val h
  rcases mul_self_eq_one_iff.mp h2 with h3 | h3
  · exact absurd (Units.ext h3) hg
  · exact h3

/-- The action of `g` through the diagram automorphism when the form character
is nontrivial at `g`. -/
theorem twistIf_mul (hη : η ^ 2 = 1) (g h : G) (X : Mat (size k n)) :
    (if η (g * h) = 1 then X else twistLie t X) =
      if η g = 1 then (if η h = 1 then X else twistLie t X)
      else twistLie t (if η h = 1 then X else twistLie t X) := by
  by_cases hg : η g = 1
  · simp [hg]
  · by_cases hh : η h = 1
    · have : η (g * h) ≠ 1 := by rw [map_mul, hh, mul_one]; exact hg
      simp [hg, hh]
    · have : η (g * h) = 1 := Units.ext (by
        rw [map_mul, Units.val_mul, val_eq_neg_one hη hg, val_eq_neg_one hη hh]; norm_num)
      simp [hg, hh, this, twistLie_twistLie]

theorem adjoint_mul (hη : η ^ 2 = 1) (φ : Parameter L t η) (g h : G) (X : Mat (size k n)) :
    adjoint φ (g * h) X = adjoint φ g (adjoint φ h X) := by
  unfold adjoint
  rw [φ.cocycle_unit g h, twistIf_mul hη g h X]
  by_cases hg : η g = 1
  · simp only [hg, ite_true, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  · simp only [hg, ↓reduceIte]
    rw [twistLie_conj]
    simp only [mul_inv_rev, Units.val_mul, twistUnit_val, twistUnit_inv_val, Matrix.mul_assoc]

theorem adjoint_one (φ : Parameter L t η) (X : Mat (size k n)) : adjoint φ 1 X = X := by
  simp [adjoint, φ.toFun_one]

theorem adjoint_add (φ : Parameter L t η) (g : G) (X Y : Mat (size k n)) :
    adjoint φ g (X + Y) = adjoint φ g X + adjoint φ g Y := by
  unfold adjoint; split_ifs <;> simp [twistLie_add, Matrix.mul_add, Matrix.add_mul]

theorem adjoint_smul (φ : Parameter L t η) (g : G) (c : ℂ) (X : Mat (size k n)) :
    adjoint φ g (c • X) = c • adjoint φ g X := by
  unfold adjoint; split_ifs <;> simp [twistLie_smul]

/-- The adjoint action of the parameter on all matrices of the standard size. -/
def adjointRep (hη : η ^ 2 = 1) (φ : Parameter L t η) : Representation ℂ G (Mat (size k n)) where
  toFun g :=
    { toFun := adjoint φ g
      map_add' := adjoint_add φ g
      map_smul' := adjoint_smul φ g }
  map_one' := LinearMap.ext (adjoint_one φ)
  map_mul' g h := LinearMap.ext (adjoint_mul hη φ g h)

theorem adjoint_mem (ht : t.Fits L) (φ : Parameter L t η) (g : G) {X : Mat (size k n)}
    (hX : X ∈ lie k n) : adjoint φ g X ∈ lie k n := by
  unfold adjoint
  split_ifs
  · exact conj_mem (φ.dual g) hX
  · exact conj_mem (φ.dual g) (twistLie_mem ht hX)

/-- The dual Lie algebra as a subrepresentation of the adjoint action. -/
def adjointSub (hη : η ^ 2 = 1) (ht : t.Fits L) (φ : Parameter L t η) :
    Subrepresentation (adjointRep hη φ) where
  toSubmodule := lie k n
  apply_mem_toSubmodule g _ hX := adjoint_mem ht φ g hX

/-- A representation on a finite-dimensional topological vector space whose
orbit maps are continuous is continuous for the module topology on its
endomorphisms. -/
theorem isContinuous_of_orbits {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V]
    (ρ : Representation ℂ G V) (h : ∀ v, Continuous fun g => ρ g v) :
    (FiniteRepresentation.of ρ).IsContinuous := by
  classical
  have : IsModuleTopology ℂ V := ⟨Weil.carrier_topology_eq_moduleTopology V⟩
  let b := Module.Free.chooseBasis ℂ V
  let _ : TopologicalSpace (Module.End ℂ V) := moduleTopology ℂ (Module.End ℂ V)
  have : IsModuleTopology ℂ (Module.End ℂ V) := ⟨rfl⟩
  have : ContinuousAdd (Module.End ℂ V) := IsModuleTopology.toContinuousAdd ℂ _
  have : IsModuleTopology ℂ (Matrix (Module.Free.ChooseBasisIndex ℂ V)
      (Module.Free.ChooseBasisIndex ℂ V) ℂ) :=
    inferInstanceAs (IsModuleTopology ℂ (Module.Free.ChooseBasisIndex ℂ V →
      Module.Free.ChooseBasisIndex ℂ V → ℂ))
  let e := LinearMap.toMatrix b b
  have hsymm : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hentries : Continuous fun g => e (ρ g) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have heq : (fun g => e (ρ g) i j) = fun g => b.coord i (ρ g (b j)) := by
      funext g
      rw [LinearMap.toMatrix_apply]
      rfl
    rw [heq]
    exact (IsModuleTopology.continuous_of_linearMap (b.coord i)).comp (h (b j))
  show @Continuous G (Module.End ℂ V) _ (moduleTopology ℂ (Module.End ℂ V)) ρ
  exact (hsymm.comp hentries).congr fun g => by simp

theorem adjoint_continuous (hη : η ^ 2 = 1) (φ : Parameter L t η) (X : Mat (size k n)) :
    Continuous fun g => adjoint φ g X := by
  have hv : Continuous fun g => (φ.toFun g).val := Units.continuous_val.comp φ.continuous
  have hi : Continuous fun g => (φ.toFun g)⁻¹.val := Units.continuous_coe_inv.comp φ.continuous
  have he : Continuous fun g => ((η g : ℂˣ) : ℂ) := Units.continuous_val.comp η.continuous
  have hθ : (fun g => if η g = 1 then X else twistLie t X) =
      fun g => ((1 + ((η g : ℂˣ) : ℂ)) / 2) • X + ((1 - ((η g : ℂˣ) : ℂ)) / 2) • twistLie t X := by
    funext g
    by_cases hg : η g = 1
    · simp only [hg, ↓reduceIte, Units.val_one]; norm_num
    · simp only [hg, ↓reduceIte, val_eq_neg_one hη hg]; norm_num
  have hc : Continuous fun g => if η g = 1 then X else twistLie t X := by
    rw [hθ]
    exact (((continuous_const.add he).div_const 2).smul continuous_const).add
      (((continuous_const.sub he).div_const 2).smul continuous_const)
  exact (hv.matrix_mul hc).matrix_mul hi

theorem adjointRep_isContinuous (hη : η ^ 2 = 1) (φ : Parameter L t η) :
    (FiniteRepresentation.of (adjointRep hη φ)).IsContinuous :=
  isContinuous_of_orbits _ (adjoint_continuous hη φ)

/-- The continuous adjoint representation of the parameter on the dual Lie algebra. -/
def adjointLift (hη : η ^ 2 = 1) (ht : t.Fits L) (φ : Parameter L t η) :
    ArchimedeanLift.Continuous G :=
  FiniteRepresentation.continuousSubrepresentation
    ⟨FiniteRepresentation.of (adjointRep hη φ), adjointRep_isContinuous hη φ⟩
    (adjointSub hη ht φ)

/-- The carrier of `adjointLift` is the dual Lie algebra. -/
def adjointLiftEquiv (hη : η ^ 2 = 1) (ht : t.Fits L) (φ : Parameter L t η) :
    (adjointLift hη ht φ).val ≃ₗ[ℂ] lie k n :=
  LinearEquiv.refl ℂ (lie k n)

theorem adjointLiftEquiv_apply (hη : η ^ 2 = 1) (ht : t.Fits L) (φ : Parameter L t η) (g : G)
    (x : (adjointLift hη ht φ).val) :
    (adjointLiftEquiv hη ht φ ((adjointLift hη ht φ).val.representation g x) : Mat (size k n)) =
      adjoint φ g (adjointLiftEquiv hη ht φ x) := rfl

end ClassicalAdjoint

end Langlands.Endoscopy.GenericIntertwining
