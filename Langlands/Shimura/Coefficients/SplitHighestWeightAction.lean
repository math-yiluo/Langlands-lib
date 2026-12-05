import Langlands.Representation.GLHighestWeight.DeterminantTwist
import Langlands.Shimura.Coefficients.AlgebraicDifferential
import Langlands.Shimura.Coefficients.SplitChartBaseChange
import Langlands.Shimura.Unitary.CentralExchangeSplitting
import Mathlib.RepresentationTheory.Irreducible

/-!
# Highest weight actions in paired split charts

Extend a matrix chart to every coefficient algebra, apply the determinant-twisted
highest weight model to the first factor of each pair, and transport the action
to the scalar extension of the coordinate space.
-/

noncomputable section

open scoped Classical TensorProduct BigOperators Matrix
open Matrix (GeneralLinearGroup)
open Langlands.Representation.GLHighestWeight

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {K A I : Type} [Field K] [Ring A] [Algebra K A]
  [Fintype I] {n : ℕ}

variable (χ : A ≃ₐ[K] ((I × Bool) → Matrix (Fin n) (Fin n) K))

section Coefficients

variable (S : Type) [CommRing S] [Algebra K S]
variable {T : Type} [CommRing T] [Algebra K T]

private def matrixTensorEquiv :
    S ⊗[K] Matrix (Fin n) (Fin n) K ≃ₐ[S] Matrix (Fin n) (Fin n) S :=
  (ComplexMatrix.tensorAlgEquiv K S K n).trans ((Algebra.TensorProduct.rid K S S).mapMatrix)

/-- Scalar extension of a split chart to a commutative coefficient algebra. -/
def splitMatrixEquiv : S ⊗[K] A ≃ₐ[S] ((I × Bool) → Matrix (Fin n) (Fin n) S) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) χ).trans
    ((Algebra.TensorProduct.piRight K S S (fun _ : I × Bool => Matrix (Fin n) (Fin n) K)).trans
      (AlgEquiv.piCongrRight (fun _ => matrixTensorEquiv S)))

@[simp] theorem splitMatrixEquiv_tmul (s : S) (a : A) (p : I × Bool) :
    splitMatrixEquiv χ S (s ⊗ₜ[K] a) p = s • (χ a p).map (algebraMap K S) := by
  ext i j
  change (Algebra.TensorProduct.rid K S S) (s ⊗ₜ[K] χ a p i j) = s * algebraMap K S (χ a p i j)
  rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]

theorem splitMatrixEquiv_changeCoefficients (f : S →ₐ[K] T) (x : S ⊗[K] A) (p : I × Bool) :
    splitMatrixEquiv χ T (changeCoefficients f x) p = (splitMatrixEquiv χ S x p).map f := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    rw [changeCoefficients_tmul, splitMatrixEquiv_tmul, splitMatrixEquiv_tmul]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, _root_.map_mul, f.commutes]
  | add x y hx hy =>
    simp only [_root_.map_add, Pi.add_apply]
    rw [hx, hy]
    exact (Matrix.map_add f f.map_add _ _).symm

variable (σ : AlgebraInvolution K A)

/-- The first coordinate of each matrix pair, evaluated on a similitude point. -/
def splitPointMatrices : σ.Points S →* (I → GeneralLinearGroup (Fin n) S) :=
  MonoidHom.pi fun i => (Units.map
    (((Pi.evalAlgHom S (fun _ : I × Bool => Matrix (Fin n) (Fin n) S) (i, true)).comp
        (splitMatrixEquiv χ S).toAlgHom).toMonoidHom)).comp (σ.baseChange S).underlyingUnit

@[simp] theorem splitPointMatrices_val (g : σ.Points S) (i : I) :
    (splitPointMatrices χ S σ g i).val = splitMatrixEquiv χ S g.1.1 (i, true) := rfl

theorem splitPointMatrices_pointsMap (f : S →ₐ[K] T) (g : σ.Points S) :
    splitPointMatrices χ T σ (σ.pointsMap f g) =
      fun i => Matrix.GeneralLinearGroup.map f.toRingHom (splitPointMatrices χ S σ g i) := by
  funext i
  apply Units.ext
  exact splitMatrixEquiv_changeCoefficients χ S f g.1.1 (i, true)

/-- Reversed transposition and exchange of the paired factors commute with scalar extension. -/
theorem splitMatrixEquiv_involution
    (hχ : ∀ a (p : I × Bool) i j, χ (σ a) p i j = χ a (p.1, !p.2) j.rev i.rev)
    (x : S ⊗[K] A) (p : I × Bool) (i j : Fin n) :
    splitMatrixEquiv χ S (σ.baseChange S x) p i j =
      splitMatrixEquiv χ S x (p.1, !p.2) j.rev i.rev := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    simp only [baseChange_tmul, splitMatrixEquiv_tmul, Matrix.smul_apply, Matrix.map_apply, hχ]
  | add x y hx hy =>
    simp only [(σ.baseChange S).apply_add, _root_.map_add, Pi.add_apply, Matrix.add_apply, hx, hy]

/-- Every family of invertible first factors lifts to a point of multiplier one. -/
theorem splitPointMatrices_surjective
    (hχ : ∀ a (p : I × Bool) i j, χ (σ a) p i j = χ a (p.1, !p.2) j.rev i.rev) :
    Function.Surjective (splitPointMatrices χ S σ) := by
  let M := Matrix (Fin n) (Fin n) S
  let φ := splitMatrixEquiv χ S
  let π : ((I × Bool) → M) →ₐ[S] (I → M) :=
    AlgHom.pi fun i => Pi.evalAlgHom S (fun _ : I × Bool => M) (i, true)
  let put (x : I → M) (p : I × Bool) : M := if p.2 then x p.1 else 0
  let P : CentralExchangeSplitting (σ.baseChange S) (I → M) :=
    { idempotent := φ.symm (put 1)
      idempotent_mul_self := by
        apply φ.injective
        simp only [_root_.map_mul, φ.apply_symm_apply]
        funext ⟨i, b⟩
        cases b <;> simp [put]
      idempotent_mul_comm := fun x => by
        apply φ.injective
        simp only [_root_.map_mul, φ.apply_symm_apply]
        funext ⟨i, b⟩
        cases b <;> simp [put]
      involution_idempotent := by
        apply φ.injective
        simp only [_root_.map_sub, _root_.map_one, φ.apply_symm_apply]
        funext ⟨i, b⟩
        apply Matrix.ext
        intro k l
        change splitMatrixEquiv χ S (σ.baseChange S (φ.symm (put 1))) (i, b) k l =
          ((1 : M) - put 1 (i, b)) k l
        rw [splitMatrixEquiv_involution χ S σ hχ]
        change (φ (φ.symm (put 1))) (i, !b) l.rev k.rev = _
        rw [φ.apply_symm_apply]
        cases b
        · change (1 : M) l.rev k.rev = ((1 : M) - 0) k l
          rw [sub_zero]
          by_cases h : k = l
          · subst l
            exact (Matrix.one_apply_eq k.rev).trans (Matrix.one_apply_eq k).symm
          · have hrev : l.rev ≠ k.rev := by
              intro h'
              exact h (by simpa only [Fin.rev_rev] using (congrArg Fin.rev h').symm)
            exact (Matrix.one_apply_ne hrev).trans (Matrix.one_apply_ne h).symm
        · change (0 : M) l.rev k.rev = ((1 : M) - 1) k l
          rw [sub_self]
          rfl
      projection := (π.comp φ.toAlgHom).toRingHom
      lift := fun x => φ.symm (put x)
      lift_mul := fun x y => by
        apply φ.injective
        simp only [_root_.map_mul, φ.apply_symm_apply]
        funext ⟨i, b⟩
        cases b <;> simp [put]
      projection_lift := fun x => by
        change π (φ (φ.symm (put x))) = x
        exact (congrArg π (φ.apply_symm_apply _)).trans rfl
      lift_projection := fun x => by
        apply φ.injective
        change φ (φ.symm (put (π (φ x)))) = _
        simp only [φ.apply_symm_apply, _root_.map_mul]
        funext ⟨i, b⟩
        cases b <;> simp [put, π] }
  intro v
  let u : (I → M)ˣ :=
    { val := fun i => (v i).val
      inv := fun i => (v i)⁻¹.val
      val_inv := funext fun i => (v i).mul_inv
      inv_val := funext fun i => (v i).inv_mul }
  refine ⟨P.similitudesEquiv.symm (u, 1), funext fun i => Units.ext ?_⟩
  have h := congrArg Prod.fst (P.similitudesEquiv.apply_symm_apply (u, 1))
  exact congrFun (congrArg Units.val h) i

end Coefficients

section Action

variable (σ : AlgebraInvolution K A) (e : I → Fin n → ℕ) (c : I → ℤ)
variable (S : Type) [CommRing S] [Algebra K S]
variable {T : Type} [CommRing T] [Algebra K T]

/-- Coordinate vectors in a scalar extension of the split highest weight space. -/
abbrev splitWeightCoordinates : S ⊗[K] (Fin (hwDim e) → K) ≃ₗ[S] (Fin (hwDim e) → S) :=
  TensorProduct.piScalarRight K S S (Fin (hwDim e))

private theorem splitWeightCoordinates_rTensor (f : S →ₐ[K] T)
    (x : S ⊗[K] (Fin (hwDim e) → K)) :
    splitWeightCoordinates e T (f.toLinearMap.rTensor _ x) = f ∘ splitWeightCoordinates e S x := by
  induction x using TensorProduct.inductionOn with
  | tmul s v =>
    funext j
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, splitWeightCoordinates,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, Function.comp_apply,
      Algebra.smul_def, _root_.map_mul, f.commutes]
  | add x y hx hy =>
    rw [_root_.map_add, _root_.map_add, hx, hy, _root_.map_add]
    funext j
    simp only [Pi.add_apply, Function.comp_apply]
    exact (f.map_add _ _).symm

variable [CharZero K]

private def splitHwAction :
    σ.Points S →* ((S ⊗[K] (Fin (hwDim e) → K)) ≃ₗ[S] (S ⊗[K] (Fin (hwDim e) → K))) :=
  letI : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ K)
  (LinearMap.GeneralLinearGroup.generalLinearEquiv S _).toMonoidHom.comp
    ((Units.map (splitWeightCoordinates e S).symm.conjRingEquiv.toMonoidHom).comp
      (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp
        ((hwTwist e c).comp (splitPointMatrices χ S σ))))

private theorem splitHwAction_apply [Algebra ℚ S] (g : σ.Points S)
    (x : S ⊗[K] (Fin (hwDim e) → K)) :
    splitWeightCoordinates e S (splitHwAction χ σ e c S g x) =
      (hwTwist e c (splitPointMatrices χ S σ g)).val *ᵥ splitWeightCoordinates e S x := by
  unfold splitHwAction
  rw [Subsingleton.elim (Algebra.compHom S (algebraMap ℚ K)) (inferInstance : Algebra ℚ S)]
  exact (splitWeightCoordinates e S).apply_symm_apply _

/-- The determinant-twisted highest weight representation in the first member of each
matrix pair. -/
def splitHighestWeightAction : σ.AlgebraicRepresentation (Fin (hwDim e) → K) where
  act S _ _ := splitHwAction χ σ e c S
  naturality {S T} _ _ _ _ f g x := by
    let _ : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ K)
    let _ : Algebra ℚ T := Algebra.compHom T (algebraMap ℚ K)
    apply (splitWeightCoordinates e T).injective
    rw [splitHwAction_apply, splitPointMatrices_pointsMap, hwTwist_map, splitWeightCoordinates_rTensor,
      splitWeightCoordinates_rTensor, splitHwAction_apply]
    funext j
    exact (RingHom.map_mulVec f.toRingHom _ _ j).symm

theorem splitHighestWeightAction_apply [Algebra ℚ S] (g : σ.Points S)
    (x : S ⊗[K] (Fin (hwDim e) → K)) :
    splitWeightCoordinates e S ((splitHighestWeightAction χ σ e c).act S g x) =
      (hwTwist e c (splitPointMatrices χ S σ g)).val *ᵥ splitWeightCoordinates e S x :=
  splitHwAction_apply χ σ e c S g x

/-- The differential is the twisted matrix differential in the first member of each pair. -/
theorem splitHighestWeightAction_differential [Algebra ℚ S]
    (hS : Function.Injective (algebraMap S (S ⊗[K] A)))
    (X : (σ.baseChange S).similitudeLieAlgebra) (x : S ⊗[K] (Fin (hwDim e) → K)) :
    splitWeightCoordinates e S ((splitHighestWeightAction χ σ e c).differential S hS X x) =
      hwTwistLie e c (fun i => splitMatrixEquiv χ S X.val (i, true)) *ᵥ
        splitWeightCoordinates e S x := by
  let V := Fin (hwDim e) → K
  let ρ := splitHighestWeightAction χ σ e c
  let f : S →ₐ[K] DualRing S := DualRing.inl
  let Z := fun i => splitMatrixEquiv χ S X.val (i, true)
  let g := σ.tangentPoint X.val ((σ.baseChange S).lieMultiplier hS X)
    ((σ.baseChange S).add_apply_eq_lieMultiplier hS X)
  have hg (i : I) : (splitPointMatrices χ (DualRing S) σ g i).val =
      1 + (DualRing.eps : DualRing S) • (Z i).map f := by
    rw [splitPointMatrices_val]
    change splitMatrixEquiv χ (DualRing S) (1 + (DualRing.eps : DualRing S) •
      changeCoefficients f X.val) (i, true) = _
    simp only [_root_.map_add, _root_.map_one, map_smul, Pi.add_apply, Pi.one_apply, Pi.smul_apply,
      splitMatrixEquiv_changeCoefficients χ S]
    rfl
  have hin (y : S ⊗[K] V) :
      splitWeightCoordinates e (DualRing S) (dualIncl V y) = f ∘ splitWeightCoordinates e S y := by
    rw [← rTensor_inl_eq_dualIncl (R := K), ← splitWeightCoordinates_rTensor e S f]
  have heps (y : S ⊗[K] V) :
      splitWeightCoordinates e (DualRing S) (dualEps V y) =
        (DualRing.eps : DualRing S) • (f ∘ splitWeightCoordinates e S y) := by
    rw [← eps_smul_dualIncl, LinearEquiv.map_smul, hin]
  have h := congrArg (splitWeightCoordinates e (DualRing S)) (ρ.act_tangentPoint_differential hS X x)
  change splitWeightCoordinates e (DualRing S) (ρ.act (DualRing S) g (dualIncl V x)) =
    splitWeightCoordinates e (DualRing S) (dualIncl V x + dualEps V (ρ.differential S hS X x)) at h
  dsimp only [ρ] at h
  have hmap : hwTwistLie e c (fun i => (Z i).map f) = (hwTwistLie e c Z).map f :=
    hwTwistLie_map e c f.toRingHom Z
  rw [splitHighestWeightAction_apply, hwTwist_one_add_smul e c _ DualRing.eps_mul_eps _ _ hg,
    hmap, LinearEquiv.map_add, hin, heps, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec] at h
  have hmul :
      (hwTwistLie e c Z).map f *ᵥ (f ∘ splitWeightCoordinates e S x) =
        f ∘ (hwTwistLie e c Z *ᵥ splitWeightCoordinates e S x) := by
    funext j
    exact (RingHom.map_mulVec f.toRingHom _ _ j).symm
  rw [hmul] at h
  funext j
  have hj := congrArg (fun v => DualRing.snd (v j)) (add_left_cancel h)
  change DualRing.snd (DualRing.eps * algebraMap S (DualRing S)
    ((hwTwistLie e c Z *ᵥ splitWeightCoordinates e S x) j)) =
    DualRing.snd (DualRing.eps * algebraMap S (DualRing S)
      (splitWeightCoordinates e S (ρ.differential S hS X x) j)) at hj
  simpa only [DualRing.eps_mul_algebraMap, DualRing.snd_smul, DualRing.snd_eps, mul_one] using hj.symm

end Action

section Field

variable [CharZero K] {S : Type} [Field S] [CharZero S] [Algebra K S]
variable (σ : AlgebraInvolution K A) (e : I → Fin n → ℕ) (c : I → ℤ)
/-- Irreducibility of the split highest weight action over every characteristic-zero field
extending the coefficient field. -/
theorem splitHighestWeightAction_irreducible
    (hχ : ∀ a (p : I × Bool) i j, χ (σ a) p i j = χ a (p.1, !p.2) j.rev i.rev) :
    Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      ((splitHighestWeightAction χ σ e c).act S)) := by
  let V := S ⊗[K] (Fin (hwDim e) → K)
  let E := splitWeightCoordinates (K := K) e S
  let R : Representation S (σ.Points S) V :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      ((splitHighestWeightAction χ σ e c).act S)
  change IsSimpleOrder (Subrepresentation R)
  let _ : Nonempty (Fin (hwDim e)) := ⟨⟨0, hwDim_pos e⟩⟩
  let _ : Nontrivial V := E.symm.injective.nontrivial
  let _ : Nontrivial (Subrepresentation R) :=
    ⟨⟨⊥, ⊤, fun h =>
      bot_ne_top (show (⊥ : Submodule S V) = ⊤ from
        congrArg Subrepresentation.toSubmodule h)⟩⟩
  constructor
  intro N
  let M := N.toSubmodule.map E.toLinearMap
  have hM : ∀ g : I → GeneralLinearGroup (Fin n) S,
      ∀ w ∈ M, (hwTwist e c g).val *ᵥ w ∈ M := by
    intro g w hw
    obtain ⟨z, rfl⟩ := splitPointMatrices_surjective χ S σ hχ g
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hw
    refine Submodule.mem_map.mpr ⟨R z x, N.apply_mem_toSubmodule z hx, ?_⟩
    exact splitHighestWeightAction_apply χ σ e c S z x
  rcases hwTwist_irreducible e c M hM with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective ((Submodule.map_eq_bot_iff (e := E)).mp h))
  · exact Or.inr (Subrepresentation.toSubmodule_injective ((Submodule.map_eq_top_iff (e := E)).mp h))

/-- Strictly decreasing exponents in the first factors give regular highest weight. -/
theorem splitHighestWeightAction_regular
    (hχ : ∀ a (p : I × Bool) i j, χ (σ a) p i j = χ a (p.1, !p.2) j.rev i.rev)
    (κ : I → Fin n → ℤ) (hκ : ∀ i, StrictAnti (κ i))
    (hweight : ∀ i k, (hwWeight e i k : ℤ) + c i = κ i k) :
    IsRegularHighestWeight n (splitHighestWeightAction χ σ e c) := by
  let chart : SplitChart σ K (I × Bool) n :=
    { equiv := splitMatrixEquiv χ K
      conj := fun p => (p.1, !p.2)
      involution_eq := splitMatrixEquiv_involution χ K σ hχ }
  let E := splitWeightCoordinates (K := K) e K
  let v : Fin (hwDim e) → K := fun j => algebraMap ℚ K (hwVector e j)
  let x := E.symm v
  let μ : I × Bool → Fin n → ℤ := fun p k => if p.2 then κ p.1 k else 0
  refine ⟨K, inferInstance, inferInstance, inferInstance, I × Bool, inferInstance, chart, x, μ, 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, b⟩ h
    cases b <;> cases congrArg Prod.snd h
  · intro h
    apply hwVector_map_ne_zero e (L := K)
    change v = 0
    rw [← E.apply_symm_apply v, ← show x = E.symm v from rfl, h, LinearEquiv.map_zero]
  · intro g t ht
    let u := splitPointMatrices χ K σ g
    have hdiag (i : I) : (u i).val = Matrix.diagonal (fun k => (t (i, true) k : K)) :=
      ht (i, true)
    have htri (i : I) : (u i).val.BlockTriangular id := by
      rw [hdiag]
      exact Matrix.blockTriangular_diagonal _
    have hentry (i : I) (k : Fin n) : (u i).val k k = (t (i, true) k : K) := by
      rw [hdiag, Matrix.diagonal_apply_eq]
    have hprod :
        (∏ p, ∏ k, t p k ^ μ p k) = ∏ i, ∏ k, t (i, true) k ^ κ i k := by
      rw [Fintype.prod_prod_type]
      simp [μ]
    rw [hprod, zpow_zero, one_mul]
    change (splitHighestWeightAction χ σ e c).act K g x =
      (↑(∏ i, ∏ k, t (i, true) k ^ κ i k) : K) • x
    apply E.injective
    change splitWeightCoordinates e K ((splitHighestWeightAction χ σ e c).act K g x) = _
    rw [splitHighestWeightAction_apply, LinearEquiv.map_smul]
    change (hwTwist e c u).val *ᵥ E x = _ • E x
    rw [E.apply_symm_apply, hwTwist_mulVec_hwVector e c u htri (fun i => t (i, true)) hentry]
    simp only [hweight, v]
  · intro g _ hg
    let u := splitPointMatrices χ K σ g
    have htri (i : I) : (u i).val.BlockTriangular id := (hg (i, true)).1
    have hentry (i : I) (k : Fin n) : (u i).val k k = ((1 : Kˣ) : K) := (hg (i, true)).2 k
    apply E.injective
    change splitWeightCoordinates e K ((splitHighestWeightAction χ σ e c).act K g x) = E x
    rw [splitHighestWeightAction_apply]
    change (hwTwist e c u).val *ᵥ E x = E x
    rw [E.apply_symm_apply, hwTwist_mulVec_hwVector e c u htri (fun _ _ => 1) hentry]
    simp [v]
  · rintro ⟨i, b⟩ k l hkl
    cases b
    · change 0 - κ i l.rev < 0 - κ i k.rev
      rw [zero_sub, zero_sub, neg_lt_neg_iff]
      exact hκ i (Fin.rev_lt_rev.mpr hkl)
    · change κ i l - 0 < κ i k - 0
      simpa only [sub_zero] using hκ i hkl

end Field

end Langlands.Shimura.AlgebraInvolution
