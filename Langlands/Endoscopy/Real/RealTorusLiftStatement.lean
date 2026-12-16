import Langlands.Endoscopy.Real.RealTorusStatement

/-! # The elliptic torus lift in orthogonal coordinates -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Parameter Weil.Archimedean RealWeil

/-- The complex dual of the compact torus of rank `m + 1`. -/
abbrev EllipticDual (m : ℕ) := Half m → ℂˣ

/-- The nontrivial real Galois element acts by inversion in all factors. -/
def ellipticAction (m : ℕ) : RealWeil →* MulAut (EllipticDual m) where
  toFun w := if w.parity then MulEquiv.inv _ else 1
  map_one' := rfl
  map_mul' w u := by
    apply MulEquiv.ext
    intro t
    cases hw : w.parity <;> cases hu : u.parity <;>
      simp [parity_mul, hw, hu]

abbrev EllipticLGroup (m : ℕ) := EllipticDual m ⋊[ellipticAction m] RealWeil

variable {m : ℕ}

theorem ellipticAction_apply (w : RealWeil) (t : EllipticDual m) :
    ellipticAction m w t = if w.parity then t⁻¹ else t := by
  change (if w.parity then MulEquiv.inv _ else (1 : MulAut (EllipticDual m))) t = _
  split <;> rfl

/-- The outer automorphism inverts only the final coordinate. -/
def ellipticReflection (t : EllipticDual m) : EllipticDual m
  | some i => t (some i)
  | none => (t none)⁻¹

/-- The induced involution of the torus L-group. -/
def ellipticOuter (m : ℕ) : MulAut (EllipticLGroup m) where
  toFun x := ⟨ellipticReflection x.left, x.right⟩
  invFun x := ⟨ellipticReflection x.left, x.right⟩
  left_inv x := by
    refine SemidirectProduct.ext ?_ rfl
    funext i
    cases i <;> simp [ellipticReflection]
  right_inv x := by
    refine SemidirectProduct.ext ?_ rfl
    funext i
    cases i <;> simp [ellipticReflection]
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ rfl
    change ellipticReflection (x.left * ellipticAction m x.right y.left) =
      ellipticReflection x.left * ellipticAction m x.right (ellipticReflection y.left)
    rw [ellipticAction_apply, ellipticAction_apply]
    funext i
    cases x.right.parity <;> cases i <;> simp [ellipticReflection, mul_comm]

/-- Section with complex characters `(z / star z) ^ b` and trivial dual part at `j`. -/
def ellipticSection (b : Half m → ℕ) : RealWeil →* EllipticLGroup m where
  toFun w := ⟨fun i => planeCharacter (b i) w.complexPart, w⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ rfl
    funext i
    exact map_one (planeCharacter (b i))
  map_mul' w u := by
    refine SemidirectProduct.ext ?_ rfl
    funext i
    change planeCharacter (b i) (w.complexPart * (if w.parity then star u.complexPart else
        u.complexPart) * (if w.parity && u.parity then -1 else 1)) =
      planeCharacter (b i) w.complexPart *
        ellipticAction m w (fun l => planeCharacter (b l) u.complexPart) i
    rw [map_mul, map_mul, ellipticAction_apply]
    cases w.parity <;> cases u.parity <;> simp

theorem ellipticSection_continuous (b : Half m → ℕ) :
    Continuous (fun w => (ellipticSection b w).left) :=
  continuous_pi fun i => (planeCharacter (b i)).continuous.comp continuous_complexPart

/-- The half sum of positive roots for the order with `none` last. -/
def torusRho (m : ℕ) : Half m → ℕ := stableWeight (fun i : Fin m => m - i.val)

/-- In this chamber subtracting the half sum introduces no negative entries. -/
theorem torusRho_le {k : Fin m → ℕ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i) :
    torusRho m ≤ stableWeight k := by
  intro i
  cases i with
  | none => exact le_rfl
  | some i =>
    change m - i.val ≤ k i
    suffices ∀ l : ℕ, ∀ j : Fin m, m - j.val = l → l ≤ k j from this _ i rfl
    intro l
    induction l with
    | zero => intros; omega
    | succ l ih =>
      intro j hj
      by_cases h : j.val + 1 < m
      · let j' : Fin m := ⟨j.val + 1, h⟩
        have h' := ih j' (by dsimp [j']; omega)
        have hlt := ha (show j < j' by exact Nat.lt_succ_self _)
        omega
      · have := hp j
        omega

/-- The torus section after removing the half sum. -/
def shiftedSection (k : Fin m → ℕ) := ellipticSection (stableWeight k - torusRho m)

theorem shiftedSection_outer (k : Fin m → ℕ) (w : RealWeil) :
    ellipticOuter m (shiftedSection k w) = shiftedSection k w := by
  refine SemidirectProduct.ext ?_ rfl
  funext i
  cases i with
  | some i => rfl
  | none =>
    change (((w.complexPart / star w.complexPart) ^ (0 - 0 : ℕ))⁻¹ : ℂˣ) =
      (w.complexPart / star w.complexPart) ^ (0 - 0 : ℕ)
    simp

/-- The diagonal action on a hyperbolic pair. -/
def pairScale (t : ℂˣ) (x : ℂ × ℂ) : ℂ × ℂ := (t.val * x.1, (t⁻¹).val * x.2)

variable {χ : RealWeil →* ℤˣ}

abbrev EllipticLift (m : ℕ) (χ : RealWeil →* ℤˣ) :=
  EllipticLGroup m →* dual m ⋊[EvenOrthogonal.twist m χ] RealWeil

/-- A lift over the Weil group in the coordinates with the swap on each pair at `j`. -/
def IsEllipticLift (f : EllipticLift m χ) : Prop :=
  (∀ x, (f x).right = x.right) ∧
  ∀ x v i, torusPairs m ((standard m χ (f x)).val v) i =
    pairScale (x.left i)
      (twoDimensionalAction (planeCharacter (torusRho m i)) x.right (torusPairs m v i))

variable {f : EllipticLift m χ}

private theorem pairScale_add (a b : ℕ) (w : RealWeil) (v : ℂ × ℂ) :
    pairScale (planeCharacter a w.complexPart)
      (twoDimensionalAction (planeCharacter b) w v) =
    twoDimensionalAction (planeCharacter (a+b)) w v := by
  have ha (z : ComplexWeil) : planeCharacter (a+b) z =
      planeCharacter a z * planeCharacter b z := pow_add (z / star z) a b
  simp only [twoDimensionalAction_apply, planeCharacter_neg_one, planeCharacter_star, ha,
    Units.val_one, mul_one]
  cases w.parity <;> simp [pairScale, mul_comm, mul_left_comm]

/-- The lifted section is again a section over the same Weil group. -/
def IsEllipticLift.sectionOf (hf : IsEllipticLift f) (k : Fin m → ℕ) : OrthogonalSection m χ :=
  ⟨f.comp (shiftedSection k), MonoidHom.ext fun w => hf.1 (shiftedSection k w)⟩

/-- Restoring the half sum gives exactly the original Weil action in the torus basis. -/
theorem IsEllipticLift.weights (hf : IsEllipticLift f) {k : Fin m → ℕ}
    (ha : StrictAnti k) (hp : ∀ i, 0 < k i) :
    IsWeightBasis (hf.sectionOf k).toFull k (torusPairs m) := by
  intro w v i
  change torusPairs m ((standard m χ (f (shiftedSection k w))).val v) i = _
  rw [hf.2]
  change pairScale (planeCharacter (stableWeight k i - torusRho m i) w.complexPart)
    (twoDimensionalAction (planeCharacter (torusRho m i)) w (torusPairs m v i)) = _
  rw [pairScale_add, Nat.sub_add_cancel (torusRho_le ha hp i)]

/-- The original parameter is conjugate inside the L-group to the factored parameter. -/
theorem IsEllipticLift.factor (hf : IsEllipticLift f) {k : Fin m → ℕ}
    (ha : StrictAnti k) (hp : ∀ i, 0 < k i) {φ : OrthogonalSection m χ}
    (h : HasRealTorus φ.toFull k) :
    ∃ g : dual m, ∀ w, SemidirectProduct.inl g * φ.val w =
      f (shiftedSection k w) * SemidirectProduct.inl g := by
  let ψ := hf.sectionOf k
  have he : HasRealTorus ψ.toFull k := ⟨1, hf.weights ha hp⟩
  obtain ⟨g, hg⟩ := h.conjugate he
  have hi := (((orthogonalSection m χ).2 φ).2.1 ψ ⟨g, 1⟩).mp (by
    change ∀ w, g.val * component m 1 1 * φ.toFull w = ψ.toFull w * (g.val * component m 1 1)
    simpa using hg)
  refine ⟨g, fun w => ?_⟩
  have hr : (φ.val w).right = w := DFunLike.congr_fun φ.property w
  have hr' : (ψ.val w).right = w := DFunLike.congr_fun ψ.property w
  change SemidirectProduct.inl g * φ.val w = ψ.val w * SemidirectProduct.inl g
  refine SemidirectProduct.ext ?_ ?_
  · have hleft : g * dualAction m 1 (φ.val w).left =
        (ψ.val w).left * EvenOrthogonal.twist m χ w g := hi w
    simpa [hr'] using hleft
  · simp [hr, hr']

/-- Existence and equivariance of the lift for the real discriminant sign
allowing a finite dual centralizer. The value at `j` is prescribed by the pair swaps. -/
def RealTorusLiftStatement : Prop :=
  ∀ (m : ℕ) (χ : RealWeil →* ℤˣ), χ j = (-1 : ℤˣ) ^ (m+1) →
    ∃ f : EllipticLift m χ, IsEllipticLift f ∧ Function.Injective f ∧
      ∀ x, (f (ellipticOuter m x)).left = dualAction m (-1) (f x).left

private theorem continuous_plane_apply (b : ℕ) (v : ℂ × ℂ) :
    Continuous (fun w => twoDimensionalAction (planeCharacter b) w v) := by
  let e (p : Bool) := if p then v.swap else v
  have he := (continuous_of_discreteTopology (f := e)).comp continuous_parity
  have hc := (planeCharacter b).continuous.comp continuous_complexPart
  have ht := ((Units.continuous_val.comp hc).mul he.fst).prodMk
    ((Units.continuous_val.comp hc.inv).mul he.snd)
  apply ht.congr
  intro w
  simp only [Pi.mul_apply, Function.comp_apply, twoDimensionalAction_apply, planeCharacter_neg_one,
    planeCharacter_star, Units.val_one, mul_one, e]
  cases w.parity <;> rfl

/-- The standard realization of any such map has continuous orbit maps
for the product topology on the torus and Weil coordinates. -/
theorem IsEllipticLift.continuous_apply (hf : IsEllipticLift f) (v : Space m ℂ) :
    Continuous (fun x : EllipticDual m × RealWeil => (standard m χ (f ⟨x.1, x.2⟩)).val v) := by
  let a (x : EllipticDual m × RealWeil) := (standard m χ (f ⟨x.1, x.2⟩)).val v
  have h : Continuous (fun x => torusPairs m (a x)) := by
    apply continuous_pi
    intro i
    have hc := (continuous_plane_apply (torusRho m i) (torusPairs m v i)).comp
      (continuous_snd (X := EllipticDual m))
    have ht : Continuous (fun x : EllipticDual m × RealWeil => x.1 i) :=
      (_root_.continuous_apply i).comp continuous_fst
    refine (((Units.continuous_val.comp ht).mul hc.fst).prodMk
      ((Units.continuous_val.comp ht.inv).mul hc.snd)).congr ?_
    intro x
    exact (hf.2 ⟨x.1, x.2⟩ v i).symm
  exact ((torusPairs m).symm.toLinearMap.continuous_of_finiteDimensional.comp h).congr
    (fun x => (torusPairs m).symm_apply_apply (a x))

/-- On the stable discrete locus the torus factorization and the invariance
of the factored section under the outer automorphism hold together. -/
theorem RealTorusLiftStatement.of_stable (hl : RealTorusLiftStatement)
    (ht : RealTorusStatement) (hsign : RealDiscreteDiscriminantStatement)
    (hb : OrthogonalBlockExistenceStatement.{0}) (hc : CommutingSemisimplicityStatement.{0,0,0})
    (ho : RealOddBlocksStatement.{0}) (hd : OrthogonalBlockCentralizerStatement.{0,0})
    (φ : OrthogonalSection m χ) (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL)
    (hf : Finite φ.dualCentralizer) (hs : φ.Stable) :
    ∃ (f : EllipticLift m χ) (k : Fin m → ℕ) (g : dual m),
      IsEllipticLift f ∧ Function.Injective f ∧ StrictAnti k ∧ (∀ i, 0 < k i) ∧
      (∀ w, SemidirectProduct.inl g * φ.val w = f (shiftedSection k w) * SemidirectProduct.inl g) ∧
      ∀ w, dualAction m (-1) (f (shiftedSection k w)).left = (f (shiftedSection k w)).left := by
  obtain ⟨_, ⟨D⟩⟩ := (hb.realWeil orthogonalSection hc φ hφ).mp hf
  obtain ⟨f, he, hi, hx⟩ := hl m χ (hsign φ D)
  obtain ⟨k, ⟨ha, hp, hk⟩, _⟩ := ht.of_stable hb hc ho hd φ hφ hf hs
  obtain ⟨g, hg⟩ := he.factor ha hp hk
  refine ⟨f, k, g, he, hi, ha, hp, hg, fun w => ?_⟩
  rw [← hx, shiftedSection_outer]

end Langlands.Endoscopy.Real
