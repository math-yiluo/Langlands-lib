import Langlands.BaseChange.Unitary.SimilitudeCyclicValuations
import Langlands.BaseChange.Unitary.PrincipalSeriesComponentOrder

/-! # Character parameters supported on a conjugate pair of coefficient fields -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open PrincipalSeries

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- All orders outside the indicated component and its conjugate vanish. -/
def SupportedAt (t : C.T) (w : C.unitary.W) : Prop :=
  ∀ v, v ≠ w → v ≠ C.unitary.bar w → ∀ i, C.diagonalOrd t v i = 0

/-- Graph of a character on pairs of supported rows of orders. -/
def componentParameter (χ : C.T →* ℂˣ) (w : C.unitary.W) : ComponentParameter n :=
  fun x y c => ∃ t : C.T, C.SupportedAt t w ∧ C.diagonalOrd t w = x ∧
    C.diagonalOrd t (C.unitary.bar w) = y ∧ χ t = c

theorem componentParameter_bar (χ : C.T →* ℂˣ) (w : C.unitary.W) :
    C.componentParameter χ (C.unitary.bar w) = (C.componentParameter χ w).swap := by
  funext x y c
  unfold ComponentParameter.swap componentParameter SupportedAt
  rw [C.unitary.bar_involutive]
  apply propext
  refine exists_congr fun t => and_congr ?_ ?_
  · exact forall_congr' fun v => ⟨fun h a b => h b a, fun h a b => h b a⟩
  tauto

private theorem scalar_unit_of_fixed (m : C.Mˣ)
    (hm : C.unitary.coefficientConjugation m = (m : C.M)) : ∃ t : Sˣ, C.scalar t = (m : C.M) := by
  have hmi : C.unitary.coefficientConjugation (m⁻¹ : C.Mˣ) = ((m⁻¹ : C.Mˣ) : C.M) := by
    have he : Units.map C.unitary.coefficientConjugation.toMonoidHom m = m := Units.ext hm
    exact congrArg Units.val (show Units.map C.unitary.coefficientConjugation.toMonoidHom m⁻¹ = m⁻¹
      by rw [map_inv, he])
  obtain ⟨a, ha⟩ := (C.fixedCoefficients _).mp hm
  obtain ⟨b, hb⟩ := (C.fixedCoefficients _).mp hmi
  have hab : a * b = 1 := C.scalar_closedEmbedding.injective (by
    rw [map_mul, map_one, ha, hb, Units.mul_inv])
  exact ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, ha⟩

/-- Restrict a diagonal point to the two conjugate components. -/
theorem exists_supportedAt (t : C.T) (w : C.unitary.W) :
    ∃ y : C.T, C.SupportedAt y w ∧ C.diagonalOrd y w = C.diagonalOrd t w ∧
      C.diagonalOrd y (C.unitary.bar w) = C.diagonalOrd t (C.unitary.bar w) := by
  classical
  let P (v : C.unitary.W) := v = w ∨ v = C.unitary.bar w
  have hP (v) : P (C.unitary.bar v) ↔ P v := by
    have hi := C.unitary.bar_involutive
    unfold P
    rw [show C.unitary.bar v = w ↔ v = C.unitary.bar w from hi.eq_iff,
      hi.injective.eq_iff, or_comm]
  let cut (x : C.Mˣ) : C.Mˣ := MulEquiv.piUnits.symm fun v =>
    if P v then MulEquiv.piUnits x v else 1
  have hc (x : C.Mˣ) (v) : (cut x : C.M) v = if P v then (x : C.M) v else 1 := by
    change ((if P v then MulEquiv.piUnits x v else 1 : (C.unitary.B v)ˣ) : C.unitary.B v) = _
    split <;> rfl
  let m := Units.map C.scalar.toMonoidHom (C.multiplier t.val)
  have he (v) : C.unitary.c v ((m : C.M) (C.unitary.bar v)) = (m : C.M) v :=
    congrFun (C.coefficientConjugation_scalar (C.multiplier t.val)) v
  have hm : C.unitary.coefficientConjugation (cut m) = (cut m : C.M) := by
    funext v
    change C.unitary.c v ((cut m : C.M) (C.unitary.bar v)) = _
    simp only [hc, hP]
    split
    · exact he _
    · exact map_one _
  obtain ⟨s, hs⟩ := C.scalar_unit_of_fixed (cut m) hm
  let d (i : Fin n) := cut (C.torusDiagonal t i)
  have hd (i) : (d i : C.M) * C.unitary.coefficientConjugation (d i.rev) = C.scalar s := by
    rw [hs]
    funext v
    change (d i : C.M) v * C.unitary.c v ((d i.rev : C.M) (C.unitary.bar v)) = _
    unfold d
    simp only [hc, hP]
    split
    · exact congrFun (C.torusDiagonal_mul_conj t i) v
    · rw [map_one, one_mul]
  let y := C.ofTorusDiagonal d s hd
  have hy (v) (i) : C.diagonalOrd y v i = if P v then C.diagonalOrd t v i else 0 := by
    change (C.unitary.localData v).ord ((C.torusDiagonal y i : C.M) v) = _
    rw [show C.torusDiagonal y = d from C.torusDiagonal_ofTorusDiagonal d s hd]
    unfold d
    rw [hc]
    split
    · rfl
    · exact LocalFieldData.ord_one _
  refine ⟨y, ?_, funext fun i => (hy _ i).trans (ite_eq_left (Or.inl rfl)),
    funext fun i => (hy _ i).trans (ite_eq_left (Or.inr rfl))⟩
  intro v hv hv' i
  exact (hy v i).trans (ite_eq_right (not_or.mpr ⟨hv, hv'⟩))

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- An unramified character is determined by the diagonal orders. -/
theorem unramified_eq_of_diagonalOrd (χ : C.principalSeriesBorel.UnramifiedCharacter) {t y : C.T}
    (he : ∀ w i, C.diagonalOrd t w i = C.diagonalOrd y w i) : χ.toMonoidHom t = χ.toMonoidHom y := by
  erw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  apply χ.trivial_on_level
  apply (C.mem_K_iff_diagonalOrd (t * y⁻¹)).mpr
  intro w i
  rw [C.diagonalOrd_mul_apply, C.diagonalOrd_inv_apply, he, add_neg_cancel]

/-- The family of supported relations detects the whole unramified character. -/
theorem componentParameter_injective (χ ψ : C.principalSeriesBorel.UnramifiedCharacter)
    (h : ∀ w, C.componentParameter χ.toMonoidHom w = C.componentParameter ψ.toMonoidHom w) :
    χ.toMonoidHom = ψ.toMonoidHom := by
  classical
  let _ := Fintype.ofFinite C.unitary.W
  have he (w) (t : C.T) (ht : C.SupportedAt t w) : χ.toMonoidHom t = ψ.toMonoidHom t := by
    have hm : C.componentParameter χ.toMonoidHom w (C.diagonalOrd t w)
        (C.diagonalOrd t (C.unitary.bar w)) (χ.toMonoidHom t) := ⟨t, ht, rfl, rfl, rfl⟩
    rw [h w] at hm
    obtain ⟨y, hy, hw, hw', hc⟩ := hm
    refine hc.symm.trans (C.unramified_eq_of_diagonalOrd ψ fun v i => ?_)
    by_cases h₁ : v = w
    · subst v; exact congrFun hw i
    by_cases h₂ : v = C.unitary.bar w
    · subst v; exact congrFun hw' i
    exact (hy v h₁ h₂ i).trans (ht v h₁ h₂ i).symm
  have hall (U : Finset C.unitary.W) (t : C.T)
      (ht : ∀ v ∉ U, ∀ i, C.diagonalOrd t v i = 0) : χ.toMonoidHom t = ψ.toMonoidHom t := by
    induction U using Finset.induction_on generalizing t with
    | empty =>
      have hm : t.val ∈ C.K.subgroup := (C.mem_K_iff_diagonalOrd t).mpr fun w => ht w (by simp)
      exact (MonoidHom.mem_ker.mp (χ.trivial_on_level hm)).trans
        (MonoidHom.mem_ker.mp (ψ.trivial_on_level hm)).symm
    | @insert w U _ ih =>
      obtain ⟨y, hy, hw, hw'⟩ := C.exists_supportedAt t w
      have hm (v) (hv : v ∉ U) (i) : C.diagonalOrd (t * y⁻¹) v i = 0 := by
        rw [C.diagonalOrd_mul_apply, C.diagonalOrd_inv_apply]
        by_cases h₁ : v = w
        · subst v; rw [hw, add_neg_cancel]
        by_cases h₂ : v = C.unitary.bar w
        · subst v; rw [hw', add_neg_cancel]
        rw [hy v h₁ h₂, ht v (by simp [hv, h₁]), neg_zero, add_zero]
      have h' := ih _ hm
      erw [map_mul, map_mul, map_inv, map_inv, he w y hy, mul_left_inj] at h'
      exact h'
  exact MonoidHom.ext fun t => hall Finset.univ t (by simp)

omit [IsTopologicalRing S] [T2Space S] in
/-- Realize any first row and joint multiplier order at a pair of distinct components. -/
theorem exists_supportedAt_pair (w : C.unitary.W) (hw : C.unitary.bar w ≠ w)
    (b : ℤ) (x : Fin n → ℤ) :
    ∃ t : C.T, C.SupportedAt t w ∧ C.diagonalOrd t w = x ∧
      ∀ i, C.diagonalOrd t (C.unitary.bar w) i = b - x i.rev := by
  classical
  let r (v : C.unitary.W) (_ : Fin n) := if v = w then b else 0
  let m : C.Mˣ := MulEquiv.piUnits.symm fun v => C.uniformizerPowers r v 0
  obtain ⟨s, hs⟩ := C.exists_scalar_coefficientNorm m
  let a := C.ofTorusDiagonal (fun _ => m) s (fun _ => hs)
  have ha (v i) : C.diagonalOrd a v i = if v = w then b else 0 := by
    change (C.unitary.localData v).ord ((C.torusDiagonal a i : C.M) v) = _
    rw [show C.torusDiagonal a = fun _ => m from C.torusDiagonal_ofTorusDiagonal _ _ _]
    exact C.ord_uniformizerPowers r v 0
  let k (v : C.unitary.W) (i : Fin n) := if v = w then x i - b else 0
  refine ⟨a * C.latticePoint k, ?_, ?_, ?_⟩
  · intro v hv hv' i
    have hb : C.unitary.bar v ≠ w := fun h => hv' (C.unitary.bar_involutive.eq_iff.mp h)
    simp [C.diagonalOrd_mul_apply, ha, C.diagonalOrd_latticePoint, k, hv, hb]
  · funext i
    rw [C.diagonalOrd_mul_apply, ha, C.diagonalOrd_latticePoint]
    simp [k, hw]
  · intro i
    rw [C.diagonalOrd_mul_apply, ha, C.diagonalOrd_latticePoint]
    simp [k, hw, C.unitary.bar_involutive w, neg_sub]

omit [NeZero n] [IsTopologicalRing S] [T2Space S] in
private theorem coefficients_of_add (f : (ℤ × (Fin n → ℤ)) →+ Additive ℂˣ) :
    ∃ (z : Fin n → ℂˣ) (l : ℂˣ), ∀ b x,
      (f (b, x)).toMul = l ^ b * ∏ i, z i ^ x i := by
  let g : (Fin n → ℤ) →+ Additive ℂˣ := f.comp (AddMonoidHom.inr ℤ _)
  refine ⟨fun i => (g (Pi.single i 1)).toMul, (f (1, 0)).toMul, fun b x => ?_⟩
  have he : f (b, x) = b • f (1, 0) + ∑ i, x i • g (Pi.single i 1) := by
    have hx : g x = ∑ i, x i • g (Pi.single i 1) := by
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [← hx, ← map_zsmul]
    change f (b, x) = f (b • (1, (0 : Fin n → ℤ))) + f (0, x)
    rw [← map_add]
    simp
  rw [he, toMul_add, toMul_zsmul, toMul_sum]
  simp only [toMul_zsmul]

/-- The parameter on two different conjugate fields is a monomial in the first
row of orders and the common order of the multiplier. -/
theorem componentParameter_paired (χ : C.principalSeriesBorel.UnramifiedCharacter)
    (w : C.unitary.W) (hw : C.unitary.bar w ≠ w) :
    ∃ z l, C.componentParameter χ.toMonoidHom w = ComponentParameter.paired z l := by
  choose a ha hx hy using C.exists_supportedAt_pair w hw
  let φ : C.T →* ℂˣ := χ.toMonoidHom
  have he {t : C.T} (ht : C.SupportedAt t w) (b : ℤ) (x : Fin n → ℤ)
      (h₁ : ∀ i, C.diagonalOrd t w i = x i)
      (h₂ : ∀ i, C.diagonalOrd t (C.unitary.bar w) i = b - x i.rev) :
      φ t = φ (a b x) := by
    apply C.unramified_eq_of_diagonalOrd χ
    intro v i
    by_cases h : v = w
    · subst v; rw [h₁, hx]
    by_cases h' : v = C.unitary.bar w
    · subst v; rw [h₂, hy]
    rw [ht v h h', ha b x v h h']
  let f : (ℤ × (Fin n → ℤ)) →+ Additive ℂˣ :=
    { toFun := fun p => Additive.ofMul (φ (a p.1 p.2))
      map_zero' := by
        change φ (a 0 0) = 1
        rw [← he (t := 1) (fun v _ _ i => C.diagonalOrd_one_apply v i) 0 0
          (fun i => C.diagonalOrd_one_apply _ i) (fun i => by simp [C.diagonalOrd_one_apply])]
        exact map_one φ
      map_add' := by
        rintro ⟨b, x⟩ ⟨c, y⟩
        change φ (a (b+c) (x+y)) = φ (a b x) * φ (a c y)
        rw [← map_mul]
        symm
        apply he
        · intro v h h' i
          rw [C.diagonalOrd_mul_apply, ha b x v h h', ha c y v h h', add_zero]
        · intro i; rw [C.diagonalOrd_mul_apply, hx, hx]; rfl
        · intro i; rw [C.diagonalOrd_mul_apply, hy, hy, Pi.add_apply]; ring }
  obtain ⟨z, l, hz⟩ := coefficients_of_add f
  refine ⟨z, l, ?_⟩
  funext x y c
  apply propext
  constructor
  · rintro ⟨t, ht, h₁, h₂, rfl⟩
    let b := (C.unitary.localData w).ord (C.scalar (C.multiplier t.val : S) w)
    have hb (i) : x i + y i.rev = b := by
      rw [← h₁, ← h₂]
      exact C.diagonalOrd_add_diagonalOrd_bar_rev t w i
    refine ⟨b, hb, (he ht b x (congrFun h₁) ?_).trans (hz b x)⟩
    intro i
    rw [h₂]
    have := hb i.rev
    rw [Fin.rev_rev] at this
    omega
  · rintro ⟨b, hb, rfl⟩
    refine ⟨a b x, ha b x, hx b x, funext fun i => ?_, hz b x⟩
    rw [hy]
    have := hb i.rev
    rw [Fin.rev_rev] at this
    omega

end Langlands.BaseChange.Unitary.SimilitudeModel
