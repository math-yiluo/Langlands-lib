import Langlands.Endoscopy.Real.RealEllipticSpectralStatement

/-! # Discrete real parameters on the two odd blocks -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil Parameter EllipticInvolution EllipticBlockWeil
  Polynomial

namespace EllipticSource

variable {I : Type} [Fintype I] {N : ℕ}

def gl (b : Module.Basis (Fin N) ℂ (OddSpace I)) (k : I → ℕ) (s : ℤˣ) :
    RealWeil →* ComplexGL N :=
  ((Matrix.GeneralLinearGroup.toLin' b).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (OddSpace I))).symm.toMonoidHom.comp
      ((Proper I s).subtype.comp (parameter k s))

theorem gl_apply (b : Module.Basis (Fin N) ℂ (OddSpace I)) (k : I → ℕ) (s : ℤˣ) (w : RealWeil) :
    (gl b k s w).val = LinearMap.toMatrix b b (normalized k s w) := rfl

theorem normalized_apply (k : I → ℕ) (s : ℤˣ) (w : RealWeil) (x : OddSpace I) :
    normalized k s w x = letter (orientation I s) w •
      ((fun i => pairScale (planeCharacter (k i) w.complexPart)
        (if w.parity then (x.1 i).swap else x.1 i)),letter s w * x.2) := by
  change letter (orientation I s) w • block k s w x = _
  simp only [block_apply, plane_formula]

theorem continuous_letter (s : ℤˣ) : Continuous (letter s) :=
  (continuous_of_discreteTopology (f := fun a : Bool => if a then ((s : ℤ) : ℂ) else 1)).comp
    continuous_parity

theorem continuous_action (k : I → ℕ) (s : ℤˣ) (x : OddSpace I) :
    Continuous (fun w => normalized k s w x) := by
  simp only [normalized_apply]
  refine (continuous_letter _).smul (Continuous.prodMk (continuous_pi fun i => ?_)
    ((continuous_letter _).mul continuous_const))
  have h := (planeCharacter (k i)).continuous.comp continuous_complexPart
  have hu := (continuous_of_discreteTopology
    (f := fun a : Bool => if a then (x.1 i).swap else x.1 i)).comp continuous_parity
  exact ((Units.continuous_val.comp h).mul hu.fst).prodMk
    ((Units.continuous_val.comp h.inv).mul hu.snd)

theorem continuous_gl (b : Module.Basis (Fin N) ℂ (OddSpace I)) (k : I → ℕ) (s : ℤˣ) :
    Continuous (gl b k s) := by
  have hv : Continuous (fun w => (gl b k s w).val) := by
    apply continuous_matrix
    intro i j
    simp only [gl_apply, LinearMap.toMatrix_apply]
    exact (b.coord i).continuous_of_finiteDimensional.comp (continuous_action k s (b j))
  refine Units.continuous_iff.mpr ⟨hv, ?_⟩
  simpa only [Function.comp_def, map_inv] using hv.comp continuous_inv

def compactPoint (x : Circle × Bool) : RealWeil := (Circle.toUnits x.1, x.2)

theorem continuous_compactPoint : Continuous compactPoint := by
  have h : Continuous Circle.toUnits := by
    apply Units.continuous_iff.mpr
    refine ⟨continuous_subtype_val, ?_⟩
    simp only [← map_inv]
    exact (continuous_subtype_val (p := fun z => z ∈ Metric.sphere (0 : ℂ) 1)).comp
      (continuous_inv (G := Circle))
  exact (h.comp continuous_fst).prodMk continuous_snd

theorem angular (z : ComplexWeil) : ∃ u : Circle, ∀ n, planeCharacter n (Circle.toUnits u) =
    planeCharacter n z := by
  have hn : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr z.ne_zero
  let u : Circle := ⟨(z : ℂ) / ‖(z : ℂ)‖, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr z.ne_zero)])⟩
  refine ⟨u, fun n => ?_⟩
  apply congrArg (fun t : ℂˣ => t ^ n)
    (show Circle.toUnits u / star (Circle.toUnits u) = z / star z from ?_)
  apply Units.ext
  simp only [Units.val_div_eq_div_val, Units.coe_star]
  change ((z : ℂ) / ‖(z : ℂ)‖) / starRingEnd ℂ ((z : ℂ) / ‖(z : ℂ)‖) = _
  rw [map_div₀, Complex.conj_ofReal, div_div_div_cancel_right₀ hn]
  rfl

theorem compact_gl (b : Module.Basis (Fin N) ℂ (OddSpace I)) (k : I → ℕ) (s : ℤˣ) :
    IsCompact (Set.range (gl b k s)) := by
  have he : Set.range (gl b k s) = Set.range (gl b k s ∘ compactPoint) := by
    refine Set.Subset.antisymm ?_ (Set.range_comp_subset_range _ _)
    rintro _ ⟨w,rfl⟩
    obtain ⟨u,hu⟩ := angular w.complexPart
    refine ⟨(u,w.parity),Units.ext ?_⟩
    rw [Function.comp_apply, gl_apply, gl_apply]
    apply congrArg (LinearMap.toMatrix b b)
    apply LinearMap.ext
    intro x
    have h₁ : (compactPoint (u,w.parity)).parity = w.parity := rfl
    have h₂ : (compactPoint (u,w.parity)).complexPart = Circle.toUnits u := rfl
    simp only [normalized_apply, letter_apply, h₁, h₂, hu]
  rw [he]
  exact isCompact_range ((continuous_gl b k s).comp continuous_compactPoint)

theorem diagonal (d : OddSpace I) : (Algebra.lmul ℂ (OddSpace I) d).IsSemisimple := by
  classical
  let S := insert d.2 ((Finset.univ.image fun i => (d.1 i).1) ∪
    (Finset.univ.image fun i => (d.1 i).2))
  let p : ℂ[X] := ∏ z ∈ S, (X - C z)
  have hp : p.Separable := separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ h => h)
  have he (z : ℂ) (hz : z ∈ S) : aeval z p = 0 := by
    rw [show p = ∏ t ∈ S, (X - C t) from rfl, map_prod]
    exact Finset.prod_eq_zero hz (by simp)
  have hd : aeval d p = 0 := by
    rw [aeval_prod_apply, aeval_pi]
    apply Prod.ext
    · funext i
      change aeval (d.1 i) p = 0
      rw [aeval_prod_apply]
      exact Prod.ext (he _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
        (he _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
    · exact he d.2 (Finset.mem_insert_self _ _)
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
  rw [aeval_algHom_apply, hd, map_zero]

theorem semisimple (k : I → ℕ) (s : ℤˣ) (w : RealWeil) :
    Module.End.IsSemisimple (normalized k s w) := by
  cases hw : w.parity with
  | false =>
    let d : OddSpace I := ((fun i => ((planeCharacter (k i) w.complexPart).val,
      ((planeCharacter (k i) w.complexPart)⁻¹).val)),1)
    have h : normalized k s w = Algebra.lmul ℂ (OddSpace I) d := by
      apply LinearMap.ext
      intro x
      simp only [normalized_apply, letter_apply, hw, Bool.false_eq_true, ite_false,
        one_smul, one_mul]
      change _ = d * x
      apply Prod.ext
      · rfl
      · exact (one_mul x.2).symm
    rw [h]
    exact diagonal d
  | true =>
    have h : normalized k s w ^ 2 = 1 := by
      rw [sq, ← map_mul]
      apply LinearMap.ext
      intro x
      have hpar : (w * w).parity = false := by simp [parity_mul,hw]
      have hh (n : ℕ) : planeCharacter n (w * w).complexPart = 1 := by
        change planeCharacter n (w.complexPart *
          (if w.parity then star w.complexPart else w.complexPart) *
          (if w.parity && w.parity then -1 else 1)) = 1
        simp only [hw, Bool.true_and, ite_true, map_mul, planeCharacter_star,
          planeCharacter_neg_one, mul_inv_cancel, mul_one]
      simp only [normalized_apply, letter_apply, hpar, hh, Bool.false_eq_true, ite_false,
        one_smul, one_mul, pairScale, inv_one, Units.val_one]
      rfl
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (separable_X_pow_sub_C (1 : ℂ) (n := 2) (by norm_num) one_ne_zero).squarefree
    simp [h]

theorem isL (b : Module.Basis (Fin N) ℂ (OddSpace I)) (k : I → ℕ) (s : ℤˣ) :
    IsL (k := .archimedean) (W := RealWeil) (gl b k s) ∧
    BoundedOnWeil (lWeil (k := .archimedean) (W := RealWeil) (gl b k s)) := by
  refine ⟨⟨fun w => ?_, continuous_gl b k s, ?_⟩, (compact_gl b k s).closure⟩
  · change Module.End.IsSemisimple (Matrix.toLin' (gl b k s w).val)
    rw [gl_apply]
    refine (LinearEquiv.isSemisimple_iff (normalized k s w) _ b.equivFun ?_).mp (semisimple k s w)
    apply LinearMap.ext
    intro x
    exact (LinearMap.toMatrix_mulVec_repr b b _ x).symm
  · intro i j
    refine ⟨MvPolynomial.C ((gl b k s 1).val i j), fun d => ?_⟩
    rw [MvPolynomial.eval_C]
    rfl

variable {m : ℕ} {r : PairSigns m} {χ : RealWeil →* ℤˣ}

/-- The projection of the section to the product of the two dual groups. -/
def pair (r : PairSigns m) (k : Fin m → ℕ) : RealWeil →* Factors r :=
  (MonoidHom.fst _ _).comp (sourceParameter r k)

abbrev stabilizer (r : PairSigns m) (k : Fin m → ℕ) :=
  Subgroup.centralizer (Set.range (pair r k))

/-- The product is discrete whenever it embeds over the Weil group with
composite a section with finite dual centralizer. -/
theorem finite_of_factor {k : Fin m → ℕ} {φ : OrthogonalSection m χ}
    {u : EllipticBlockWeil.Lift r χ} (hi : Function.Injective u) (hu : ∀ z, (u z).right = z.2)
    (hp : u.comp (sourceParameter r k) = φ.val) (hfin : Finite φ.dualCentralizer) :
    Finite (stabilizer r k) := by
  let d (c : stabilizer r k) := (u (c.val,1)).left
  have hd (c : stabilizer r k) : SemidirectProduct.inl (d c) = u (c.val,1) :=
    SemidirectProduct.ext rfl (hu (c.val,1)).symm
  have hmem (c : stabilizer r k) : d c ∈ φ.dualCentralizer := by
    change SemidirectProduct.inl (d c) ∈ Subgroup.centralizer (Set.range φ.val)
    rw [Subgroup.mem_centralizer_iff, hd, ← hp, Set.forall_mem_range]
    intro w
    rw [MonoidHom.comp_apply, ← map_mul, ← map_mul]
    apply congrArg u
    refine Prod.ext (Subgroup.mem_centralizer_iff.mp c.property _ ⟨w,rfl⟩) ?_
    exact (mul_one _).trans (one_mul _).symm
  apply Finite.of_injective (fun c => (⟨d c,hmem c⟩ : φ.dualCentralizer))
  intro c c' h
  have he : d c = d c' := congrArg Subtype.val h
  have he' := congrArg (SemidirectProduct.inl (φ := EvenOrthogonal.twist m χ)) he
  rw [hd, hd] at he'
  exact Subtype.ext (congrArg Prod.fst (hi he'))

theorem compact_of_weights {k : Fin m → ℕ} {φ : OrthogonalSection m χ}
    {e : Space m ℂ ≃ₗ[ℂ] EllipticPlanes.Pairs m} (h : IsWeightBasis φ.toFull k e)
    (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL) : IsCompact (Set.range φ.toGL) := by
  have he : Set.range φ.toGL = Set.range (φ.toGL ∘ compactPoint) := by
    refine Set.Subset.antisymm ?_ (Set.range_comp_subset_range _ _)
    rintro _ ⟨w,rfl⟩
    obtain ⟨u,hu⟩ := angular w.complexPart
    refine ⟨(u,w.parity),congrArg (orthogonalGL m) (Subtype.ext (LinearEquiv.ext fun x => ?_))⟩
    apply e.injective
    funext i
    change e ((φ.toFull (compactPoint (u,w.parity))).val x) i = e ((φ.toFull w).val x) i
    have h₁ : (compactPoint (u,w.parity)).parity = w.parity := rfl
    have h₂ : (compactPoint (u,w.parity)).complexPart = Circle.toUnits u := rfl
    rw [h, h, plane_formula, plane_formula, h₁, h₂, hu]
  rw [he]
  exact isCompact_range ((show Continuous φ.toGL from hφ.2.1).comp continuous_compactPoint)

/-- Temperedness in the stable, discrete case, in the original basis. -/
theorem bounded (φ : OrthogonalSection m χ) (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL)
    (hfin : Finite φ.dualCentralizer) (hs : φ.Stable) : BoundedOnWeil φ.toGL := by
  obtain ⟨_,⟨_,_,_,h⟩,_⟩ := realTorus.of_stable orthogonalBlockExistence commutingSemisimplicity
    realOddBlocks orthogonalBlockCentralizer φ hφ hfin hs
  exact (compact_of_weights (φ := φ) h hφ).closure

def signScale (a : I → ℤˣ) (x : OddSpace I) : OddSpace I :=
  (fun i => ((a i : ℤ) : ℂ) • x.1 i, x.2)

abbrev single (k : I → ℕ) (s : ℤˣ) := Subgroup.centralizer (Set.range (parameter k s))

end EllipticSource

open EllipticSource

/-- The discrete centralizer of a determinant-normalized odd real parameter. -/
def RealEllipticSourceStatement : Prop :=
  ∀ (I : Type) [Fintype I] (k : I → ℕ) (s : ℤˣ), Function.Injective k → (∀ i, 0 < k i) →
    ∃ E : (I → ℤˣ) ≃* single k s, ∀ a x, (E a).val.val x = signScale a x

namespace EllipticSource

variable {m : ℕ} {r : PairSigns m} {k : Fin m → ℕ}

def partition (r : PairSigns m) : (Fin m → ℤˣ) ≃* ((Pos r → ℤˣ) × (NegIdx r → ℤˣ)) where
  toFun a := (fun i => a i.val, fun i => a i.val)
  invFun b i := if h : r (some i) = 1 then b.1 ⟨i,h⟩ else b.2 ⟨i,h⟩
  left_inv a := by funext i; dsimp; split <;> rfl
  right_inv b := by
    apply Prod.ext
    · funext i; dsimp; rw [dite_eq_left i.property]
    · funext i; dsimp; rw [dite_eq_right i.property]
  map_mul' _ _ := rfl

def together (r : PairSigns m) (k : Fin m → ℕ) :
    (single (fun i : Pos r => k i.val) (r none) ×
      single (fun i : NegIdx r => k i.val) (-r none)) ≃* stabilizer r k where
  toFun c := ⟨(c.1.val,c.2.val),by
    rw [Subgroup.mem_centralizer_iff, Set.forall_mem_range]
    intro w
    exact Prod.ext (Subgroup.mem_centralizer_iff.mp c.1.property _ ⟨w,rfl⟩)
      (Subgroup.mem_centralizer_iff.mp c.2.property _ ⟨w,rfl⟩)⟩
  invFun g := (⟨g.val.1,by
    rw [Subgroup.mem_centralizer_iff, Set.forall_mem_range]
    intro w
    exact congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp g.property _ ⟨w,rfl⟩)⟩,
    ⟨g.val.2,by
    rw [Subgroup.mem_centralizer_iff, Set.forall_mem_range]
    intro w
    exact congrArg Prod.snd (Subgroup.mem_centralizer_iff.mp g.property _ ⟨w,rfl⟩)⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Both blocks keep the ordinary signs and fix their distinguished axes. -/
theorem signs (h : RealEllipticSourceStatement) (r : PairSigns m) (hk : StrictAnti k)
    (hp : ∀ i, 0 < k i) :
    ∃ E : (Fin m → ℤˣ) ≃* stabilizer r k, ∀ a,
      (∀ x, (E a).val.1.val x = signScale (fun i : Pos r => a i.val) x) ∧
      (∀ x, (E a).val.2.val x = signScale (fun i : NegIdx r => a i.val) x) := by
  obtain ⟨p,hp'⟩ := h (Pos r) (fun i => k i.val) (r none)
    (fun _ _ he => Subtype.ext (hk.injective he)) (fun i => hp _)
  obtain ⟨n,hn⟩ := h (NegIdx r) (fun i => k i.val) (-r none)
    (fun _ _ he => Subtype.ext (hk.injective he)) (fun i => hp _)
  exact ⟨((partition r).trans (MulEquiv.prodCongr p n)).trans (together r k),
    fun a => ⟨hp' (fun i => a i.val),hn (fun i => a i.val)⟩⟩

theorem size (h : RealEllipticSourceStatement) (r : PairSigns m) (hk : StrictAnti k)
    (hp : ∀ i, 0 < k i) : Nat.card (stabilizer r k) = 2 ^ m := by
  obtain ⟨E,_⟩ := signs h r hk hp
  rw [← Nat.card_congr E.toEquiv, Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

end EllipticSource

end Langlands.Endoscopy.Real
