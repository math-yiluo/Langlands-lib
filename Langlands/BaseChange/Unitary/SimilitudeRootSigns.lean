import Langlands.BaseChange.Unitary.SimilitudeWeylPermutation

/-! # Signs of the absolute-value parameter on the roots of a similitude group

See `SimilitudeRootSigns.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open Langlands.Group.RelativeWeyl Langlands.GeneralLinear

namespace PrincipalSeries.TorusCoordinates

variable {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G} (T : TorusCoordinates B)

theorem mu_add (χ : B.UnramifiedCharacter) (τ τ' : T.Lattice) :
    T.mu χ (τ + τ') = T.mu χ τ + T.mu χ τ' := by
  have h (u : B.borel.M) : ‖(χ.toMonoidHom u : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Units.ne_zero _)
  simp only [mu, atUniformizer, ofAdd_add, map_mul, Units.val_mul, norm_mul]
  rw [Real.log_mul (h _) (h _), add_div]

/-- The absolute-value parameter of an unramified character, as an additive map on
cocharacters. -/
def muHom (χ : B.UnramifiedCharacter) : T.Lattice →+ ℝ where
  toFun := T.mu χ
  map_zero' := by simp [mu, atUniformizer]
  map_add' := T.mu_add χ

theorem muHom_apply (χ : B.UnramifiedCharacter) (τ : T.Lattice) : T.muHom χ τ = T.mu χ τ :=
  rfl

/-- An unramified character only depends on the valuation of a torus element. -/
theorem toMonoidHom_eq_of_valuation_eq (χ : B.UnramifiedCharacter) {t t' : B.borel.M}
    (h : T.valuation t = T.valuation t') : χ.toMonoidHom t = χ.toMonoidHom t' := by
  have hk : t * t'⁻¹ ∈ B.torusLevel.subgroup := by
    rw [← T.ker_valuation, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  have h1 := MonoidHom.mem_ker.mp (χ.trivial_on_level hk)
  rwa [map_mul, map_inv, mul_inv_eq_one] at h1

theorem mu_toAdd_valuation (χ : B.UnramifiedCharacter) (t : B.borel.M) :
    T.mu χ (Multiplicative.toAdd (T.valuation t)) =
      Real.log ‖(χ.toMonoidHom t : ℂ)‖ / Real.log (T.q : ℝ) := by
  unfold mu
  rw [T.toMonoidHom_eq_of_valuation_eq χ (t := T.atUniformizer _) (t' := t)
    (by rw [atUniformizer, ofAdd_toAdd, T.valuation_uniformizer])]

/-- The Weyl elements stabilizing the absolute value of an unramified character preserve its
absolute-value parameter. -/
theorem mu_action_of_mem_absoluteStabilizer (R : RootData T) (χ : B.UnramifiedCharacter)
    {x : B.W} (hx : x ∈ χ.absoluteStabilizer) (τ : T.Lattice) :
    T.mu χ (Multiplicative.toAdd (R.action x (Multiplicative.ofAdd τ))) = T.mu χ τ := by
  have hv : R.action x (Multiplicative.ofAdd τ) =
      T.valuation (torusAction B.borel.M x (T.atUniformizer τ)) := by
    rw [R.valuation_equivariant, atUniformizer, T.valuation_uniformizer]
  have he : χ.weylCharacter x (torusAction B.borel.M x (T.atUniformizer τ)) =
      χ.toMonoidHom (T.atUniformizer τ) := by
    change χ.toMonoidHom ((torusAction B.borel.M x⁻¹ * torusAction B.borel.M x)
      (T.atUniformizer τ)) = _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have h := hx (torusAction B.borel.M x (T.atUniformizer τ))
  rw [he] at h
  rw [hv, mu_toAdd_valuation, ← h]
  rfl

end PrincipalSeries.TorusCoordinates

namespace PrincipalSeries.RootData

variable {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G} {T : TorusCoordinates B}
  (R : RootData T)

theorem root_reflection (i : Fin R.count) (τ : T.Lattice) :
    R.root i (Multiplicative.toAdd (R.action (R.reflection i) (Multiplicative.ofAdd τ))) =
      -R.root i τ := by
  rw [R.reflection_action, map_sub, map_zsmul, R.coroot_pairing, smul_eq_mul]
  ring

theorem mu_reflection (χ : B.UnramifiedCharacter) (i : Fin R.count) (τ : T.Lattice) :
    T.mu χ (Multiplicative.toAdd (R.action (R.reflection i) (Multiplicative.ofAdd τ))) =
      T.mu χ τ - R.root i τ * T.mu χ (R.coroot i) := by
  rw [R.reflection_action, ← T.muHom_apply, map_sub, map_zsmul, zsmul_eq_mul]
  rfl

end PrincipalSeries.RootData

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The involution of matrix positions: conjugate component and reversed index. -/
def indexConj (y : C.unitary.W × Fin n) : C.unitary.W × Fin n :=
  (C.unitary.bar y.1, y.2.rev)

theorem indexConj_indexConj (y : C.unitary.W × Fin n) : C.indexConj (C.indexConj y) = y :=
  Prod.ext (C.unitary.bar_involutive y.1) (Fin.rev_rev y.2)

theorem indexConj_injective : Function.Injective C.indexConj :=
  Function.LeftInverse.injective C.indexConj_indexConj

section Chart

variable [IsTopologicalRing S] [T2Space S] [NeZero n] {G : Type*} [Group G] [TopologicalSpace G]

/-- A torus chart together with a compatible matrix model coming from a homomorphism to the
similitude group. -/
structure MatrixChart (B : PrincipalSeries.BorelData G) extends C.TorusChart B where
  /-- The matrix model of the Borel data. -/
  model : B.MatrixModel n C.unitary.B
  /-- The homomorphism to the similitude group. -/
  hom : G →* C.G
  toHom_eq : ∀ g, model.toHom g = C.toPi (hom g)
  incl_eq : ∀ t : B.borel.M, ((incl t : C.T) : C.G) = hom t

/-- The matrix chart of the similitude group. -/
def fullMatrixChart (h2 : IsUnit (2 : S)) : C.MatrixChart C.principalSeriesBorel where
  toTorusChart := C.fullTorusChart
  model := C.principalSeriesMatrixModel h2
  hom := MonoidHom.id C.G
  toHom_eq _ := rfl
  incl_eq _ := rfl

/-- The matrix chart of a standard Levi subgroup. -/
def leviMatrixChart (h2 : IsUnit (2 : S)) (P : StandardLeviShape C.unitary) :
    C.MatrixChart (C.standardLeviPrincipalSeriesBorel P) where
  toTorusChart := C.leviTorusChart P
  model := C.standardLeviMatrixModel h2 P
  hom := (C.standardLevi P).subtype
  toHom_eq _ := rfl
  incl_eq _ := rfl

namespace MatrixChart

variable {C} {B : PrincipalSeries.BorelData G} (M : C.MatrixChart B)
  (Tc : PrincipalSeries.TorusCoordinates B)

theorem toHom_incl (t : B.borel.M) : M.model.toHom (t : G) = C.toPi (M.incl t) := by
  rw [M.toHom_eq, ← M.incl_eq]

theorem toPi_out (x : B.W) (s : C.unitary.W) :
    ∃ d : Fin n → (C.unitary.B s)ˣ,
      C.toPi (M.hom ((Quotient.out x : normalizer B.borel.M) : G)) s =
        Iwasawa.diagonalUnits d * permutation n (C.unitary.B s) (M.model.weylPerm x s) := by
  obtain ⟨d, hd⟩ := M.model.toHom_out x s
  exact ⟨d, (congrFun (M.toHom_eq _) s).symm.trans hd⟩

/-- The permutation of matrix positions attached to a Weyl element. -/
def weylIndexPerm (x : B.W) : Equiv.Perm (C.unitary.W × Fin n) :=
  Equiv.prodShear (Equiv.refl _) (M.model.weylPerm x)

theorem weylIndexPerm_apply (x : B.W) (z : C.unitary.W × Fin n) :
    M.weylIndexPerm x z = (z.1, M.model.weylPerm x z.1 z.2) :=
  rfl

theorem weylIndexPerm_indexConj (x : B.W) (z : C.unitary.W × Fin n) :
    M.weylIndexPerm x (C.indexConj z) = C.indexConj (M.weylIndexPerm x z) := by
  rw [weylIndexPerm_apply, weylIndexPerm_apply]
  exact Prod.ext rfl (perm_bar_rev (M.toPi_out x) z.1 z.2)

open Classical in
/-- The cocharacter whose orders are the indicator of a position minus the indicator of the
conjugate position. -/
def basisVector (z : C.unitary.W × Fin n) : Tc.Lattice :=
  Classical.choose (M.exists_latticeOrd_eq Tc fun w i => if (w, i) = z then 1 else 0)

open Classical in
theorem latticeOrd_basisVector (z : C.unitary.W × Fin n) (w : C.unitary.W) (i : Fin n) :
    M.latticeOrd Tc w i (M.basisVector Tc z) =
      (if (w, i) = z then 1 else 0) - (if C.indexConj (w, i) = z then 1 else 0) :=
  Classical.choose_spec (M.exists_latticeOrd_eq Tc fun w i => if (w, i) = z then 1 else 0) w i

theorem basisVector_indexConj (z : C.unitary.W × Fin n) :
    M.basisVector Tc (C.indexConj z) = -M.basisVector Tc z := by
  classical
  apply M.latticeOrd_injective Tc
  intro w i
  rw [map_neg, M.latticeOrd_basisVector, M.latticeOrd_basisVector]
  have h1 : (w, i) = C.indexConj z ↔ C.indexConj (w, i) = z :=
    ⟨fun h => by rw [h, indexConj_indexConj], fun h => by rw [← h, indexConj_indexConj]⟩
  have h2 : C.indexConj (w, i) = C.indexConj z ↔ (w, i) = z := C.indexConj_injective.eq_iff
  simp only [h1, h2]
  ring

theorem basisVector_eq_zero {z : C.unitary.W × Fin n} (hz : C.indexConj z = z) :
    M.basisVector Tc z = 0 := by
  have h := M.basisVector_indexConj Tc z
  rw [hz] at h
  funext k
  have hk := congrFun h k
  simp only [Pi.neg_apply] at hk
  simp only [Pi.zero_apply]
  omega

/-- The Weyl action moves the basis cocharacters along the permutation of positions. -/
theorem action_basisVector (R : PrincipalSeries.RootData Tc) (x : B.W)
    (z : C.unitary.W × Fin n) :
    Multiplicative.toAdd (R.action x (Multiplicative.ofAdd (M.basisVector Tc z))) =
      M.basisVector Tc (M.weylIndexPerm x z) := by
  classical
  apply M.latticeOrd_injective Tc
  intro w i
  obtain ⟨j, rfl⟩ := (M.model.weylPerm x w).surjective i
  rw [M.latticeOrd_action M.model M.toHom_incl R x, M.latticeOrd_basisVector,
    M.latticeOrd_basisVector]
  have e1 : ((w, M.model.weylPerm x w j) : C.unitary.W × Fin n) = M.weylIndexPerm x (w, j) :=
    rfl
  have e2 : C.indexConj (w, M.model.weylPerm x w j) = M.weylIndexPerm x (C.indexConj (w, j)) := by
    rw [e1, weylIndexPerm_indexConj]
  rw [e2, e1]
  simp only [Equiv.apply_eq_iff_eq]

/-- The absolute-value parameter at the basis cocharacter of a position. -/
def lambda (χ : B.UnramifiedCharacter) (z : C.unitary.W × Fin n) : ℝ :=
  Tc.mu χ (M.basisVector Tc z)

theorem lambda_indexConj (χ : B.UnramifiedCharacter) (z : C.unitary.W × Fin n) :
    M.lambda Tc χ (C.indexConj z) = -M.lambda Tc χ z := by
  rw [lambda, lambda, basisVector_indexConj, ← Tc.muHom_apply, map_neg]
  rfl

theorem lambda_weylIndexPerm (R : PrincipalSeries.RootData Tc) (χ : B.UnramifiedCharacter)
    {x : B.W} (hx : x ∈ χ.absoluteStabilizer) (z : C.unitary.W × Fin n) :
    M.lambda Tc χ (M.weylIndexPerm x z) = M.lambda Tc χ z := by
  rw [lambda, ← M.action_basisVector Tc R, Tc.mu_action_of_mem_absoluteStabilizer R χ hx]
  rfl

section Pairing

variable [Fintype C.unitary.W]

/-- The pairing of an integer function on cocharacters with the absolute-value parameters of the
positions. -/
def rootPairing (χ : B.UnramifiedCharacter) (f : Tc.Lattice → ℤ) : ℝ :=
  ∑ z : C.unitary.W × Fin n, (f (M.basisVector Tc z) : ℝ) * M.lambda Tc χ z

theorem rootPairing_congr_add (χ : B.UnramifiedCharacter) {f g h : Tc.Lattice → ℤ}
    (hfgh : ∀ τ, f τ = g τ + h τ) :
    M.rootPairing Tc χ f = M.rootPairing Tc χ g + M.rootPairing Tc χ h := by
  simp only [rootPairing, hfgh, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem rootPairing_two_mul (χ : B.UnramifiedCharacter) (f : Tc.Lattice → ℤ) :
    M.rootPairing Tc χ (fun τ => 2 * f τ) = 2 * M.rootPairing Tc χ f := by
  simp only [rootPairing, Int.cast_mul, Int.cast_ofNat, Finset.mul_sum, mul_assoc]

theorem rootPairing_latticeOrd (χ : B.UnramifiedCharacter) (y : C.unitary.W × Fin n) :
    M.rootPairing Tc χ (M.latticeOrd Tc y.1 y.2) = 2 * M.lambda Tc χ y := by
  classical
  have h (z : C.unitary.W × Fin n) :
      ((M.latticeOrd Tc y.1 y.2 (M.basisVector Tc z) : ℤ) : ℝ) * M.lambda Tc χ z =
        (if y = z then M.lambda Tc χ z else 0) -
          (if C.indexConj y = z then M.lambda Tc χ z else 0) := by
    rw [M.latticeOrd_basisVector, Prod.mk.eta]
    split_ifs <;> push_cast <;> ring
  simp only [rootPairing, h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, lambda_indexConj]
  ring

theorem rootPairing_entryWeight (χ : B.UnramifiedCharacter)
    (e : C.unitary.W × Fin n × Fin n) :
    M.rootPairing Tc χ (C.entryWeight Tc M.incl e) =
      2 * (M.lambda Tc χ (e.1, e.2.1) - M.lambda Tc χ (e.1, e.2.2)) := by
  have h1 := M.rootPairing_latticeOrd Tc χ (e.1, e.2.1)
  have h2 := M.rootPairing_latticeOrd Tc χ (e.1, e.2.2)
  have h : M.rootPairing Tc χ (M.latticeOrd Tc e.1 e.2.1) =
      M.rootPairing Tc χ (C.entryWeight Tc M.incl e) +
        M.rootPairing Tc χ (M.latticeOrd Tc e.1 e.2.2) :=
    M.rootPairing_congr_add Tc χ fun τ => by
      change _ = (M.latticeOrd Tc e.1 e.2.1 τ - M.latticeOrd Tc e.1 e.2.2 τ) + _
      ring
  rw [h1, h2] at h
  linarith

/-- The pairing of a root is half the product of the parameter at its coroot and a sum of
squares. -/
theorem two_mul_rootPairing (R : PrincipalSeries.RootData Tc) (χ : B.UnramifiedCharacter)
    (i : Fin R.count) :
    2 * M.rootPairing Tc χ (R.root i) =
      Tc.mu χ (R.coroot i) * ∑ z, ((R.root i (M.basisVector Tc z) : ℤ) : ℝ) ^ 2 := by
  have hroot (z : C.unitary.W × Fin n) :
      R.root i (M.basisVector Tc (M.weylIndexPerm (R.reflection i) z)) =
        -R.root i (M.basisVector Tc z) := by
    rw [← M.action_basisVector Tc R, R.root_reflection]
  have hlam (z : C.unitary.W × Fin n) :
      M.lambda Tc χ (M.weylIndexPerm (R.reflection i) z) =
        M.lambda Tc χ z - R.root i (M.basisVector Tc z) * Tc.mu χ (R.coroot i) := by
    rw [lambda, ← M.action_basisVector Tc R, R.mu_reflection]
    rfl
  have hsum : M.rootPairing Tc χ (R.root i) =
      ∑ z, ((R.root i (M.basisVector Tc (M.weylIndexPerm (R.reflection i) z)) : ℤ) : ℝ) *
        M.lambda Tc χ (M.weylIndexPerm (R.reflection i) z) :=
    (Equiv.sum_comp (M.weylIndexPerm (R.reflection i))
      (fun z => ((R.root i (M.basisVector Tc z) : ℤ) : ℝ) * M.lambda Tc χ z)).symm
  simp only [hroot, hlam, Int.cast_neg] at hsum
  have hexp : ∑ z : C.unitary.W × Fin n, -((R.root i (M.basisVector Tc z) : ℤ) : ℝ) *
        (M.lambda Tc χ z - (R.root i (M.basisVector Tc z) : ℝ) * Tc.mu χ (R.coroot i)) =
      -M.rootPairing Tc χ (R.root i) +
        Tc.mu χ (R.coroot i) * ∑ z, ((R.root i (M.basisVector Tc z) : ℤ) : ℝ) ^ 2 := by
    rw [rootPairing, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  linarith

end Pairing

/-- A cocharacter whose orders strictly decrease along each component. -/
theorem exists_height : ∃ τ0 : Tc.Lattice, ∀ w i, M.latticeOrd Tc w i τ0 = (i.rev : ℤ) - i := by
  obtain ⟨τ, hτ⟩ := M.exists_latticeOrd_eq Tc fun _ i => -(i : ℤ)
  exact ⟨τ, fun w i => by rw [hτ]; ring⟩

variable (R : PrincipalSeries.RootData Tc) {P : Option (StandardLeviShape C.unitary)}

/-- Every root is the weight of a positive matrix entry. -/
theorem exists_entry_root (hR : C.HasMatrixRootData Tc R M.incl P) (i : Fin R.count) :
    ∃ e, C.IsPositiveEntry P e ∧ ⇑(R.root i) = C.entryWeight Tc M.incl e := by
  classical
  let _ : Fintype C.unitary.W := Fintype.ofFinite _
  obtain ⟨degree, -, -, -, hcount⟩ := hR
  have hpos := R.positive_degree i
  have h := (hcount i).1
  have hne : (∑ e ∈ (Finset.univ.filter (C.IsPositiveEntry P)).filter
      (fun e => ⇑(R.root i) = C.entryWeight Tc M.incl e), degree e.1) ≠ 0 := by
    rw [h]
    omega
  obtain ⟨e, he, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.mem_filter, Finset.mem_filter] at he
  exact ⟨e, he.1.2, he.2⟩

/-- Under antidominance every root pairs nonnegatively with the position parameters. -/
theorem rootPairing_root_nonneg [Fintype C.unitary.W] (hR : C.HasMatrixRootData Tc R M.incl P)
    (χ : B.UnramifiedCharacter) (hχ : R.IsAntidominant χ) (i : Fin R.count) :
    0 ≤ M.rootPairing Tc χ (R.root i) := by
  obtain ⟨τ0, hτ0⟩ := M.exists_height Tc
  have hh (j : Fin R.count) : 0 < R.root j τ0 := by
    obtain ⟨e, he, hej⟩ := M.exists_entry_root Tc R hR j
    rw [hej]
    change 0 < M.latticeOrd Tc e.1 e.2.1 τ0 - M.latticeOrd Tc e.1 e.2.2 τ0
    rw [hτ0, hτ0]
    have h1 := Fin.val_rev e.2.1
    have h2 := Fin.val_rev e.2.2
    have h3 : (e.2.1 : ℕ) < e.2.2 := he.1
    omega
  suffices H : ∀ N : ℕ, ∀ j, R.root j τ0 ≤ N → 0 ≤ M.rootPairing Tc χ (R.root j) from
    H _ i (Int.self_le_toNat _)
  intro N
  induction N with
  | zero =>
    intro j hj
    have := hh j
    omega
  | succ N ih =>
    intro j hj
    by_cases hs : j ∈ R.simple
    · have h2 := M.two_mul_rootPairing Tc R χ j
      have hμ := hχ j hs
      have hN : 0 ≤ ∑ z, ((R.root j (M.basisVector Tc z) : ℤ) : ℝ) ^ 2 :=
        Finset.sum_nonneg fun z _ => sq_nonneg _
      nlinarith [mul_nonneg hμ hN]
    · rw [R.simple_iff, not_not] at hs
      obtain ⟨a, b, hab⟩ := hs
      have hsplit (τ : Tc.Lattice) : R.root j τ = R.root a τ + R.root b τ := by
        rw [hab]
        rfl
      rw [M.rootPairing_congr_add Tc χ hsplit]
      have ha := hh a
      have hb := hh b
      have hj' := hsplit τ0
      exact add_nonneg (ih a (by omega)) (ih b (by omega))

/-- Under antidominance the position parameters decrease along every positive entry. -/
theorem lambda_le_of_isPositiveEntry (hR : C.HasMatrixRootData Tc R M.incl P)
    (χ : B.UnramifiedCharacter) (hχ : R.IsAntidominant χ) {e : C.unitary.W × Fin n × Fin n}
    (he : C.IsPositiveEntry P e) :
    M.lambda Tc χ (e.1, e.2.2) ≤ M.lambda Tc χ (e.1, e.2.1) := by
  classical
  let _ : Fintype C.unitary.W := Fintype.ofFinite _
  have hnn := M.rootPairing_root_nonneg Tc R hR χ hχ
  have hw := M.rootPairing_entryWeight Tc χ e
  obtain ⟨degree, -, hex, -, -⟩ := hR
  obtain ⟨i, hi⟩ := hex e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  rcases hi with hi | ⟨f, -, hi⟩
  · have h := hnn i
    rw [hi, hw] at h
    linarith
  · have h := hnn i
    have h2 : M.rootPairing Tc χ (R.root i) =
        2 * M.rootPairing Tc χ (C.entryWeight Tc M.incl e) := by
      rw [← rootPairing_two_mul]
      congr 1
      funext τ
      exact hi τ
    rw [h2, hw] at h
    linarith

end MatrixChart

end Chart

end SimilitudeModel

end Langlands.BaseChange.Unitary
