import Langlands.Endoscopy.Real.RealEllipticCrossStatement

/-! # Slicing the elliptic sum by symplectic conjugacy -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes EllipticSum EllipticDiscriminant
  EllipticConnected EllipticPairing EllipticCompound EllipticCross
open EllipticDenominator (product product_congr product_ne_zero_iff product_pull_ne_zero)

namespace EllipticPlanes.SignedOrder

variable {m : ℕ}

/-- The inverse order, carrying the reversal bits back to the old indexing. -/
def reverse (w : SignedOrder m) : SignedOrder m :=
  (w.1.symm, fun i => w.2 (w.1.symm i))

theorem reverse_reverse (w : SignedOrder m) : w.reverse.reverse = w := by
  simp [reverse]

theorem reverse_compose (w v : SignedOrder m) :
    (w.compose v).reverse = v.reverse.compose w.reverse := by
  apply Prod.ext
  · rfl
  · funext i
    simp [reverse, compose, Bool.xor_comm]

theorem reverse_signs {r : PairSigns m} {w : SignedOrder m} (h : w.pullSigns r = r) :
    w.reverse.pullSigns r = r := by
  funext i
  cases i with
  | none => rfl
  | some i =>
    have he := congrFun h (some (w.1.symm i))
    change r (some (w.1 (w.1.symm i))) = _ at he
    rw [Equiv.apply_symm_apply] at he
    exact he.symm

theorem matches_compose {a b c : Points m} {w v : SignedOrder m}
    (hv : v.Matches a b) (hw : w.Matches b c) : (w.compose v).Matches a c := by
  intro i
  rw [hv, hw]
  change oriented (oriented (c (some (w.1 (v.1 i)))) (w.2 (v.1 i))) (v.2 i) =
    oriented (c (some (w.1 (v.1 i)))) (xor (w.2 (v.1 i)) (v.2 i))
  cases w.2 (v.1 i) <;> cases v.2 i <;> simp [oriented]

end EllipticPlanes.SignedOrder

namespace EllipticSliced

variable {m : ℕ} {r t : PairSigns m}

abbrev Vectors (m : ℕ) := Axes m → ℂ

/-- The alternating form in the two isotropic halves. -/
def alternating (x y : Vectors m) : ℂ :=
  ∑ i : Fin m, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i))

/-- Conjugacy over the complex numbers by a symplectic map preserving the two blocks. -/
def Conjugate (r : PairSigns m) (a b : Points m) : Prop :=
  ∃ g : Vectors m ≃ₗ[ℂ] Vectors m,
    (∀ x y, alternating (g x) (g y) = alternating x y) ∧
    (∀ i j, block r i ≠ block r j → g (Pi.single j 1) i = 0) ∧
    ∀ x i, g (fun j => (weight a j).val * x j) i = (weight b i).val * g x i

/-- The ordinary torus tuple in the chamber given by the signed order. -/
abbrev tuple (u : CompactElliptic m) (w : SignedOrder m) := includeCircle m (w.pullCircle u)

theorem tuple_matches (u : CompactElliptic m) (w : SignedOrder m) :
    w.Matches (tuple u w) (includeCircle m u) := by
  rw [tuple, ← w.pull_includeCircle]
  exact w.matches_pull _

theorem simple {u : CompactElliptic m} (hu : Function.Injective (eigenvalues (includeCircle m u)))
    (w : SignedOrder m) : Function.Injective (eigenvalues (tuple u w)) :=
  (product_ne_zero_iff _).mp (product_pull_ne_zero u hu w)

/-- Inverting a section for the sign orbit gives representatives modulo right multiplication. -/
def rep (c : Section r) (z : Assignments r) := (c.rep z).reverse

def reversed (r : PairSigns m) : Stabilizer r ≃ Stabilizer r where
  toFun v := ⟨v.val.reverse, SignedOrder.reverse_signs v.property⟩
  invFun v := ⟨v.val.reverse, SignedOrder.reverse_signs v.property⟩
  left_inv _ := Subtype.ext (SignedOrder.reverse_reverse _)
  right_inv _ := Subtype.ext (SignedOrder.reverse_reverse _)

theorem decomposition (h : RealEllipticWeylSumStatement) (c : Section r) :
    Function.Bijective (fun x : Assignments r × Stabilizer r => (rep c x.1).compose x.2.val) := by
  let f := fun x : Assignments r × Stabilizer r => x.2.val.compose (c.rep x.1)
  let i := (Equiv.refl (Assignments r)).prodCongr (reversed r)
  have hr : Function.Involutive (SignedOrder.reverse (m := m)) := SignedOrder.reverse_reverse
  have he : (fun x : Assignments r × Stabilizer r => (rep c x.1).compose x.2.val) =
      SignedOrder.reverse ∘ f ∘ i := by
    funext x
    change (rep c x.1).compose x.2.val = (x.2.val.reverse.compose (c.rep x.1)).reverse
    rw [SignedOrder.reverse_compose, SignedOrder.reverse_reverse]
    rfl
  rw [he]
  exact hr.bijective.comp ((Section.bijective h c).comp i.bijective)

theorem right_sum (h : RealEllipticWeylSumStatement) (c : Section r) (f : SignedOrder m → ℂ) :
    ∑ w, f w = ∑ z, ∑ v : Stabilizer r, f ((rep c z).compose v.val) := by
  let e := Equiv.ofBijective _ (decomposition h c)
  rw [← Fintype.sum_prod_type' (fun z (v : Stabilizer r) => f ((rep c z).compose v.val))]
  exact (Equiv.sum_comp e f).symm

end EllipticSliced

open EllipticSliced

/-- Symplectic conjugacy in the regular elliptic slice is exactly signed matching within blocks. -/
def RealEllipticSlicedStatement : Prop :=
  ∀ (m : ℕ) (r : PairSigns m) (a b : Points m), Function.Injective (eigenvalues a) →
    (Conjugate r a b ↔ ∃ v : Stabilizer r, v.val.Matches a b)

namespace EllipticSliced

variable {m : ℕ} {s t r : PairSigns m} {u : CompactElliptic m}

theorem orbit (hs : RealEllipticSlicedStatement) (r : PairSigns m)
    (hu : Function.Injective (eigenvalues (includeCircle m u))) (w w' : SignedOrder m) :
    Conjugate r (tuple u w') (tuple u w) ↔ ∃ v : Stabilizer r, w' = w.compose v.val := by
  rw [hs m r _ _ (simple hu w')]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, (tuple_matches u w').unique (SignedOrder.matches_compose hv (tuple_matches u w)) hu⟩
  · rintro ⟨v, rfl⟩
    refine ⟨v, fun i => ?_⟩
    change Circle.toUnits ((w.compose v.val).pullCircle u (some i)) = _
    rw [w.pullCircle_compose v.val u i]
    have hm := v.val.matches_pull (tuple u w) i
    rw [tuple, v.val.pull_includeCircle] at hm
    exact hm

theorem classes (hs : RealEllipticSlicedStatement) (hw : RealEllipticWeylSumStatement)
    (c : Section r) (hu : Function.Injective (eigenvalues (includeCircle m u))) (w : SignedOrder m) :
    ∃! z, Conjugate r (tuple u w) (tuple u (rep c z)) := by
  obtain ⟨⟨z,v⟩, hv⟩ := (decomposition hw c).2 w
  refine ⟨z, (orbit hs r hu _ _).mpr ⟨v, hv.symm⟩, fun z' hz' => ?_⟩
  obtain ⟨v', hv'⟩ := (orbit hs r hu _ _).mp hz'
  exact congrArg Prod.fst ((decomposition hw c).1 (a₁ := (z', v')) (a₂ := (z, v))
    (hv'.symm.trans hv.symm))

/-- The torus character after taking the reciprocal of the inverse-parameter pairing. -/
def characterTerm (b : Half m → ℕ) (w : SignedOrder m) (x : CompactElliptic m) : ℂ :=
  (ellipticCharacter b (w.pullCircle x)).val / product (tuple x w)

def realSum (c : Section t) (s r : PairSigns m) (b : Half m → ℕ)
    (x : Stabilizer t → CompactElliptic m) : ℂ :=
  (-1 : ℂ) ^ halfDim m * ∑ z : Assignments t, (signLabel m (z.val / s) r).val *
    ∑ v : Stabilizer t, characterTerm b (c.rep z) (x v)

def connectedTerm (r : PairSigns m) (b : Half m → ℕ) (u : CompactElliptic m)
    (w : SignedOrder m) : ℂ :=
  (ellipticCharacter (b + shift r) (w.pullCircle u)).val / chamberDet r (tuple u w)

def relatedSum (c : Section r) (D : SignedOrder m → ℂ) (b : Half m → ℕ)
    (u : CompactElliptic m) : ℂ :=
  (-1 : ℂ) ^ qH r * ∑ z, D (rep c z) *
    ∑ v : Stabilizer r, connectedTerm r b u ((rep c z).compose v.val)

theorem character_compose {b : Half m → ℕ} (hb : b none = 0)
    (v w : SignedOrder m) {x : CompactElliptic m}
    (hx : ∀ i, x (some i) = v.pullCircle u (some i)) :
    characterTerm b w x = characterTerm b (v.compose w) u := by
  have hw (i : Fin m) : w.pullCircle x (some i) = (v.compose w).pullCircle u (some i) := by
    rw [v.pullCircle_compose w u i]
    unfold SignedOrder.pullCircle
    rw [show w.index (some i) = some (w.1 i) from rfl, hx]
    rfl
  have ha : product (tuple x w) = product (tuple u (v.compose w)) :=
    product_congr fun i => congrArg Circle.toUnits (hw i)
  rw [characterTerm, characterTerm, character_congr hb hw, ha]

theorem expand_real (hw : RealEllipticWeylSumStatement)
    (c : Section t) (s r : PairSigns m) (b : Half m → ℕ) (hb : b none = 0)
    (x : Stabilizer t → CompactElliptic m)
    (hx : ∀ v i, x v (some i) = v.val.pullCircle u (some i)) :
    realSum c s r b x = (-1 : ℂ) ^ halfDim m *
      ∑ w : SignedOrder m, (signLabel m (w.pullSigns t / s) r).val * characterTerm b w u := by
  rw [Section.sum hw c, realSum]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [character_compose hb _ _ (hx v), SignedOrder.pullSigns_compose, v.property, c.signs]

theorem expand_related (hw : RealEllipticWeylSumStatement)
    (c : Section r) (s t : PairSigns m) (b : Half m → ℕ) (u : CompactElliptic m) :
    relatedSum c (blockFactor s t r u) b u = (-1 : ℂ) ^ qH r *
      ∑ w, blockFactor s t r u w * connectedTerm r b u w := by
  rw [right_sum hw c, relatedSum]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [blockFactor_stable]

private theorem cancel_products {D H R M : ℂ} (hD : D ≠ 0) (hH : H ≠ 0) (hR : R ≠ 0)
    (h : D * M = H * R) (B L c : ℂ) :
    c * (L * (B / D)) = c * L / R * (B * M / H) := by
  have hm : M = H * R / D := (eq_div_iff hD).mpr (by rw [mul_comm M D, h])
  rw [hm]
  field_simp

theorem compare_term (hc : RealEllipticConnectedStatement) (h : RealEllipticCrossStatement)
    (s t r : PairSigns m) (b : Half m → ℕ) (hu : Function.Injective (eigenvalues (includeCircle m u)))
    (w : SignedOrder m) :
    (-1 : ℂ) ^ (positive r * negative r) *
      ((signLabel m (w.pullSigns t / s) r).val * characterTerm b w u) =
      blockFactor s t r u w * connectedTerm r b u w := by
  have hr := simple hu w
  rw [characterTerm, connectedTerm, (hc m r _).1, character_shift, Units.val_mul, blockFactor]
  exact cancel_products (product_pull_ne_zero u hu w) (regular r hr) (cross_ne_zero h r hr)
    (h m r (tuple u w)) _ _ _

theorem compare_sums (hw : RealEllipticWeylSumStatement) (hc : RealEllipticConnectedStatement)
    (h : RealEllipticCrossStatement) (c : Section t) (c' : Section r)
    (s : PairSigns m) (b : Half m → ℕ) (hb : b none = 0)
    (hu : Function.Injective (eigenvalues (includeCircle m u))) (x : Stabilizer t → CompactElliptic m)
    (hx : ∀ v i, x v (some i) = v.val.pullCircle u (some i)) :
    realSum c s r b x = relatedSum c' (blockFactor s t r u) b u := by
  have hdim : halfDim m = positive r * negative r + qH r := by
    have he := halfDim_add (positive r) (negative r)
    rw [rank] at he
    exact he
  rw [expand_real hw c s r b hb x hx, expand_related hw, hdim, pow_add, mul_comm _ ((-1 : ℂ) ^ qH r),
    mul_assoc, Finset.mul_sum _ _ ((-1 : ℂ) ^ (positive r * negative r))]
  congr 1
  exact Finset.sum_congr rfl fun w _ => compare_term hc h s t r b hu w

/-- The two slices, for real representatives and compatible complex lifts. -/
theorem comparison (hs : RealEllipticSlicedStatement) (hw : RealEllipticWeylSumStatement)
    (hc : RealEllipticConnectedStatement) (hg : RealEllipticDiscriminantStatement)
    (hd : RealEllipticDenominatorStatement) (h : RealEllipticCrossStatement)
    {Y : Type*} [CommGroup Y] [TopologicalSpace Y] {π : Y →ₜ* (Fin m → Circle)}
    {P : Pairing m} (hP : Normalized P) {e : Dual π ≃* (Lifted π →ₜ* ℂˣ)}
    (he : ∀ d, e (project π d) = EllipticCompound.restrict π P d)
    (τ : Y →ₜ* ℂˣ) (c : Section t) (c' : Section r) (b : Half m → ℕ) (hb : b none = 0)
    {d : ℝˣ} {a : Chart d s} {f : Chart d t} (E : ComplexChart a) (F : ComplexChart f)
    {δ : full m d} (hδ : F.Realizes δ u)
    (hu : Function.Injective (eigenvalues (includeCircle m u)))
    (n : Stabilizer t → special m d) (x : Stabilizer t → CompactElliptic m)
    (hx : ∀ v, F.HasOrder (n v).val v.val ∧ F.Realizes ((n v).val⁻¹ * δ * (n v).val) (x v))
    (l : SignedOrder m → full m (complexUnit d)) (hl : ∀ w, ∃ y, l w = E.lift w * E.rotate y)
    (p : SignedOrder m → compatible π) (hp : ∀ w, E.Represents F (E.transition F * l w) u (p w).val.1)
    (hτ : ∀ w, τ (p w).val.2 = ellipticCharacter (b + shift r) (w.pullCircle u)) :
    ∃ g : ∀ w, Stable (tuple u w),
      (∀ w, ∃! z, Conjugate r (tuple u w) (tuple u (rep c' z))) ∧
      (∀ w w', Conjugate r (tuple u w') (tuple u w) →
        factor e τ r b (p w') (g w') = factor e τ r b (p w) (g w)) ∧
      realSum c s r b x = relatedSum c' (fun w => factor e τ r b (p w) (g w)) b u := by
  have hfac (w) := factor_eq hc hg hd h hP he τ r b hb E F w (hl w) hu (p w) (hp w) (hτ w)
  choose g hfactor using hfac
  refine ⟨g, classes hs hw c' hu, ?_, ?_⟩
  · intro w w' hcj
    obtain ⟨v, rfl⟩ := (orbit hs r hu w w').mp hcj
    rw [hfactor, hfactor, blockFactor_stable]
  · rw [funext hfactor]
    exact compare_sums hw hc h c c' s b hb hu x
      (fun v => conjugate_coordinates F hδ (hx v).1 (hx v).2)

abbrev Ordinary (m : ℕ) := Fin m → Circle

def identity (m : ℕ) : Ordinary m →ₜ* (Fin m → Circle) := ContinuousMonoidHom.id _

/-- The connected torus character for the identity lift of the ordinary circles. -/
def connectedCharacter (r : PairSigns m) (b : Half m → ℕ) : Ordinary m →ₜ* ℂˣ :=
  pull (identity m) (frequency r (b + shift r)).2

def canonical (s t : PairSigns m) (u : CompactElliptic m) (w : SignedOrder m) :
    compatible (identity m) :=
  ⟨(representative m (w.pullSigns t / s, w.pullCircle u), fun i => w.pullCircle u (some i)),
    fun _ => rfl⟩

theorem connectedCharacter_apply (s t r : PairSigns m) (b : Half m → ℕ) (hb : b none = 0)
    (u : CompactElliptic m) (w : SignedOrder m) :
    connectedCharacter r b (canonical s t u w).val.2 =
      ellipticCharacter (b + shift r) (w.pullCircle u) := by
  change (∏ i : Fin m, Circle.toUnits (w.pullCircle u (some i)) ^ ((↑((b + shift r) (some i))) : ℤ)) =
    ∏ i : Option (Fin m), Circle.toUnits (w.pullCircle u i) ^ (b + shift r) i
  rw [Fintype.prod_option, show (b + shift r) none = 0 by rw [Pi.add_apply, hb]; rfl,
    pow_zero, one_mul]
  simp only [zpow_natCast]

/-- For the identity lift the comparison needs no choices of cycle or connected character. -/
theorem identity_comparison (hs : RealEllipticSlicedStatement) (hw : RealEllipticWeylSumStatement)
    (hc : RealEllipticConnectedStatement) (hg : RealEllipticDiscriminantStatement)
    (hd : RealEllipticDenominatorStatement) (h : RealEllipticCrossStatement)
    (hp : RealEllipticPairingStatement) (ht : RealEllipticCompoundStatement.{0})
    (ho : RealEllipticWeylStatement)
    (c : Section t) (c' : Section r) (b : Half m → ℕ) (hb : b none = 0)
    {d : ℝˣ} {a : Chart d s} {f : Chart d t} (E : ComplexChart a) (F : ComplexChart f)
    {δ : full m d} (hδ : F.Realizes δ u)
    (hu : Function.Injective (eigenvalues (includeCircle m u))) :
    ∃ (P : Pairing m) (e : Dual (identity m) ≃* (Lifted (identity m) →ₜ* ℂˣ))
      (n : Stabilizer t → special m d) (x : Stabilizer t → CompactElliptic m)
      (g : ∀ w, Stable (tuple u w)),
      Normalized P ∧ (∀ d, e (project (identity m) d) = EllipticCompound.restrict (identity m) P d) ∧
      (∀ v, F.HasOrder (n v).val v.val ∧ F.Realizes ((n v).val⁻¹ * δ * (n v).val) (x v)) ∧
      (∀ w, ∃! z, Conjugate r (tuple u w) (tuple u (rep c' z))) ∧
      realSum c s r b x = relatedSum c' (fun w =>
        factor e (connectedCharacter r b) r b (canonical s t u w) (g w)) b u := by
  obtain ⟨P, hP, _⟩ := (hp m).1
  obtain ⟨e, he⟩ := ht m (Ordinary m) (identity m) P hP
  obtain ⟨n, x, hx⟩ := representatives F ho hδ
  have hl (w : SignedOrder m) : ∃ y, E.lift w = E.lift w * E.rotate y := ⟨1, by simp⟩
  have hrep (w : SignedOrder m) :
      E.Represents F (E.transition F * E.lift w) u (canonical s t u w).val.1 := by
    simpa only [canonical, map_one, mul_one, div_one] using E.represents_lift F w u 1
  obtain ⟨g, hclasses, _, hsum⟩ := comparison hs hw hc hg hd h hP he (connectedCharacter r b)
    c c' b hb E F hδ hu n x hx E.lift hl (canonical s t u) hrep (connectedCharacter_apply s t r b hb u)
  exact ⟨P, e, n, x, g, hP, he, hx, hclasses, hsum⟩

end EllipticSliced

end Langlands.Endoscopy.Real
