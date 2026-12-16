import Langlands.Endoscopy.Real.RealTorusLiftStatement

/-! # Centralizer comparison for the real elliptic torus -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil Parameter

variable {m : ℕ}

/-- The independent signs on the hyperbolic pairs. -/
abbrev PairSigns (m : ℕ) := Half m → ℤˣ

/-- Include the signs in the complex torus. -/
def ellipticSigns (m : ℕ) : PairSigns m →* EllipticDual m where
  toFun s i := Units.map (Int.castRingHom ℂ).toMonoidHom (s i)
  map_one' := by funext i; exact map_one (Units.map (Int.castRingHom ℂ).toMonoidHom)
  map_mul' s t := by funext i; exact map_mul (Units.map (Int.castRingHom ℂ).toMonoidHom) _ _

theorem ellipticSigns_injective (m : ℕ) : Function.Injective (ellipticSigns m) := by
  intro s t h
  funext i
  apply Units.ext
  apply Int.cast_injective (α := ℂ)
  exact congrArg Units.val (congrFun h i)

theorem ellipticSigns_inv (s : PairSigns m) : (ellipticSigns m s)⁻¹ = ellipticSigns m s := by
  rw [← map_inv]
  apply congrArg
  funext i
  change (s i)⁻¹ = s i
  rcases Int.units_eq_one_or (s i) with h|h <;> simp [h]

theorem ellipticSigns_outer (s : PairSigns m) :
    ellipticOuter m (SemidirectProduct.inl (ellipticSigns m s)) =
      SemidirectProduct.inl (ellipticSigns m s) := by
  refine SemidirectProduct.ext ?_ rfl
  funext i
  cases i with
  | some i => rfl
  | none => exact congrFun (ellipticSigns_inv s) none

theorem ellipticSigns_range (t : EllipticDual m) :
    t⁻¹ = t ↔ ∃! s, ellipticSigns m s = t := by
  constructor
  · intro h
    have ht (i : Half m) : ∃ s : ℤˣ, ((s : ℤ) : ℂ) = (t i).val := by
      have hs : (t i).val ^ 2 = 1 := by
        rw [sq, ← Units.val_mul]
        have hh : (t i)⁻¹ = t i := congrFun h i
        rw [show t i * t i = 1 by simpa only [hh] using inv_mul_cancel (t i)]
        rfl
      rcases sq_eq_one_iff.mp hs with he | he
      · exact ⟨1, by simp [he]⟩
      · exact ⟨-1, by simp [he]⟩
    choose s hs using ht
    have he : ellipticSigns m s = t := funext fun i => Units.ext (hs i)
    exact ⟨s, he, fun l hl => ellipticSigns_injective m (hl.trans he.symm)⟩
  · rintro ⟨s, rfl, _⟩
    exact ellipticSigns_inv s

/-- Commuting with the lift of `j` forces the whole torus centralizer,
independently of the exponents of the section. -/
theorem elliptic_centralizes_iff (b : Half m → ℕ) (t : EllipticDual m) :
    (∀ w, SemidirectProduct.inl t * ellipticSection b w =
      ellipticSection b w * SemidirectProduct.inl t) ↔ ∃! s, ellipticSigns m s = t := by
  rw [← ellipticSigns_range]
  have he (w : RealWeil) : SemidirectProduct.inl t * ellipticSection b w =
      ellipticSection b w * SemidirectProduct.inl t ↔ ellipticAction m w t = t := by
    rw [SemidirectProduct.ext_iff]
    change (t * (ellipticSection b w).left = (ellipticSection b w).left * ellipticAction m w t ∧
        1 * w = w * 1) ↔ _
    rw [one_mul, mul_one, eq_self_iff_true, and_true, mul_comm t, mul_right_inj, eq_comm]
  simp only [he]
  constructor
  · exact fun ht => ht j
  · intro ht w
    rw [ellipticAction_apply, ht, ite_self]

variable {χ : RealWeil →* ℤˣ} {f : EllipticLift m χ}

/-- The actual map on the torus in the dual group. -/
noncomputable def IsEllipticLift.dualMap (hf : IsEllipticLift f) : EllipticDual m →* dual m where
  toFun t := (f (SemidirectProduct.inl t)).left
  map_one' := by simp
  map_mul' a b := by rw [map_mul, map_mul, SemidirectProduct.mul_left, hf.1]; simp

theorem IsEllipticLift.inl_dualMap (hf : IsEllipticLift f) (t : EllipticDual m) :
    SemidirectProduct.inl (hf.dualMap t) = f (SemidirectProduct.inl t) :=
  SemidirectProduct.ext rfl (hf.1 (SemidirectProduct.inl t)).symm

theorem IsEllipticLift.dualMap_injective (hf : IsEllipticLift f) (hi : Function.Injective f) :
    Function.Injective hf.dualMap := by
  intro s t h
  have he := congrArg (SemidirectProduct.inl (φ := EvenOrthogonal.twist m χ)) h
  rw [hf.inl_dualMap, hf.inl_dualMap] at he
  exact congrArg SemidirectProduct.left (hi he)

/-- Pulling the orthogonal centralizer back to the elliptic torus recovers
exactly its independent signs, even without a regularity hypothesis. -/
theorem IsEllipticLift.centralizes_iff (hf : IsEllipticLift f) (hi : Function.Injective f)
    (k : Fin m → ℕ) (t : EllipticDual m) :
    hf.dualMap t ∈ (hf.sectionOf k).dualCentralizer ↔ ∃! s, ellipticSigns m s = t := by
  rw [OrthogonalSection.dualCentralizer, Subgroup.mem_comap, Subgroup.mem_centralizer_iff,
    Set.forall_mem_range, hf.inl_dualMap,
    ← elliptic_centralizes_iff (stableWeight k - torusRho m)]
  apply forall_congr'
  intro w
  change f (shiftedSection k w) * f (SemidirectProduct.inl t) =
    f (SemidirectProduct.inl t) * f (shiftedSection k w) ↔ _
  rw [← map_mul, ← map_mul, hi.eq_iff, eq_comm]
  rfl

/-- Equivariance for the generator of the outer group. -/
def EllipticEquivariant (f : EllipticLift m χ) : Prop :=
  ∀ x, (f (ellipticOuter m x)).left = dualAction m (-1) (f x).left

theorem IsEllipticLift.sign_fixed (hf : IsEllipticLift f) (he : EllipticEquivariant f)
    (s : PairSigns m) (a : ℤˣ) :
    dualAction m a (hf.dualMap (ellipticSigns m s)) = hf.dualMap (ellipticSigns m s) := by
  rcases Int.units_eq_one_or a with rfl | rfl
  · simp
  · have h := he (SemidirectProduct.inl (ellipticSigns m s))
    rw [ellipticSigns_outer] at h
    exact h.symm

/-- On the independent signs the outer action is trivial, so the disconnected
centralizer on the torus side is a direct product. -/
noncomputable def IsEllipticLift.signExtension (hf : IsEllipticLift f) (he : EllipticEquivariant f) :
    PairSigns m × ℤˣ →* dual m ⋊[dualAction m] ℤˣ where
  toFun x := ⟨hf.dualMap (ellipticSigns m x.1), x.2⟩
  map_one' := SemidirectProduct.ext (by simp) rfl
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ rfl
    change hf.dualMap (ellipticSigns m (x.1 * y.1)) =
      hf.dualMap (ellipticSigns m x.1) * dualAction m x.2 (hf.dualMap (ellipticSigns m y.1))
    rw [hf.sign_fixed he, map_mul, map_mul]

theorem IsEllipticLift.signExtension_injective (hf : IsEllipticLift f) (hi : Function.Injective f)
    (he : EllipticEquivariant f) : Function.Injective (hf.signExtension he) := by
  intro s t h
  have hl := congrArg SemidirectProduct.left h
  have hr := congrArg SemidirectProduct.right h
  exact Prod.ext (ellipticSigns_injective m (hf.dualMap_injective hi hl)) hr

/-- The image of the whole direct product centralizes the factored parameter. -/
theorem IsEllipticLift.signExtension_mem (hf : IsEllipticLift f) (hi : Function.Injective f)
    (he : EllipticEquivariant f) (k : Fin m → ℕ) (s : PairSigns m × ℤˣ) :
    assemble m 1 (hf.signExtension he s) ∈ fullParameterCentralizer (hf.sectionOf k).toFull := by
  let ψ := hf.sectionOf k
  let d := hf.dualMap (ellipticSigns m s.1)
  have hm : d ∈ ψ.dualCentralizer := (hf.centralizes_iff hi k _).mpr
    ((ellipticSigns_range _).mp (ellipticSigns_inv s.1))
  have ht := ((orthogonalSection m χ).2 ψ).2.2.1
  rw [((orthogonalSection m χ).2 ψ).1] at hm
  have h1 : ψ.Intertwines ψ d 1 := (ht ⟨d, 1⟩).mp (by
    change d.val * component m 1 1 ∈ fullParameterCentralizer ψ.toFull
    rw [map_one, mul_one]
    exact hm)
  apply (ht (hf.signExtension he s)).mpr
  intro w
  have hw : dualAction m s.2 (ψ.val w).left = (ψ.val w).left := by
    rcases Int.units_eq_one_or s.2 with h | h
    · simp [h]
    · have e := he (shiftedSection k w)
      rw [shiftedSection_outer] at e
      rw [h]
      exact e.symm
  change d * dualAction m s.2 (ψ.val w).left = (ψ.val w).left * EvenOrthogonal.twist m χ w d
  rw [hw]
  simpa using h1 w

/-- Compare the disconnected torus centralizer with the full orthogonal one.
The map is specified after transporting by `g` to the factored section. -/
def HasTorusCentralizer (φ : OrthogonalSection m χ) (hf : IsEllipticLift f)
    (he : EllipticEquivariant f) (g : dual m) : Prop :=
  ∃ E : PairSigns m × ℤˣ ≃* fullParameterCentralizer φ.toFull, ∀ s,
    g.val * (E s).val = assemble m 1 (hf.signExtension he s) * g.val ∧
    parameterComponent φ.toFull (E s) = s.2

/-- In the multiplicity-free case with both real lines the injection exhausts the
orthogonal centralizer and identifies the component projections. -/
def RealTorusCentralizerStatement : Prop :=
  ∀ {m n : ℕ} {χ : RealWeil →* ℤˣ} (φ : OrthogonalSection m χ)
    (D : OrthogonalBlocks φ.toFull (Fin n)), D.HasRealLines →
    ∀ {f : EllipticLift m χ} (hf : IsEllipticLift f), Function.Injective f →
    ∀ (he : EllipticEquivariant f) (k : Fin m → ℕ) (g : dual m),
      (∀ w, SemidirectProduct.inl g * φ.val w = f (shiftedSection k w) * SemidirectProduct.inl g) →
      HasTorusCentralizer φ hf he g

/-- The entire comparison for a stable real parameter with finite dual centralizer. -/
theorem RealTorusCentralizerStatement.of_stable (h : RealTorusCentralizerStatement)
    (hl : RealTorusLiftStatement) (ht : RealTorusStatement) (hsign : RealDiscreteDiscriminantStatement)
    (hb : OrthogonalBlockExistenceStatement.{0}) (hc : CommutingSemisimplicityStatement.{0,0,0})
    (ho : RealOddBlocksStatement.{0}) (hd : OrthogonalBlockCentralizerStatement.{0,0})
    (φ : OrthogonalSection m χ) (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL)
    (hf : Finite φ.dualCentralizer) (hs : φ.Stable) :
    ∃ (f : EllipticLift m χ) (k : Fin m → ℕ) (g : dual m) (hu : IsEllipticLift f)
      (he : EllipticEquivariant f), Function.Injective f ∧ StrictAnti k ∧ (∀ i, 0 < k i) ∧
      (∀ w, SemidirectProduct.inl g * φ.val w = f (shiftedSection k w) * SemidirectProduct.inl g) ∧
      HasTorusCentralizer φ hu he g := by
  obtain ⟨_, ⟨D⟩⟩ := (hb.realWeil orthogonalSection hc φ hφ).mp hf
  obtain ⟨f, hu, hi, he⟩ := hl m χ (hsign φ D)
  have hD := (ho.stable hd D).mp (((orthogonalSection m χ).2 φ).2.2.2.mpr hs)
  obtain ⟨k, ⟨ha, hp, hk⟩, _⟩ := ht φ D hφ hD
  obtain ⟨g, hg⟩ := hu.factor ha hp hk
  exact ⟨f, k, g, hu, he, hi, ha, hp, hg, h φ D hD hu hi he k g hg⟩

end Langlands.Endoscopy.Real
