import Langlands.Endoscopy.Weighted.TameOperatorProof

/-! # The Kummer fields of the chosen tame roots -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open Polynomial LocalGalois.Separable Henniart.Laumon IsLocalRing

universe u v

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F}

/-- The polynomial `X ^ n - ϖ` over the base field. -/
def FieldFrame.kummerPoly (A : FieldFrame k F) (n : ℕ) : F[X] := X ^ n - C A.uniformizer

/-- An index prime to the residue characteristic is nonzero in the base field. -/
theorem FieldFrame.natCast_ne_zero (A : FieldFrame k F) (n : TameIndex (ringChar k)) :
    (n.val : F) ≠ 0 := by
  intro h
  have hu := A.isUnit_natCast n.prop.2
  have h0 : (n.val : fixedFieldIntegers F) = 0 := by
    apply Subtype.ext
    have h1 : (n.val : inertiaFixedField F) = 0 := by
      rw [← map_natCast (algebraMap F (inertiaFixedField F)), h, map_zero]
    simpa using h1
  rw [h0] at hu
  exact not_isUnit_zero hu

theorem FieldFrame.kummerPoly_separable (A : FieldFrame k F) (n : TameIndex (ringChar k)) :
    (A.kummerPoly n.val).Separable :=
  separable_X_pow_sub_C _ (A.natCast_ne_zero n) A.baseUniformizer_ne_zero

/-- The splitting field `F(μ_n, ϖ_n)` of `X ^ n - ϖ` inside the separable closure. -/
def TameFrame.kummerField (_B : TameFrame A) (n : TameIndex (ringChar k)) :
    IntermediateField F (SeparableClosure F) :=
  IntermediateField.adjoin F ((A.kummerPoly n.val).rootSet (SeparableClosure F))

variable (B : TameFrame A) (n : TameIndex (ringChar k))

instance TameFrame.kummerField_isSplittingField :
    IsSplittingField F (B.kummerField n) (A.kummerPoly n.val) :=
  IntermediateField.adjoin_rootSet_isSplittingField
    (IsSepClosed.splits_codomain _ (A.kummerPoly_separable n))

instance TameFrame.kummerField_finiteDimensional : FiniteDimensional F (B.kummerField n) :=
  IsSplittingField.finiteDimensional _ (A.kummerPoly n.val)

instance TameFrame.kummerField_isGalois : IsGalois F (B.kummerField n) :=
  IsGalois.of_separable_splitting_field (A.kummerPoly_separable n)

theorem FieldFrame.mem_kummerPoly_rootSet (A : FieldFrame k F) (n : TameIndex (ringChar k))
    {x : SeparableClosure F} :
    x ∈ (A.kummerPoly n.val).rootSet (SeparableClosure F) ↔
      x ^ n.val = algebraMap F (SeparableClosure F) A.uniformizer := by
  have hn : 0 < n.val := n.prop.1
  rw [FieldFrame.kummerPoly, mem_rootSet, and_iff_right (X_pow_sub_C_ne_zero hn _), map_sub,
    map_pow, aeval_X, aeval_C, sub_eq_zero]

theorem TameFrame.root_mem_kummerField : B.root n ∈ B.kummerField n :=
  IntermediateField.subset_adjoin F _ ((A.mem_kummerPoly_rootSet n).mpr (B.root_pow n))

theorem TameFrame.mem_kummerField_of_pow_eq_one {ζ : SeparableClosure F} (hζ : ζ ^ n.val = 1) :
    ζ ∈ B.kummerField n := by
  have hm : ζ * B.root n ∈ B.kummerField n :=
    IntermediateField.subset_adjoin F _ ((A.mem_kummerPoly_rootSet n).mpr
      (by rw [mul_pow, hζ, one_mul, B.root_pow n]))
  have hr := B.tameRoot_ne_zero n
  have : ζ = (ζ * B.root n) / B.root n := by field_simp
  rw [this]
  exact div_mem hm (B.root_mem_kummerField n)

/-- An automorphism fixes the Kummer field exactly when it fixes `ϖ_n` and the `n`-th roots of
unity. -/
theorem TameFrame.mem_fixingSubgroup_kummerField {g : Gal(SeparableClosure F/F)} :
    g ∈ (B.kummerField n).fixingSubgroup ↔
      g (B.root n) = B.root n ∧ ∀ ζ : SeparableClosure F, ζ ^ n.val = 1 → g ζ = ζ := by
  constructor
  · intro hg
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg
    exact ⟨hg _ (B.root_mem_kummerField n),
      fun ζ hζ => hg _ (B.mem_kummerField_of_pow_eq_one n hζ)⟩
  · rintro ⟨h₁, h₂⟩
    have hle : B.kummerField n ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro x hx
      have hx' := (A.mem_kummerPoly_rootSet n).mp hx
      have hr := B.tameRoot_ne_zero n
      have hζ : (x / B.root n) ^ n.val = 1 := by
        rw [div_pow, hx', ← B.root_pow n, div_self (pow_ne_zero _ hr)]
      have hgx : g x = x := by
        have e : x = (x / B.root n) * B.root n := by field_simp
        rw [e, map_mul, h₁, h₂ _ hζ]
      rintro ⟨h, hh⟩
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
      change (g ^ m) x = x
      have hs : g ∈ MulAction.stabilizer Gal(SeparableClosure F/F) x :=
        MulAction.mem_stabilizer_iff.mpr hgx
      exact MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer _ x).zpow_mem hs m)
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact ((IntermediateField.mem_fixedField_iff _ _).mp (hle hx)) g (Subgroup.mem_zpowers g)

/-- Kummer fields grow with the index. -/
theorem TameFrame.kummerField_mono {n m : TameIndex (ringChar k)} (h : n.val ∣ m.val) :
    B.kummerField n ≤ B.kummerField m := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  have hx' := (A.mem_kummerPoly_rootSet n).mp hx
  have hr := B.tameRoot_ne_zero n
  have hζ : (x / B.root n) ^ m.val = 1 := by
    obtain ⟨d, hd⟩ := h
    rw [hd, pow_mul, div_pow, hx', ← B.root_pow n, div_self (pow_ne_zero _ hr), one_pow]
  have hroot : B.root n ∈ B.kummerField m := by
    rw [← B.compatible n m h]
    exact pow_mem (B.root_mem_kummerField m) _
  have e : x = (x / B.root n) * B.root n := by field_simp
  rw [e]
  exact mul_mem (B.mem_kummerField_of_pow_eq_one m hζ) hroot

/-- An `n`-th root of unity of the separable closure lies in the maximal unramified
extension. -/
theorem FieldFrame.mem_inertiaFixedField_of_pow_eq_one (A : FieldFrame k F)
    (n : TameIndex (ringChar k)) {ζ : SeparableClosure F}
    (hζ : ζ ^ n.val = 1) : ζ ∈ inertiaFixedField F :=
  Langlands.Endoscopy.Weighted.mem_inertiaFixedField_of_pow_eq_one
    (A.isUnit_natCast n.prop.2) hζ

/-- A lift of an automorphism of the Kummer field to the separable closure agrees with it on
the Kummer field. -/
theorem TameFrame.liftNormal_kummer (r : Gal(B.kummerField n/F)) (x : B.kummerField n) :
    r.liftNormal (SeparableClosure F) (x : SeparableClosure F) = (r x : SeparableClosure F) := by
  have h := AlgEquiv.liftNormal_commutes r (SeparableClosure F) x
  simp only [IntermediateField.algebraMap_apply] at h
  exact h

/-- Restriction of an automorphism of the separable closure to the Kummer field. -/
theorem TameFrame.restrictNormal_kummer (g : Gal(SeparableClosure F/F)) (x : B.kummerField n) :
    ((g.restrictNormal (B.kummerField n) x : B.kummerField n) : SeparableClosure F) =
      g (x : SeparableClosure F) := by
  have h := AlgEquiv.restrictNormal_commutes g (B.kummerField n) x
  simp only [IntermediateField.algebraMap_apply] at h
  exact h

/-- The automorphisms of the Kummer field over `F` that fix the `n`-th roots of unity, that
is `Gal(E_n/F(μ_n))`. -/
def TameFrame.kummerInertia : Subgroup Gal(B.kummerField n/F) where
  carrier := {r | ∀ ζ : B.kummerField n, ζ ^ n.val = 1 → r ζ = ζ}
  mul_mem' {r s} hr hs ζ hζ := by
    rw [AlgEquiv.mul_apply, hs ζ hζ, hr ζ hζ]
  one_mem' ζ _ := rfl
  inv_mem' {r} hr ζ hζ := by
    change r.symm ζ = ζ
    rw [AlgEquiv.symm_apply_eq]
    exact (hr ζ hζ).symm

theorem TameFrame.mem_kummerInertia {r : Gal(B.kummerField n/F)} :
    r ∈ B.kummerInertia n ↔ ∀ ζ : B.kummerField n, ζ ^ n.val = 1 → r ζ = ζ :=
  Iff.rfl

/-- Inertia acts on the Kummer field through `Gal(E_n/F(μ_n))`. -/
theorem TameFrame.restrictNormal_mem_kummerInertia {i : Gal(SeparableClosure F/F)}
    (hi : i ∈ separableInertia F) : i.restrictNormal (B.kummerField n) ∈ B.kummerInertia n := by
  intro ζ hζ
  apply Subtype.ext
  rw [B.restrictNormal_kummer n]
  have hζ' : (ζ : SeparableClosure F) ^ n.val = 1 := by
    rw [← IntermediateField.coe_pow, hζ, IntermediateField.coe_one]
  exact (mem_inertiaFixedField_iff F _).mp (A.mem_inertiaFixedField_of_pow_eq_one n hζ') i hi

/-- The residue of `r ϖ_n / ϖ_n`, an `n`-th root of unity of `k̄`. -/
def TameFrame.kummerResidue (r : Gal(B.kummerField n/F)) : AlgebraicClosure k :=
  B.residue (IsLocalRing.residue (fixedFieldIntegers F)
    (B.galRootRatio (r.liftNormal (SeparableClosure F)) n))

theorem TameFrame.kummerResidue_pow (r : Gal(B.kummerField n/F)) :
    B.kummerResidue n r ^ n.val = 1 := by
  rw [TameFrame.kummerResidue, ← map_pow, ← map_pow, B.galRootRatio_pow, map_one, map_one]

/-- The residue of the ratio as a root of unity. -/
def TameFrame.kummerRoot (r : Gal(B.kummerField n/F)) : rootsOfUnity n.val (AlgebraicClosure k) :=
  ⟨Units.ofPowEqOne _ n.val (B.kummerResidue_pow n r) n.prop.1.ne',
    (mem_rootsOfUnity _ _).mpr (Units.pow_ofPowEqOne _ _)⟩

@[simp] theorem TameFrame.coe_kummerRoot (r : Gal(B.kummerField n/F)) :
    (((B.kummerRoot n r : (AlgebraicClosure k)ˣ)) : AlgebraicClosure k) = B.kummerResidue n r :=
  rfl

/-- The ratio of `r` is determined by the value of `r` at `ϖ_n`. -/
theorem TameFrame.galRootRatio_liftNormal_kummer (r : Gal(B.kummerField n/F))
    {u : fixedFieldIntegers F}
    (h : (r ⟨B.root n, B.root_mem_kummerField n⟩ : SeparableClosure F) =
      ((u : inertiaFixedField F) : SeparableClosure F) * B.root n) :
    B.galRootRatio (r.liftNormal (SeparableClosure F)) n = u := by
  apply B.galRootRatio_eq_of_apply_root
  rw [← h]
  exact B.liftNormal_kummer n r ⟨B.root n, B.root_mem_kummerField n⟩

/-- On `Gal(E_n/F(μ_n))`, the residue of the ratio is injective. -/
theorem TameFrame.kummerRoot_injOn {r s : Gal(B.kummerField n/F)} (hr : r ∈ B.kummerInertia n)
    (hs : s ∈ B.kummerInertia n) (h : B.kummerRoot n r = B.kummerRoot n s) : r = s := by
  have hres : B.kummerResidue n r = B.kummerResidue n s := by
    rw [← B.coe_kummerRoot, ← B.coe_kummerRoot, h]
  unfold TameFrame.kummerResidue at hres
  have hrat : B.galRootRatio (r.liftNormal (SeparableClosure F)) n =
      B.galRootRatio (s.liftNormal (SeparableClosure F)) n :=
    B.eq_of_residue_eq (B.galRootRatio_pow _ n) (B.galRootRatio_pow _ n) hres
  set gr := r.liftNormal (SeparableClosure F)
  set gs := s.liftNormal (SeparableClosure F)
  have hroot : gr (B.root n) = gs (B.root n) := by
    rw [B.apply_root_eq_mul gr n, B.apply_root_eq_mul gs n, hrat]
  have hunit : ∀ (t : Gal(B.kummerField n/F)), t ∈ B.kummerInertia n →
      ∀ ζ : SeparableClosure F, ζ ^ n.val = 1 → t.liftNormal (SeparableClosure F) ζ = ζ := by
    intro t ht ζ hζ
    have hmem := B.mem_kummerField_of_pow_eq_one n hζ
    have hζ' : (⟨ζ, hmem⟩ : B.kummerField n) ^ n.val = 1 := Subtype.ext (by simpa using hζ)
    have := B.liftNormal_kummer n t ⟨ζ, hmem⟩
    rw [ht _ hζ'] at this
    exact this
  have hfix : gr⁻¹ * gs ∈ (B.kummerField n).fixingSubgroup := by
    rw [B.mem_fixingSubgroup_kummerField n]
    constructor
    · rw [AlgEquiv.mul_apply, ← hroot]
      exact gr.symm_apply_apply _
    · intro ζ hζ
      rw [AlgEquiv.mul_apply, hunit s hs ζ hζ]
      change gr.symm ζ = ζ
      rw [AlgEquiv.symm_apply_eq, hunit r hr ζ hζ]
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  have hx := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hfix x x.2
  rw [AlgEquiv.mul_apply] at hx
  have hx' : gs x = gr x := by
    have h2 := congrArg gr hx
    rwa [show gr (gr⁻¹ (gs x)) = gs x from gr.apply_symm_apply _] at h2
  rw [B.liftNormal_kummer n s x, B.liftNormal_kummer n r x] at hx'
  exact hx'.symm

/-- Every `n`-th root of unity of `k̄` is the residue of the ratio of an element of
`Gal(E_n/F(μ_n))`. -/
theorem TameFrame.exists_kummerRoot (ζ : rootsOfUnity n.val (AlgebraicClosure k)) :
    ∃ r ∈ B.kummerInertia n, B.kummerRoot n r = ζ := by
  have hz : ((ζ : (AlgebraicClosure k)ˣ) : AlgebraicClosure k) ^ n.val = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp ζ.2, Units.val_one]
  obtain ⟨u, hu, hres⟩ := B.exists_rootOfUnity_lift hz
  have hu' : ((u : inertiaFixedField F) : SeparableClosure F) ^ n.val = 1 := by
    have h := congrArg (fun w : fixedFieldIntegers F =>
      ((w : inertiaFixedField F) : SeparableClosure F)) hu
    simpa using h
  have hroot : aeval (((u : inertiaFixedField F) : SeparableClosure F) * B.root n)
      (minpoly (inertiaFixedField F) (B.root n)) = 0 := by
    rw [B.minpoly_root n, map_sub, map_pow, aeval_X, aeval_C, mul_pow, hu', one_mul, B.root_pow,
      ← IsScalarTower.algebraMap_apply, sub_self]
  obtain ⟨s, hs⟩ := minpoly.exists_algEquiv_of_root'
    (Algebra.IsAlgebraic.isAlgebraic (B.root n)) hroot
  let g : Gal(SeparableClosure F/F) := s.restrictScalars F
  have hgU : ∀ y ∈ inertiaFixedField F, g y = y := fun y hy => s.commutes ⟨y, hy⟩
  have hgroot : g (B.root n) = ((u : inertiaFixedField F) : SeparableClosure F) * B.root n := hs
  refine ⟨g.restrictNormal (B.kummerField n), ?_, ?_⟩
  · intro ζ' hζ'
    apply Subtype.ext
    rw [B.restrictNormal_kummer n]
    have hζ'' : (ζ' : SeparableClosure F) ^ n.val = 1 := by
      rw [← IntermediateField.coe_pow, hζ', IntermediateField.coe_one]
    exact hgU _ (A.mem_inertiaFixedField_of_pow_eq_one n hζ'')
  · apply Subtype.ext
    apply Units.ext
    rw [B.coe_kummerRoot, TameFrame.kummerResidue,
      B.galRootRatio_liftNormal_kummer n _ (u := u), hres]
    exact (B.restrictNormal_kummer n g _).trans hgroot

/-- `Gal(E_n/F(μ_n))` is in bijection with the `n`-th roots of unity of `k̄` through the
residue of the ratio `r ϖ_n / ϖ_n`. -/
def TameFrame.kummerInertiaEquiv : B.kummerInertia n ≃ rootsOfUnity n.val (AlgebraicClosure k) :=
  Equiv.ofBijective (fun r => B.kummerRoot n r.1)
    ⟨fun r s h => Subtype.ext (B.kummerRoot_injOn n r.2 s.2 h),
      fun ζ => by
        obtain ⟨r, hr, h⟩ := B.exists_kummerRoot n ζ
        exact ⟨⟨r, hr⟩, h⟩⟩

theorem TameFrame.kummerInertiaEquiv_apply (r : B.kummerInertia n) :
    B.kummerInertiaEquiv n r = B.kummerRoot n r.1 :=
  rfl

/-- `Gal(E_n/F(μ_n))` has `n` elements. -/
theorem TameFrame.card_kummerInertia : Nat.card (B.kummerInertia n) = n.val := by
  have : NeZero (n.val : AlgebraicClosure k) := ⟨by
    intro h
    have h' : ((n.val : ℕ) : AlgebraicClosure k) = algebraMap k (AlgebraicClosure k) (n.val : k) :=
      (map_natCast _ _).symm
    rw [h', map_eq_zero_iff _ (algebraMap k (AlgebraicClosure k)).injective] at h
    exact n.prop.2 ((ringChar.spec k n.val).mp h)⟩
  have : NeZero n.val := ⟨n.prop.1.ne'⟩
  rw [Nat.card_congr (B.kummerInertiaEquiv n)]
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _

end Langlands.Endoscopy.Weighted
