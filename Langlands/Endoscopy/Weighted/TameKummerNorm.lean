import Langlands.Endoscopy.Weighted.TameUnramifiedPoint
import Langlands.Ngo.Counting.CyclicCocycle
import Langlands.Ngo.Counting.LoopNorm
import Langlands.GroupScheme.Torus.SplitCharacterPoint

/-! # Frobenius norms of the Kummer point -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Langlands.Ngo.Nonstandard Langlands.Ngo.Counting
open ValuativeRel LocalGalois.Separable Geometry.Building Geometry.Building.Kottwitz
open Henniart.Laumon LocalDuality Representation
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

universe u

section Points

variable {F : Type u} [Field F]

local notation "Ω" => SeparableClosure F

/-- Points of a torus that is split over `Ω` are determined by their character values. -/
theorem eq_of_geometricValue {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (hΩ : IsSplitTorus (baseChanged F Ω T).toGrp)
    {t t' : affinePoints T.toGrp (CommAlgCat.of F Ω)}
    (h : ∀ χ : geometricCharacters T, geometricValue χ t = geometricValue χ t') : t = t' := by
  apply (Lie.affineBaseChangeEquiv F Ω T.toGrp Ω).symm.injective
  exact SplitCharacterPoint.ext_of_isSplitTorus hΩ fun χ => h χ

end Points

section Lattice

variable {F : Type u} [Field F]

local notation "Ω" => SeparableClosure F

/-- If the class of the transport of `x` in the full coinvariants is torsion, then the
pairing of every character with the Galois orbit sum of `x` vanishes. -/
theorem sum_latticePairing_eq_zero (E : IntermediateField F Ω) [FiniteDimensional F E]
    [IsGalois F E] [Fintype Gal(E/F)] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hE : IsSplitTorus (baseChanged F E T).toGrp) (x : cocharacterLattice (baseChanged F E T))
    (hx : Coinvariants.mk (torusAction F Ω T) (cocharacterLattice.towerExtension F E Ω T x) ∈
      Submodule.torsion ℤ (Coinvariants (torusAction F Ω T)))
    (χ : geometricCharacters T) :
    ∑ g : Gal(E/F), latticePairing _ χ (cocharacterLattice.towerExtension F E Ω T
      (cocharacterLattice.galoisRepresentation F E T g x)) = 0 := by
  let e := AddEquiv.ofBijective (cocharacterLattice.towerExtension F E Ω T)
    (cocharacterLattice.towerExtension_bijective F E Ω T hE)
  have he : ∀ ν, e ν = cocharacterLattice.towerExtension F E Ω T ν := fun _ => rfl
  have hgal : ∀ (σ : Gal(Ω/F)) (v : cocharacterLattice (baseChanged F Ω T)),
      e.symm (torusAction F Ω T σ v) =
      cocharacterLattice.galoisRepresentation F E T (σ.restrictNormal E) (e.symm v) := by
    intro σ v
    apply e.injective
    rw [AddEquiv.apply_symm_apply, he, cocharacterLattice.towerExtension_galois F E Ω T hE
      (σ.restrictNormal E) σ (fun a => (σ.restrictNormal_commutes E a).symm), ← he,
      AddEquiv.apply_symm_apply]
  let ℓ : cocharacterLattice (baseChanged F Ω T) →ₗ[ℤ] ℤ :=
    (∑ g : Gal(E/F), ((latticePairing _ χ).toAddMonoidHom.comp
      ((cocharacterLattice.towerExtension F E Ω T).comp
        ((cocharacterLattice.galoisRepresentation F E T g).toAddMonoidHom.comp
          e.symm.toAddMonoidHom)))).toIntLinearMap
  have hℓ : ∀ v, ℓ v = ∑ g : Gal(E/F), latticePairing _ χ
      (cocharacterLattice.towerExtension F E Ω T
        (cocharacterLattice.galoisRepresentation F E T g (e.symm v))) := by
    intro v
    simp [ℓ]
  have hinv : ∀ σ : Gal(Ω/F), ℓ ∘ₗ torusAction F Ω T σ = ℓ := by
    intro σ
    ext v
    rw [LinearMap.comp_apply, hℓ, hℓ, hgal]
    refine Fintype.sum_equiv (Equiv.mulRight (σ.restrictNormal E)) _ _ fun g => ?_
    rw [Equiv.coe_mulRight, map_mul, Module.End.mul_apply]
  obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff _).mp hx
  have h0 := congrArg (Coinvariants.lift (torusAction F Ω T) ℓ hinv) hax
  rw [map_zero, Submonoid.smul_def, map_zsmul, Coinvariants.lift_mk, hℓ, ← he,
    AddEquiv.symm_apply_apply, smul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (nonZeroDivisors.ne_zero ha)

end Lattice

section Kummer

variable {k : Type*} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F}
  (B : TameFrame A) (n : TameIndex (ringChar k))

local notation "Ω" => SeparableClosure F

/-- Galois conjugation of the factors `φ_χ(g) = g(ϖ_n) ^ ⟨χ, g x⟩`:
`σ(φ_{σ⁻¹χ}(g)) = φ_χ(σ g)`. -/
theorem TameFrame.kummerFactor_galois (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hE : IsSplitTorus (baseChanged F (B.kummerField n) T).toGrp)
    (x : cocharacterLattice (baseChanged F (B.kummerField n) T)) (σ : Gal(Ω/F))
    (χ : geometricCharacters T) (g : Gal(B.kummerField n/F)) :
    σ (B.kummerFactor n T x (characterLattice.galoisRepresentation F Ω T σ⁻¹ χ) g) =
      B.kummerFactor n T x χ (σ.restrictNormal (B.kummerField n) * g) := by
  rw [TameFrame.kummerFactor, TameFrame.kummerFactor, map_zpow₀,
    ← B.restrictNormal_kummer n σ, AlgEquiv.mul_apply,
    ← latticePairing_galoisRepresentation_right, map_mul, Module.End.mul_apply,
    cocharacterLattice.towerExtension_galois F (B.kummerField n) Ω T hE
      (σ.restrictNormal (B.kummerField n)) σ
      (fun a => (σ.restrictNormal_commutes (B.kummerField n) a).symm)]

open scoped Classical in
/-- The character values of the Frobenius norms of a point whose character values are
`∏_{r ∈ H} φ_χ(r)`: `χ(N_m(a)) = ∏_{j < m} ∏_{r ∈ H} φ_χ(Fr^j r)`. -/
theorem TameFrame.geometricValue_frobeniusNorm [Fintype Gal(B.kummerField n/F)]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hE : IsSplitTorus (baseChanged F (B.kummerField n) T).toGrp)
    (x : cocharacterLattice (baseChanged F (B.kummerField n) T))
    (a : affinePoints T.toGrp (CommAlgCat.of F Ω))
    (ha : ∀ χ : geometricCharacters T, (geometricValue χ a : Ω) =
      ∏ r ∈ Finset.univ.filter (· ∈ B.kummerInertia n), B.kummerFactor n T x χ r)
    (Fr : Gal(Ω/F)) (m : ℕ) (χ : geometricCharacters T) :
    (geometricValue χ (frobeniusNorm (MulDistribMulAction.toMulEquiv _ Fr) a m) : Ω) =
      ∏ j ∈ Finset.range m, ∏ r ∈ Finset.univ.filter (· ∈ B.kummerInertia n),
        B.kummerFactor n T x χ (Fr.restrictNormal (B.kummerField n) ^ j * r) := by
  induction m generalizing χ with
  | zero =>
    rw [frobeniusNorm, geometricValue_one, Units.val_one, Finset.prod_range_zero]
  | succ m ih =>
    rw [frobeniusNorm, geometricValue_mul, MulDistribMulAction.toMulEquiv_apply, Units.val_mul,
      geometricValue_smul, ih, map_prod, ha, Finset.prod_range_succ', mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [B.kummerFactor_galois n T hE x, pow_succ', mul_assoc]

/-- An element of `Gal(E_n/F(μ_n))` fixing `ϖ_n` is the identity. -/
theorem TameFrame.eq_one_of_mem_kummerInertia {r : Gal(B.kummerField n/F)}
    (hr : r ∈ B.kummerInertia n)
    (h : r ⟨B.root n, B.root_mem_kummerField n⟩ = ⟨B.root n, B.root_mem_kummerField n⟩) :
    r = 1 := by
  have hfix : r.liftNormal Ω ∈ (B.kummerField n).fixingSubgroup := by
    rw [B.mem_fixingSubgroup_kummerField n]
    refine ⟨?_, fun ζ hζ => ?_⟩
    · have h1 := B.liftNormal_kummer n r ⟨B.root n, B.root_mem_kummerField n⟩
      rw [h] at h1
      exact h1
    · have hz := B.mem_kummerField_of_pow_eq_one n hζ
      have h1 := B.liftNormal_kummer n r ⟨ζ, hz⟩
      have h2 : (⟨ζ, hz⟩ : B.kummerField n) ^ n.val = 1 := Subtype.ext (by simpa using hζ)
      rw [hr ⟨ζ, hz⟩ h2] at h1
      exact h1
  ext y : 1
  have h1 := B.liftNormal_kummer n r y
  rw [(IntermediateField.mem_fixingSubgroup_iff _ _).mp hfix y y.2] at h1
  rw [AlgEquiv.one_apply]
  exact Subtype.ext h1.symm

/-- Every element of `Gal(E_n/F)` is a power of a Frobenius lift times an element of
`Gal(E_n/F(μ_n))`. -/
theorem TameFrame.exists_frobenius_pow_mul {Fr : Gal(Ω/F)}
    (hFr : IsFrobeniusLift (separableInertia F) Fr) (g : Gal(B.kummerField n/F)) :
    ∃ j : ℕ, ∃ h ∈ B.kummerInertia n, g = Fr.restrictNormal (B.kummerField n) ^ j * h := by
  let V : Set Gal(Ω/F) :=
    (fun σ => (g.liftNormal Ω)⁻¹ * σ) ⁻¹' ((B.kummerField n).fixingSubgroup : Set Gal(Ω/F))
  have hV : IsOpen V :=
    (IntermediateField.fixingSubgroup_isOpen (B.kummerField n)).preimage
      (continuous_const.mul continuous_id)
  have hne : V.Nonempty := ⟨g.liftNormal Ω, by
    change (g.liftNormal Ω)⁻¹ * g.liftNormal Ω ∈ (B.kummerField n).fixingSubgroup
    rw [inv_mul_cancel]
    exact one_mem _⟩
  obtain ⟨σ, hσV, j, i, rfl⟩ := hFr.1.inter_open_nonempty V hV hne
  refine ⟨j, i.val.restrictNormal (B.kummerField n),
    B.restrictNormal_mem_kummerInertia n i.prop, ?_⟩
  have hker : (g.liftNormal Ω)⁻¹ * (Fr ^ j * i.val) ∈
      (AlgEquiv.restrictNormalHom (B.kummerField n)).ker := by
    rw [IntermediateField.restrictNormalHom_ker]
    exact hσV
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hker
  change g = AlgEquiv.restrictNormalHom (B.kummerField n) Fr ^ j *
    AlgEquiv.restrictNormalHom (B.kummerField n) i.val
  rw [← map_pow, ← map_mul, ← hker]
  exact (g.restrict_liftNormal Ω).symm

open scoped Classical in
/-- Products over `Gal(E_n/F)` can be computed as products over `j < f` and
`r ∈ Gal(E_n/F(μ_n))` of the values at `Fr^j r`, where `f` is the order of the
restriction of a Frobenius lift fixing `ϖ_n`. -/
theorem TameFrame.prod_frobenius_pow_mul {M : Type*} [CommMonoid M]
    [Fintype Gal(B.kummerField n/F)] {Fr : Gal(Ω/F)}
    (hFr : IsFrobeniusLift (separableInertia F) Fr) (hroot : Fr (B.root n) = B.root n)
    (f : Gal(B.kummerField n/F) → M) :
    ∏ j ∈ Finset.range (orderOf (Fr.restrictNormal (B.kummerField n))),
        ∏ r ∈ Finset.univ.filter (· ∈ B.kummerInertia n),
          f (Fr.restrictNormal (B.kummerField n) ^ j * r) = ∏ g, f g := by
  set φ := Fr.restrictNormal (B.kummerField n) with hφ
  have hφroot : φ ⟨B.root n, B.root_mem_kummerField n⟩ = ⟨B.root n, B.root_mem_kummerField n⟩ :=
    Subtype.ext ((B.restrictNormal_kummer n Fr _).trans hroot)
  have hzpow : ∀ z : ℤ, φ ^ z ∈ B.kummerInertia n → φ ^ z = 1 := by
    intro z hz
    refine B.eq_one_of_mem_kummerInertia n hz ?_
    have hfix : ∀ w : ℕ, (φ ^ w) ⟨B.root n, B.root_mem_kummerField n⟩ =
        ⟨B.root n, B.root_mem_kummerField n⟩ := by
      intro w
      induction w with
      | zero => rfl
      | succ w ihw => rw [pow_succ, AlgEquiv.mul_apply, hφroot, ihw]
    rcases Int.eq_nat_or_neg z with ⟨w, rfl | rfl⟩
    · rw [zpow_natCast]
      exact hfix w
    · rw [zpow_neg, zpow_natCast]
      conv_lhs => rw [← hfix w]
      exact (φ ^ w).symm_apply_apply _
  have hpos : 0 < orderOf φ := orderOf_pos φ
  rw [← Finset.prod_product']
  refine Finset.prod_bij (fun p _ => φ ^ p.1 * p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨j₁, r₁⟩ h₁ ⟨j₂, r₂⟩ h₂ heq
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and] at h₁ h₂
    change φ ^ j₁ * r₁ = φ ^ j₂ * r₂ at heq
    have hmem : φ ^ ((j₁ : ℤ) - j₂) ∈ B.kummerInertia n := by
      have : φ ^ ((j₁ : ℤ) - j₂) = r₂ * r₁⁻¹ := by
        rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_natCast, zpow_natCast,
          inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, heq]
      rw [this]
      exact (B.kummerInertia n).mul_mem h₂.2 ((B.kummerInertia n).inv_mem h₁.2)
    have h1 := hzpow _ hmem
    rw [← orderOf_dvd_iff_zpow_eq_one] at h1
    have hj : j₁ = j₂ := by
      have hlt : |(j₁ : ℤ) - j₂| < orderOf φ := abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
      have := Int.eq_zero_of_abs_lt_dvd h1 hlt
      omega
    subst hj
    simp only [mul_right_inj] at heq
    rw [heq]
  · intro g _
    obtain ⟨j, h, hh, rfl⟩ := B.exists_frobenius_pow_mul n hFr g
    refine ⟨(j % orderOf φ, h), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨Nat.mod_lt _ hpos, hh⟩
    · rw [pow_mod_orderOf]
  · intro _ _
    rfl

private theorem prod_zpow_eq_zpow_sum {α M : Type*} [CommGroupWithZero M] {u : M} (hu : u ≠ 0)
    (s : Finset α) (z : α → ℤ) : ∏ i ∈ s, u ^ z i = u ^ ∑ i ∈ s, z i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ hu, ih]

private theorem prod_range_mul_of_periodic {M : Type*} [CommMonoid M] (P : ℕ → M) (d : ℕ)
    (hper : ∀ j, P (d + j) = P j) (c : ℕ) :
    ∏ j ∈ Finset.range (d * c), P j = (∏ j ∈ Finset.range d, P j) ^ c := by
  have hper' : ∀ c j, P (d * c + j) = P j := by
    intro c
    induction c with
    | zero => simp
    | succ c ih => intro j; rw [Nat.mul_succ, Nat.add_assoc, ih, hper]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ]
    simp only [hper']

/-- The `n`-th power of the product of all factors `φ_χ(g)` is `1` when the pairings of `χ`
with the Galois orbit of `x` sum to zero: each `φ_χ(g) ^ n` is `ϖ ^ ⟨χ, g x⟩`. -/
theorem TameFrame.prod_kummerFactor_pow [Fintype Gal(B.kummerField n/F)]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (x : cocharacterLattice (baseChanged F (B.kummerField n) T)) (χ : geometricCharacters T)
    (hsum : ∑ g : Gal(B.kummerField n/F), latticePairing _ χ
      (cocharacterLattice.towerExtension F (B.kummerField n) Ω T
        (cocharacterLattice.galoisRepresentation F (B.kummerField n) T g x)) = 0) :
    (∏ g, B.kummerFactor n T x χ g) ^ n.val = 1 := by
  have hϖ0 : algebraMap F Ω A.uniformizer ≠ 0 :=
    (map_ne_zero (algebraMap F Ω)).mpr A.uniformizer_ne_zero
  have hpow : ∀ g : Gal(B.kummerField n/F), B.kummerFactor n T x χ g ^ n.val =
      algebraMap F Ω A.uniformizer ^ latticePairing _ χ
        (cocharacterLattice.towerExtension F (B.kummerField n) Ω T
          (cocharacterLattice.galoisRepresentation F (B.kummerField n) T g x)) := by
    intro g
    rw [TameFrame.kummerFactor, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      ← B.liftNormal_kummer n g, ← map_pow, B.root_pow n, AlgEquiv.commutes]
  rw [← Finset.prod_pow, Finset.prod_congr rfl fun g _ => hpow g,
    prod_zpow_eq_zpow_sum hϖ0, hsum, zpow_zero]

open scoped Classical in
/-- The Frobenius norm of order `f · n` of a point whose character values are
`∏_{r ∈ H} φ_χ(r)` is trivial, where `f` is the order of the restriction to `E_n` of a
Frobenius lift fixing `ϖ_n`, provided the orbit sums of `x` pair trivially with all
characters. -/
theorem TameFrame.frobeniusNorm_eq_one [Fintype Gal(B.kummerField n/F)]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hE : IsSplitTorus (baseChanged F (B.kummerField n) T).toGrp)
    (x : cocharacterLattice (baseChanged F (B.kummerField n) T))
    (hsum : ∀ χ : geometricCharacters T, ∑ g : Gal(B.kummerField n/F), latticePairing _ χ
      (cocharacterLattice.towerExtension F (B.kummerField n) Ω T
        (cocharacterLattice.galoisRepresentation F (B.kummerField n) T g x)) = 0)
    (a : affinePoints T.toGrp (CommAlgCat.of F Ω))
    (ha : ∀ χ : geometricCharacters T, (geometricValue χ a : Ω) =
      ∏ r ∈ Finset.univ.filter (· ∈ B.kummerInertia n), B.kummerFactor n T x χ r)
    {Fr : Gal(Ω/F)} (hFr : IsFrobeniusLift (separableInertia F) Fr)
    (hroot : Fr (B.root n) = B.root n) :
    frobeniusNorm (MulDistribMulAction.toMulEquiv _ Fr) a
      (orderOf (Fr.restrictNormal (B.kummerField n)) * n.val) = 1 := by
  apply eq_of_geometricValue (hE.baseChange_fieldTower F (B.kummerField n) Ω T.toGrp)
  intro χ
  rw [geometricValue_one]
  apply Units.ext
  have key := prod_range_mul_of_periodic
    (fun j => ∏ r ∈ Finset.univ.filter (· ∈ B.kummerInertia n),
      B.kummerFactor n T x χ (Fr.restrictNormal (B.kummerField n) ^ j * r))
    (orderOf (Fr.restrictNormal (B.kummerField n)))
    (fun j => by simp only [pow_add, pow_orderOf_eq_one, one_mul]) n.val
  rw [Units.val_one, B.geometricValue_frobeniusNorm n T hE x a ha Fr, key,
    B.prod_frobenius_pow_mul n hFr hroot]
  exact B.prod_kummerFactor_pow n T x χ (hsum χ)

end Kummer

end Langlands.Endoscopy.Weighted
