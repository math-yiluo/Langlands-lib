import Langlands.Shimura.PEL.HarrisKottwitzDualPeriodLattice

/-! # The two lattice inclusions for dual Frobenius -/

noncomputable section
open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF'
set_option maxHeartbeats 800000
set_option quotPrecheck false

section
variable {J L S : Type} [Field J] [Field L] [Algebra J L] [AddCommGroup S] [Module L S]
  {σ : L ≃+* L} (F : S ≃ₛₗ[σ.toRingHom] S) (π : S →ₗ[L] S) (r : ℕ)
  (hJ : ∀ a : J, σ^[r] (algebraMap J L a) = algebraMap J L a) (hc : Function.Commute F π)
local notation "D" => fixedDual F π r hJ
local notation "Φ" => fixedF F π r hJ hc

/-- The inverse dual operator evaluates on Frobenius and untwists the scalar. -/
def inverseDualF (x : Module.Dual L S) : Module.Dual L S where
  toFun z := σ.symm (x (F z))
  map_add' _ _ := by simp only [map_add]
  map_smul' a z := by
    change σ.symm (x (F (a • z))) = a * σ.symm (x (F z))
    rw [F.map_smulₛₗ, map_smul, smul_eq_mul, map_mul,
      show σ.symm (σ.toRingHom a) = a from σ.symm_apply_apply _]

theorem dualF_bijective : Function.Bijective (dualF F) := by
  refine ⟨fun x y h => ?_, fun x => ⟨inverseDualF F x, ?_⟩⟩
  · ext z
    apply σ.injective
    rw [← dualF_eval F, ← dualF_eval F, h]
  · ext z
    obtain ⟨z,rfl⟩ := F.surjective z
    rw [dualF_eval]
    exact σ.apply_symm_apply _

theorem fixedF_bijective : Function.Bijective (Φ) := by
  refine ⟨fun _ _ h => Subtype.ext ((dualF_bijective F).1 (congrArg Subtype.val h)), fun x => ?_⟩
  obtain ⟨y,hy⟩ := (dualF_bijective F).2 x.val
  refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
  change ((dualF F)^[r] y).comp π = y
  apply (dualF_bijective F).1
  rw [dualF_commute F π hc, ← Function.iterate_succ_apply' (dualF F) r y, Function.iterate_succ_apply, hy]
  exact x.property

/-- Evaluation of the inverse Frobenius on the period space. -/
def fixedInvF : D → D := (Equiv.ofBijective (Φ) (fixedF_bijective F π r hJ hc)).symm

theorem fixedInvF_eval (x : D) (z : S) :
    σ ((fixedInvF F π r hJ hc x).val z) = x.val (F z) := by
  have h : (Φ) (fixedInvF F π r hJ hc x) = x :=
    (Equiv.ofBijective (Φ) (fixedF_bijective F π r hJ hc)).apply_symm_apply x
  rw [← dualF_eval F]
  exact DFunLike.congr_fun (congrArg Subtype.val h) _

end

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    (M : DieudonneModule p k)
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "σ" => WittVector.FractionRing.frobenius p k
/-- Semilinear equivalence of the rational Dieudonné module. -/
abbrev crystalF : M.RationalSpace ≃ₛₗ[(σ).toRingHom] M.RationalSpace :=
  WittVector.Isocrystal.frob (p := p) (k := k)
local notation "F" => crystalF M

theorem sigma_integral (z : L) : (σ) z ∈ (algebraMap W L).range ↔ z ∈ (algebraMap W L).range := by
  have he (a : W) : (σ) (algebraMap W L a) = algebraMap W L (WittVector.frobeniusEquiv p k a) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (WittVector.frobeniusEquiv p k) _
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,rfl⟩ := (WittVector.frobeniusEquiv p k).surjective a
    exact ⟨b,(σ).injective ((he b).trans ha)⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,(he a).symm⟩

variable {J O : Type} [Field J] [Algebra J (FractionRing (WittVector p k))]
  [CommRing O] [IsDomain O] [Algebra O J] [IsFractionRing O J]
  [Algebra O (FractionRing (WittVector p k))] [IsScalarTower O J (FractionRing (WittVector p k))]
  (π : M.RationalSpace →ₗ[FractionRing (WittVector p k)] M.RationalSpace) (r : ℕ)
  (hJ : ∀ a : J, (WittVector.FractionRing.frobenius p k)^[r]
    (algebraMap J (FractionRing (WittVector p k)) a) = algebraMap J (FractionRing (WittVector p k)) a)
  (hc : Function.Commute M.rationalFrobenius π)

variable {I : Type} [Fintype I] [DecidableEq I] (b : Module.Basis I (WittVector p k) M.X)
    (hb : ∀ i, M.rationalFrobenius^[r] (b.baseChange (FractionRing (WittVector p k)) i) =
      π (b.baseChange (FractionRing (WittVector p k)) i))
    (hfix : ∀ z, (WittVector.FractionRing.frobenius p k)^[r] z = z →
      ∃ a : J, algebraMap J (FractionRing (WittVector p k)) a = z)
    (hint : ∀ a : J, a ∈ Set.range (algebraMap O J) ↔
      algebraMap J (FractionRing (WittVector p k)) a ∈
        (algebraMap (WittVector p k) (FractionRing (WittVector p k))).range)
local notation "D" => fixedDual F π r hJ
local notation "Φ" => fixedF F π r hJ hc
local notation "Ψ" => fixedInvF F π r hJ hc
local notation "Λ" => fixedLattice F π r hJ (b.baseChange L) hb hfix O

include hint in
theorem mem_crystalLattice (x : D) : x ∈ Λ ↔
    ∀ z : M.X, x.val (1 ⊗ₜ[W] z) ∈ (algebraMap W L).range := by
  rw [mem_fixedLattice_iff_extend r hJ hfix hint F π b hb, dual_baseChange_iff]

include hint in
theorem fixedInvF_integral (x : D) (hx : x ∈ Λ) : (Ψ) x ∈ Λ := by
  rw [mem_crystalLattice M π r hJ b hb hfix hint] at hx ⊢
  intro z
  rw [← sigma_integral, fixedInvF_eval F π r hJ hc x]
  change x.val (M.rationalFrobenius (1 ⊗ₜ[W] z)) ∈ _
  rw [M.rationalFrobenius_tmul, map_one]
  exact hx _

theorem fixedF_verschiebung (x : D) (z : M.X) :
    (p : L) * ((Φ) x).val (1 ⊗ₜ[W] z) = (σ) (x.val (1 ⊗ₜ[W] M.V z)) := by
  have h := dualF_eval F x.val (M.rationalVerschiebung (1 ⊗ₜ[W] z))
  change ((Φ) x).val (M.rationalFrobenius _) = _ at h
  rwa [M.rationalFV, map_smul, smul_eq_mul, M.rationalVerschiebung_tmul, map_one] at h

include hint in
theorem fixedF_mul_p_integral (x : D) (hx : x ∈ Λ) : (p : J) • (Φ) x ∈ Λ := by
  rw [mem_crystalLattice M π r hJ b hb hfix hint] at hx ⊢
  intro z
  change ((p : J) • ((Φ) x).val) (1 ⊗ₜ[W] z) ∈ _
  rw [← algebraMap_smul L, map_natCast, LinearMap.smul_apply, smul_eq_mul, fixedF_verschiebung,
    sigma_integral]
  exact hx _

include hint hc in
theorem fixedLattice_le_image : (Λ : Set D) ⊆ (Φ) '' (Λ : Set D) := by
  intro x hx
  exact ⟨(Ψ) x, fixedInvF_integral M π r hJ hc b hb hfix hint x hx,
    (Equiv.ofBijective (Φ) (fixedF_bijective F π r hJ hc)).apply_symm_apply x⟩

include hint in
theorem fixedF_integral_iff (x : D) : (Φ) x ∈ Λ ↔
    ∀ z : M.X, x.val (1 ⊗ₜ[W] M.V z) / p ∈ (algebraMap W L).range := by
  rw [mem_crystalLattice M π r hJ b hb hfix hint]
  refine forall_congr' fun z => ?_
  rw [← sigma_integral (x.val (1 ⊗ₜ[W] M.V z) / (p : L)), map_div₀, map_natCast, ← fixedF_verschiebung M π r hJ hc,
    mul_div_cancel_left₀ _ (WittVector.FractionRing.p_nonzero p k)]

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
