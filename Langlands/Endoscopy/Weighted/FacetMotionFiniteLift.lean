import Langlands.GroupScheme.FixedWeilProof
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.Data.ZMod.QuotientGroup
import Langlands.GroupScheme.Lie.ConjugationDerivation
import Langlands.GroupScheme.Torus.FixedSubgroupSmoothAlgebraBridge
import Langlands.GroupScheme.IntegralModel.AffineWeilPoints
import Langlands.GroupScheme.IntegralModelReduction
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.CommutativeAlgebra.HenselianSections

/-! # Simultaneous lifting of conjugacy equations for finite groups -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.GroupScheme IsLocalRing
open scoped CategoryTheory.MonObj

universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace FiniteTransporter

variable {O : Type u} [CommRing O] {W : Type v} [Group W]
    {G : GroupScheme (Spec (CommRingCat.of O))} (a b : W →* Lie.AffinePoints G O)

/-- The left-right action on affine points. -/
def act {A : Type u} [CommRing A] [Algebra O A] (w : W) (x : Lie.AffinePoints G A) :=
  Lie.affineMap G (Algebra.ofId O A) (b w) * x * (Lie.affineMap G (Algebra.ofId O A) (a w))⁻¹

private theorem act_mul {A : Type u} [CommRing A] [Algebra O A] (s t : W)
    (x : Lie.AffinePoints G A) : act a b s (act a b t x) = act a b (s * t) x := by
  simp only [act, map_mul, mul_inv_rev, mul_assoc]

private theorem act_map {A B : Type u} [CommRing A] [Algebra O A] [CommRing B] [Algebra O B]
    (f : A →ₐ[O] B) (w : W) (x : Lie.AffinePoints G A) :
    Lie.affineMap G f (act a b w x) = act a b w (Lie.affineMap G f x) := by
  have hf : f.comp (Algebra.ofId O A) = Algebra.ofId O B := AlgHom.ext fun r => f.commutes r
  simp only [act, map_mul, map_inv, ← Lie.affineMap_comp, hf]

variable [IsAffineHom G.X.hom]

def pull (w : W) : Lie.coordinateAlgebra G →ₐ[O] Lie.coordinateAlgebra G :=
  Lie.pointCoordinates G (act a b w (Lie.universalPoint G))

theorem pull_comp {A : Type u} [CommRing A] [Algebra O A] (w : W)
    (x : Lie.AffinePoints G A) :
    (Lie.pointCoordinates G x).comp (pull a b w) = Lie.pointCoordinates G (act a b w x) := by
  rw [pull, ← Lie.pointCoordinates_naturality, act_map, Lie.affineMap_universalPoint,
    Equiv.symm_apply_apply]

theorem pull_mul (s t : W) (z : Lie.coordinateAlgebra G) :
    pull a b t (pull a b s z) = pull a b (s * t) z := by
  have h := pull_comp a b s (act a b t (Lie.universalPoint G))
  rw [act_mul] at h
  exact AlgHom.congr_fun h z

/-- A residue point intertwining two actions of a finite group of invertible order
lifts to a point intertwining the actions over the Henselian base. -/
theorem lift_affine [HenselianLocalRing O] [Smooth G.X.hom] [Finite W]
    (hn : IsUnit (Nat.card W : O)) {k : Type u} [Field k] [Algebra O k]
    (hk : Function.Surjective (algebraMap O k)) (z : Lie.AffinePoints G k)
    (hz : ∀ w, z * Lie.affineMap G (Algebra.ofId O k) (a w) =
      Lie.affineMap G (Algebra.ofId O k) (b w) * z) :
    ∃ x : Lie.AffinePoints G O, Lie.affineMap G (Algebra.ofId O k) x = z ∧
      ∀ w, x * a w = b w * x := by
  have : Algebra.Smooth O (Lie.coordinateAlgebra G) :=
    Diagonalizable.FixedSubgroupSmoothAlgebraBridge.coordinateAlgebra_smooth G
  obtain ⟨J, hJ, hfix⟩ := FixedWeil.exists_smooth_fixedIdeal (pull a b) (pull_mul a b) hn
  have hzJ : J ≤ RingHom.ker (Lie.pointCoordinates G z).toRingHom := by
    apply (hfix _ _).mpr
    intro w
    rw [pull_comp, act, ← hz, mul_inv_cancel_right]
  let φ := Ideal.Quotient.liftₐ J (Lie.pointCoordinates G z) hzJ
  obtain ⟨σ, hσ⟩ := CommutativeAlgebra.HenselianSections.exists_lift_of_smooth hk φ
  let q := Ideal.Quotient.mkₐ O J
  let f := σ.comp q
  have hq : J ≤ RingHom.ker q.toRingHom := by
    change J ≤ RingHom.ker (Ideal.Quotient.mk J)
    rw [Ideal.mk_ker]
  let x := (Lie.pointCoordinates G).symm f
  have hx : Lie.pointCoordinates G x = f := Equiv.apply_symm_apply _ _
  refine ⟨x, ?_, ?_⟩
  · apply (Lie.pointCoordinates G).injective
    rw [Lie.pointCoordinates_naturality, hx]
    change ((Algebra.ofId O k).comp σ).comp (Ideal.Quotient.mkₐ O J) = _
    rw [hσ]
    exact Ideal.Quotient.liftₐ_comp _ _ _
  · intro w
    have he : act a b w x = x := by
      apply (Lie.pointCoordinates G).injective
      rw [← pull_comp, hx]
      change σ.comp (q.comp (pull a b w)) = σ.comp q
      rw [(hfix _ q).mp hq w]
    rw [act, Algebra.ofId_self, Lie.affineMap_id, Lie.affineMap_id] at he
    exact (mul_inv_eq_iff_eq_mul.mp he).symm

variable [IsDomain O] [HenselianLocalRing O] {K : Type u} [Field K] [Algebra O K]
  [IsFractionRing O K] {H : GroupScheme (Spec (CommRingCat.of K))}
  (M : IntegralModel O K H)

local notation "κ" => ResidueField O

def specialPoints : rationalPoints M.specialFibre ≃* Lie.AffinePoints M.group κ :=
  (AffineWeil.sectionsCoeffEquiv κ M.specialFibre).trans
    (Lie.affineBaseChangeEquiv O κ M.group κ)

theorem specialPoints_reduction (s : M.integralSections) :
    specialPoints M (M.reduction s) = Lie.affineMap M.group (Algebra.ofId O κ)
      (AffineWeil.sectionsCoeffEquiv O M.group s) := by
  apply Over.OverMorphism.ext
  refine (Lie.affineBaseChangeEquiv_left O κ M.group κ
    (AffineWeil.sectionsCoeffEquiv κ M.specialFibre (M.reduction s))).trans ?_
  rw [AffineWeil.sectionsCoeffEquiv_left]
  refine (baseChangeSectionHom_fst (IntegralModel.residueBaseMap O) M.group s).trans ?_
  change algebraBaseMap O κ ≫ s.left =
    algebraBaseMap O κ ≫ (AffineWeil.sectionsCoeffEquiv O M.group s).left
  rw [AffineWeil.sectionsCoeffEquiv_left]

/-- The lifting criterion expressed entirely in integral sections and reduction. -/
theorem lift [Finite W] (hM : M.IsSmooth) (hn : IsUnit (Nat.card W : O))
    (a b : W →* M.integralSections) (z : rationalPoints M.specialFibre)
    (hz : ∀ w, z * M.reduction (a w) = M.reduction (b w) * z) :
    ∃ x : M.integralSections, M.reduction x = z ∧ ∀ w, x * a w = b w * x := by
  let e := AffineWeil.sectionsCoeffEquiv O M.group
  let : Smooth M.group.X.hom := hM
  have hk : Function.Surjective (algebraMap O κ) := residue_surjective
  obtain ⟨x, hx, hxw⟩ := lift_affine (e.toMonoidHom.comp a) (e.toMonoidHom.comp b) hn hk
    (specialPoints M z) (fun w => by
      have h := congrArg (specialPoints M) (hz w)
      rw [map_mul, map_mul, specialPoints_reduction, specialPoints_reduction] at h
      exact h)
  refine ⟨e.symm x, (specialPoints M).injective ?_, fun w => e.injective ?_⟩
  · rw [specialPoints_reduction]
    change Lie.affineMap M.group (Algebra.ofId O κ) (e (e.symm x)) = _
    rw [MulEquiv.apply_symm_apply, hx]
  · rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact hxw w

omit [IsDomain O] [HenselianLocalRing O] in
private theorem lift_pairs {J : Type v} [Finite J] {n : ℕ} (hn : IsUnit (n : O))
    [Nontrivial O] {X : Type u} {Y : Type*} [Group X] [Group Y] (ρ : X →* Y)
    (a b : J → X) (hc : ∀ i j, Commute (a i, b i) (a j, b j))
    (hp : ∀ i, (a i, b i) ^ n = 1) (z : Y)
    (hz : ∀ i, z * ρ (a i) * z⁻¹ = ρ (b i))
    (hlift : ∀ {T : Type (max v u)} [Group T] [Finite T], IsUnit (Nat.card T : O) →
      ∀ p q : T →* X, (∀ w, z * ρ (p w) = ρ (q w) * z) →
      ∃ x : X, ρ x = z ∧ ∀ w, x * p w = q w * x) :
    ∃ x : X, ρ x = z ∧ ∀ i, x * a i = b i * x := by
  classical
  let := Fintype.ofFinite J
  let U := X × X
  let D (i : J) : Subgroup U := Subgroup.zpowers (a i, b i)
  have hD : Pairwise fun i j : J => ∀ x y : U, x ∈ D i → y ∈ D j → Commute x y := by
    intro i j _ x y hx hy
    obtain ⟨p, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨q, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ((hc i j).zpow_left p).zpow_right q
  let T := ∀ i, D i
  let φ : T →* U := Subgroup.noncommPiCoprod hD
  have hφ : φ.range = ⨆ i, D i := Subgroup.noncommPiCoprod_range
  have hcard : Nat.card T ∣ n ^ Fintype.card J := by
    change Nat.card (∀ i, D i) ∣ _
    rw [Nat.card_pi, ← Finset.card_univ, ← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    unfold D
    rw [Nat.card_zpowers]
    exact orderOf_dvd_iff_pow_eq_one.mpr (hp i)
  have ht : IsUnit (Nat.card T : O) := by
    apply isUnit_of_dvd_unit (map_dvd (Nat.castRingHom O) hcard)
    change IsUnit ((n ^ Fintype.card J : ℕ) : O)
    rw [Nat.cast_pow]
    exact hn.pow _
  have : Finite T := Nat.finite_of_card_ne_zero fun h => ht.ne_zero (by rw [h, Nat.cast_zero])
  let p : U →* X := MonoidHom.fst _ _
  let q : U →* X := MonoidHom.snd _ _
  let f := (MulAut.conj z).toMonoidHom.comp (ρ.comp p)
  let g := ρ.comp q
  have he : φ.range ≤ f.eqLocus g := by
    rw [hφ]
    refine iSup_le fun i => Subgroup.zpowers_le.mpr ?_
    exact hz i
  obtain ⟨x, hx, h⟩ := hlift ht (p.comp φ) (q.comp φ) fun w =>
    mul_inv_eq_iff_eq_mul.mp (show f (φ w) = g (φ w) from he ⟨w, rfl⟩)
  refine ⟨x, hx, fun i => ?_⟩
  have hi : (a i, b i) ∈ φ.range := by
    rw [hφ]
    exact (le_iSup D i) (Subgroup.mem_zpowers _)
  obtain ⟨w, hw⟩ := hi
  have hw' := h w
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hw] at hw'
  exact hw'

/-- A finite list of commuting pairs is enough. Each pair need only be annihilated
by a common natural number that is a unit on the base. -/
theorem lift_commuting {J : Type v} [Finite J] (hM : M.IsSmooth) {n : ℕ} (hn : IsUnit (n : O))
    (a b : J → M.integralSections) (hc : ∀ i j, Commute (a i, b i) (a j, b j))
    (hp : ∀ i, (a i, b i) ^ n = 1) (z : rationalPoints M.specialFibre)
    (hz : ∀ i, z * M.reduction (a i) * z⁻¹ = M.reduction (b i)) :
    ∃ x : M.integralSections, M.reduction x = z ∧ ∀ i, x * a i = b i * x := by
  apply lift_pairs hn M.reduction a b hc hp z hz
  intro T inst fin hT p q h
  exact lift M hM hT p q z h

end FiniteTransporter
end Langlands.Endoscopy.Weighted.Facet
