import Langlands.Algebra.EnvelopingNoetherian
import Langlands.Algebra.NoetherianEigenspaceGeneration
import Langlands.Algebra.RankOneEnvelopingGeneration
import Langlands.Algebra.RankOneMatrixMiddleWeight

/-! # The central root has nonzero coinvariants in a rank-one module -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.RankOneMatrix

open Langlands.Algebra
open Langlands.Algebra.UniversalEnveloping (representationModule envelopingNoetherian)
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)
open UniversalEnvelopingAlgebra (lift lift_ι_apply)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V] {a b : ι}

local notation "Mat" => Matrix ι ι ℂ
local notation "m" => Fintype.card (Middle a b)
local notation "U" => UniversalEnvelopingAlgebra ℂ (positive a b)
local notation "E" => Module.End ℂ V
local notation "jₙ" => UniversalEnvelopingAlgebra.ι ℂ

private theorem centralRoot_commute_enveloping (hab : a ≠ b) (A : U) :
    Commute (jₙ (centralRoot hab)) A := by
  induction A using envInduction with
  | algebraMap c => exact (Algebra.commutes c _).symm
  | ι X =>
    rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, ← LieHom.map_lie, lie_centralRoot,
      map_zero]
  | mul u v hu hv => exact hu.mul_right hv
  | add u v hu hv => exact hu.add_right hv

/-- The image of the central positive root operator. -/
def centralRootImage (hab : a ≠ b) (π : Mat →ₗ⁅ℂ⁆ E) : Submodule ℂ V :=
  LinearMap.range (π (centralRoot hab : Mat))

/-- In a finite module over the positive Witt enveloping algebra, a compact middle
diagonal with a nonzero eigenspace detects nonzero coinvariants of the central root. -/
theorem centralRootImage_ne_top (hab : a ≠ b) (π : Mat →ₗ⁅ℂ⁆ E)
    (t : Fin m → ℂ) (ht : LinearIndependent ℚ t)
    (χ : ℂ) (hχ : (π (middleDiagonal a b t)).HasEigenvalue χ)
    (hfin : letI := representationModule (π.comp (positive a b).incl)
      Module.Finite U V) :
    centralRootImage hab π ≠ ⊤ := by
  let ψ := lift ℂ (π.comp (positive a b).incl)
  let _ := representationModule (π.comp (positive a b).incl)
  let _ : Module.Finite U V := hfin
  let _ : IsNoetherianRing U := envelopingNoetherian ℂ _
  let D := π (middleDiagonal a b t)
  let H := π (splitElement a b)
  let M := D.eigenspace χ
  let _ : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hχ
  let z := jₙ (centralRoot hab)
  let s := ψ '' balancedRootGenerators hab
  let B := Algebra.adjoin ℂ s
  have hB' (F : E) (hF : F ∈ Algebra.adjoin ℂ s) : Commute D F := by
    induction hF using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨X, hX, rfl⟩ := hu
      exact middleDiagonal_balancedRootGenerators_commute π hab t hX
    | algebraMap c => exact (Algebra.commutes c _).symm
    | add F G hF hG hF' hG' => exact hF'.add_right hG'
    | mul F G hF hG hF' hG' => exact hF'.mul_right hG'
  have hB (F : B) : Commute D (F : E) := hB' F F.2
  let q := restrictEigenspaceAlgHom D χ B hB
  let sB : Set B := Subtype.val ⁻¹' s
  let sM := q '' sB
  let mon (p : ℕ × (Fin m → ℕ) × (Fin m → ℕ)) := positiveRootMonomial hab p.1 p.2.1 p.2.2
  let w (p : ℕ × (Fin m → ℕ) × (Fin m → ℕ)) := middleMonomialWeight t p.2.1 p.2.2
  have hspan : Submodule.span ℂ (Set.range mon) = ⊤ := by
    rw [← span_positiveRootMonomials hab]
    congr 1
    ext u
    constructor
    · rintro ⟨⟨c, x, y⟩, rfl⟩
      exact ⟨c, x, y, rfl⟩
    · rintro ⟨c, x, y, rfl⟩
      exact ⟨(c, x, y), rfl⟩
  have hwt (p : ℕ × (Fin m → ℕ) × (Fin m → ℕ)) :
      endomorphismCommutator D (ψ (mon p)) = w p • ψ (mon p) :=
    middleDiagonal_positiveRootMonomial_weight π hab t p.1 p.2.1 p.2.2
  have hzero (p : ℕ × (Fin m → ℕ) × (Fin m → ℕ)) (hp : w p = 0) : ψ (mon p) ∈ B := by
    have he := eq_of_middleMonomialWeight_eq_zero ht hp
    have hs : mon p ∈ Algebra.adjoin ℂ (balancedRootGenerators hab) := by
      change positiveRootMonomial hab p.1 p.2.1 p.2.2 ∈ _
      rw [← he]
      exact positiveRootMonomial_balanced_mem hab _ _
    change ψ (mon p) ∈ Algebra.adjoin ℂ (ψ '' balancedRootGenerators hab)
    rw [Algebra.adjoin_image]
    exact ⟨mon p, hs, rfl⟩
  have hfiniteM : Module.Finite (Algebra.adjoin ℂ sM) M := by
    change Module.Finite (Algebra.adjoin ℂ (q '' sB)) M
    rw [Algebra.adjoin_image,
      show Algebra.adjoin ℂ sB = ⊤ from Algebra.adjoin_adjoin_coe_preimage, Algebra.map_top]
    exact moduleFinite_eigenspace_of_weight_spanning ψ D χ mon w hspan hwt B hB hzero inferInstance
  have hDH : Commute D H := by
    rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, ← LieHom.map_lie]
    have hdiag : ⁅middleDiagonal a b t, splitElement a b⁆ = 0 := by
      simp [middleDiagonal, splitElement, Ring.lie_def, Matrix.diagonal_mul_diagonal,
        mul_comm]
    rw [hdiag, map_zero]
  let HM : Module.End ℂ M := H.restrict fun v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change (D * H) v = _
    rw [hDH.eq, Module.End.mul_apply, hv, map_smul]
  have hcomm : sM.Pairwise Commute := by
    rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩ _
    obtain ⟨X, hX, hψX⟩ := hF
    obtain ⟨Y, hY, hψY⟩ := hG
    have hc : Commute X Y := by
      by_cases h : X = Y
      · subst Y
        exact Commute.refl _
      · exact balancedRootGenerators_commute hab hX hY h
    have hFG : Commute F G := by
      change F * G = G * F
      apply Subtype.ext
      change (F : E) * (G : E) = (G : E) * (F : E)
      rw [← hψX, ← hψY]
      exact (hc.map ψ).eq
    exact hFG.map q
  have hw (F : Module.End ℂ M) (hF : F ∈ sM) :
      ∃ n : ℕ, 0 < n ∧ HM * F - F * HM = (n : ℂ) • F := by
    obtain ⟨G, hG, rfl⟩ := hF
    obtain ⟨X, hX, hψX⟩ := hG
    refine ⟨2, by decide, ?_⟩
    ext v
    change endomorphismCommutator H (G : E) (v : V) = (2 : ℂ) • (G : E) v
    rw [← hψX]
    exact DFunLike.congr_fun (split_balancedRootGenerators_weight π hab hX) (v : V)
  have hzs : ψ z ∈ s := ⟨z, Set.mem_insert _ _, rfl⟩
  let zB : B := ⟨ψ z, Algebra.subset_adjoin hzs⟩
  have hzM : q zB ∈ sM := ⟨zB, hzs, rfl⟩
  intro hzTop
  have hzsurj : Function.Surjective (π (centralRoot hab : Mat)) :=
    LinearMap.range_eq_top.mp hzTop
  let zU : Module.End U V :=
    { toFun := ψ z
      map_add' := (ψ z).map_add
      map_smul' := by
        intro u v
        change (ψ z * ψ u) v = (ψ u * ψ z) v
        rw [((centralRoot_commute_enveloping hab u).map ψ).eq] }
  have hzsurj' : Function.Surjective (ψ z) := by
    change Function.Surjective (lift ℂ (π.comp (positive a b).incl) (jₙ (centralRoot hab)))
    rw [lift_ι_apply]
    exact hzsurj
  have hzinj : Function.Injective (ψ z) :=
    IsNoetherian.injective_of_surjective_endomorphism zU hzsurj'
  have hsM : Function.Surjective (q zB) := by
    intro v
    obtain ⟨x, hx⟩ := hzsurj' (v : V)
    have hDc : Commute D (ψ z) := hB zB
    have hxe : x ∈ D.eigenspace χ := by
      rw [Module.End.mem_eigenspace_iff]
      apply hzinj
      change (ψ z * D) x = _
      rw [← hDc.eq, Module.End.mul_apply, hx, map_smul, hx]
      exact Module.End.mem_eigenspace_iff.mp v.2
    exact ⟨⟨x, hxe⟩, Subtype.ext hx⟩
  apply iSup_range_ne_top_of_commuting_euler_generators HM sM hcomm hw hfiniteM
  apply top_unique
  intro v _
  exact Submodule.mem_iSup_of_mem ⟨q zB, hzM⟩ ((LinearMap.range_eq_top.mpr hsM).symm ▸
    (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ M)))

end Langlands.Algebra.RankOneMatrix
