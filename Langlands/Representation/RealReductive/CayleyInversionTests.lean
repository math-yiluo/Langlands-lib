import Langlands.Representation.RealReductive.CayleyVanishingStabilizer
import Langlands.Representation.RealReductive.ParabolicCartanRho

/-! # Choosing test vectors by summing over a finite split action -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ} {S : ParabolicPair R}
set_option maxHeartbeats 2000000

/-- The parity scalar using just the kernel of a single root on the split part. -/
def rankOneParitySign (S : ParabolicPair R) {h : LieSubalgebra ℝ R.lieAlgebra}
    {α : h →ₗ[ℝ] ℂ} (C : R.RealCartanRootTriple h α) : ℂ :=
  -((-1 : ℂ) ^ ({γ ∈ C.negativeCorootRoots |
    S.VanishesOnSplitKernel (fun _ : Fin 1 => α) γ}.ncard / 4))

theorem RelativeCorootFamily.relativeParitySign_eq_rankOneParitySign
    (F : S.RelativeCorootFamily n) (i : Fin n) : F.relativeParitySign i = S.rankOneParitySign (F.C i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      have h : F.α = (fun _ : Fin 1 => F.α i) := funext fun j => congrArg F.α (show j = i by omega)
      unfold relativeParitySign rankOneParitySign
      have hker (γ : F.h →ₗ[ℝ] ℂ) : S.VanishesOnSplitKernel F.α γ =
          S.VanishesOnSplitKernel (fun _ : Fin 1 => F.α i) γ :=
        congrArg (fun f => S.VanishesOnSplitKernel f γ) h
      simp_rw [hker]
    · have : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
      obtain ⟨j,hj⟩ := exists_ne i
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj.symm
      rw [← F.relativeParitySign_eraseRoot j k,ih]
      rfl

namespace SeriesCartan
variable {ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup} (T : S.SeriesCartan ρ)
  (ν : S.ComplexDual) (B : Subgroup (S.splitPart ≃ₗ[ℝ] S.splitPart)) [Fintype B]

/-- A Cartan root vanishing at the compact series vector restricts to a split root. -/
theorem isRoot_of_vanishes_at_series {α : T.h →ₗ[ℝ] ℂ} (ha : R.IsCartanRoot T.h α)
    (hz : α T.X = 0) : S.IsRoot (S.splitRestriction T.hS α) := by
  refine ⟨fun he => T.hreg α ha (fun Z hZ => ?_) hz,?_⟩
  · let H : S.splitPart := ⟨_,hZ⟩
    have h1 : S.splitRestriction T.hS α H = 0 := by rw [he]; rfl
    exact Complex.ext h1 (cartanRoot_im_eq_zero_of_mem_pSpace T.hh ha Z
      (mem_cartan_pSpace_of_mem T.hS hZ).2)
  · obtain ⟨V,hV,hv⟩ := (R.cartanRootSpace T.h α).ne_bot_iff.mp ha.2
    obtain ⟨X,Y,rfl⟩ := R.exists_eq_one_tmul_add_I_tmul V
    have he := lie_parts_of_mem_cartanRootSpace T.hS T.hh ha hV
    intro hb
    have hx : (X : A) ∈ S.rootSpace (S.splitRestriction T.hS α) :=
      mem_rootSpace_of_lie T.hS fun H => (he H).1
    have hy : (Y : A) ∈ S.rootSpace (S.splitRestriction T.hS α) :=
      mem_rootSpace_of_lie T.hS fun H => (he H).2
    rw [hb,Submodule.mem_bot] at hx hy
    exact hv (by simp [show X = 0 from Subtype.ext hx,show Y = 0 from Subtype.ext hy])

/-- The imaginary trace dual and the sum of the translates of the regular element. -/
def orbitTests : Set S.splitPart :=
  {S.imaginaryTraceDual ν, ∑ b : B, b.val S.regularElement}

/-- A split action reverses the sign of the restriction of this root, which
vanishes at both the compact vector and the imaginary trace dual. -/
def IsSingularInversion (b : S.splitPart ≃ₗ[ℝ] S.splitPart) (α : T.h →ₗ[ℝ] ℂ) : Prop :=
  R.IsCartanRoot T.h α ∧ α T.X = 0 ∧ α (S.splitInCartan T.hS (S.imaginaryTraceDual ν)) = 0 ∧
    S.splitRestriction T.hS α S.regularElement * S.splitRestriction T.hS α (b S.regularElement) < 0

theorem exists_singularInversion {α : T.h →ₗ[ℝ] ℂ} (ha : R.IsCartanRoot T.h α)
    (hz : ∀ Z ∈ T.testVectors (orbitTests ν B), α Z = 0) :
    ∃ b : B, T.IsSingularInversion ν b.val α := by
  have hx := hz T.X (Set.mem_insert _ _)
  have hn := hz _ (Set.mem_insert_of_mem _ ⟨S.imaginaryTraceDual ν,Set.mem_insert _ _,rfl⟩)
  let f := S.splitRestriction T.hS α
  let H := S.regularElement
  have h0 : f H ≠ 0 := S.isRoot_apply_regularElement_ne_zero (T.isRoot_of_vanishes_at_series ha hx)
  have hsum : f (∑ b : B, b.val H) = 0 := congrArg Complex.re (hz _
    (Set.mem_insert_of_mem _ ⟨_,Set.mem_insert_of_mem _ (Set.mem_singleton _),rfl⟩))
  suffices ∃ b : B, f H * f (b.val H) < 0 by
    obtain ⟨b,hb⟩ := this
    exact ⟨b,ha,hx,hn,hb⟩
  by_contra! hp
  have he : 0 < ∑ b : B, f H * f (b.val H) :=
    Finset.sum_pos' (fun b _ => hp b) ⟨1,Finset.mem_univ _,mul_self_pos.mpr h0⟩
  rw [← Finset.mul_sum,← map_sum,hsum,mul_zero] at he
  exact lt_irrefl _ he

/-- Realness, oddness of the compact character and the rank-one parity
eigenvalue are required only at singular inversions. -/
def HasInversionParity (χ : R.cartanCompactPart T.h →* ℂˣ) : Prop :=
  ∀ b : B, ∀ α, T.IsSingularInversion ν b.val α → R.IsRealCartanRoot T.h α ∧
    ∀ C : R.RealCartanRootTriple T.h α, χ C.cartanCorootSign = -1 ∧
      ∃ c : S.zeroLeviSubgroup, (c : G) = C.corootSign ∧
        ∃ z : ρ.Space, z ≠ 0 ∧ ρ.action c z = S.rankOneParitySign C • z

variable {T ν B} {χ : R.cartanCompactPart T.h →* ℂˣ}

theorem HasInversionParity.odd (hp : T.HasInversionParity ν B χ) :
    IsOddOn χ (T.testVectors (orbitTests ν B)) := by
  intro α ha hz
  obtain ⟨b,hb⟩ := T.exists_singularInversion ν B ha hz
  exact ⟨(hp b α hb).1,fun C => ((hp b α hb).2 C).1⟩

theorem HasInversionParity.relative (hp : T.HasInversionParity ν B χ) :
    (T.vanishingFamily (orbitTests ν B) (hp.odd.even T.hh)).HasRelativeParity ρ := by
  intro i
  let a := T.rootNumbering (orbitTests ν B) i
  obtain ⟨b,hb⟩ := T.exists_singularInversion ν B a.property.1 a.property.2.1
  rw [RelativeCorootFamily.relativeParitySign_eq_rankOneParitySign]
  exact ((hp b _ hb).2 (T.vanishingTriple _ (hp.odd.even T.hh) i)).2

end SeriesCartan
end Langlands.RealReductive.ParabolicPair
