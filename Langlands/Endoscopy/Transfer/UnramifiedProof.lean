import Langlands.Endoscopy.Transfer.Unramified
import Langlands.Endoscopy.Transfer.MatchingProof
import Langlands.Endoscopy.Transfer.SphericalProof
import Langlands.Representation.Hecke.DoubleCosetSandwich

/-! # Reduction of spherical matching to double cosets and the auxiliary kernel -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Spherical
open Langlands.GroupScheme SimultaneousTransfer HarmonicAnalysis Hecke
open scoped SimultaneousTransfer.PointInstances
universe u v

section
variable {X Y C : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup C] [Module ℂ C]
  (i : X →ₗ[ℂ] C) (j : Y →ₗ[ℂ] C)

private theorem spanning {I : Type*} (s : I → X) (span : Submodule.span ℂ (Set.range s) = ⊤)
    (P : X → Y → Prop) (zero : P 0 0)
    (add : ∀ h k h' k', P h k → P h' k' → P (h + h') (k + k'))
    (smul : ∀ (z : ℂ) h k, P h k → P (z • h) (z • k))
    (b : X →ₗ[ℂ] Y) (hb : ∀ h, j (b h) = i h) :
    (∀ h k, i h = j k → P h k) ↔
      (∀ x, P (s x) (b (s x))) ∧ ∀ k, j k = 0 → P 0 k := by
  constructor
  · exact fun H => ⟨fun x => H _ _ (hb _).symm, fun k hk => H _ _ ((map_zero i).trans hk.symm)⟩
  · rintro ⟨H, ker⟩ h k eq
    let M : Submodule ℂ X :=
      { carrier := {x | P x (b x)}
        zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using zero
        add_mem' := fun {x y} hx hy => by
          change P (x + y) (b (x + y))
          rw [map_add]
          exact add _ _ _ _ hx hy
        smul_mem' := fun z x hx => by
          change P (z • x) (b (z • x))
          rw [map_smul]
          exact smul z _ _ hx }
    have all : (⊤ : Submodule ℂ X) ≤ M := by
      rw [← span]
      apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      exact H x
    have ph : P h (b h) := all (Submodule.mem_top : h ∈ (⊤ : Submodule ℂ X))
    have pk := ker (k - b h) (by rw [map_sub, hb, eq, sub_self])
    simpa only [add_zero, add_sub_cancel] using add h (b h) 0 (k - b h) ph pk

end

/-- Double coset reduction, independence of lifts and factorization of the orbital rows. -/
theorem unramifiedOfMatching (conversion : MatchingStatement.{u})
    (tests : SphericalTestsStatement.{u}) : UnramifiedStatement.{u,v} := by
  intro F _ _ _ _ _ G H J _ _ _ _ _ _ _ _ α θ φ N D E S B meas hc kc R U V A r hr C _ _ i j
  let P := Normalized B U A r hc kc R
  let Q := S.tests kc
  let a (δ : N.rows E) : V.algebra →ₗ[ℂ] ℂ := (Q.orbital δ.val).comp A.left
  let l (δ : N.rows E) : U.algebra →ₗ[ℂ] ℂ := ((B.matching hc kc R).row δ).comp U.test
  let t (δ : N.rows E) : U.algebra →ₗ[ℂ] ℂ := ((B.matching hc kc R).row δ).comp r
  have normalized := ((conversion G H J α θ φ N D E S B meas).2.2 hc kc R).2.1
  have pair (h k) : PairMatches B U A r h k ↔ P h k := by
    unfold PairMatches
    rw [normalized, normalized]
    exact and_congr_right fun _ => forall_and.symm
  have unit : UnitMatches B U A ↔ P 1 1 := by
    obtain ⟨hl, ha, _⟩ := (tests.2 H J θ φ E S V).2.2.2 A
    have hu := ((tests.1 G α D U).2.2.2 r hr).1
    rw [← pair, PairMatches, hl, ha, hu]
    simp only [UnitMatches, true_and, and_self]
  have compat : Compatible B U A r i j ↔ ∀ h k, i h = j k → P h k :=
    ⟨fun H h k eq => (pair h k).mp (H h k eq), fun H h k eq => (pair h k).mpr (H h k eq)⟩
  refine ⟨unit, pair, compat, ?_, ?_, ?_⟩
  · intro hj
    obtain ⟨s, hs⟩ := j.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hj)
    exact ⟨s.comp i.toLinearMap, fun h => LinearMap.congr_fun hs (i h)⟩
  · intro b hb
    rw [compat]
    refine spanning i.toLinearMap j.toLinearMap (HeckeAlgebra.Corner.doubleCoset U.K U.compact D.dg)
      (HeckeAlgebra.Corner.span_range_doubleCoset U.K U.compact D.dg) P ?_ ?_ ?_ b hb
    · refine ⟨by rw [map_zero, map_zero], fun δ => ?_⟩
      exact ⟨(map_zero (a δ)).trans (map_zero (l δ)).symm,
        (map_zero (a δ)).trans (map_zero (t δ)).symm⟩
    · rintro h k h' k' ⟨hk, H⟩ ⟨hk', H'⟩
      refine ⟨by rw [map_add, map_add, hk, hk'], fun δ => ?_⟩
      change a δ (k + k') = l δ (h + h') ∧ a δ (k + k') = t δ (h + h')
      rw [map_add, map_add, map_add]
      exact ⟨congrArg₂ (· + ·) (H δ).1 (H' δ).1, congrArg₂ (· + ·) (H δ).2 (H' δ).2⟩
    · rintro z h k ⟨hk, H⟩
      refine ⟨by rw [map_smul, map_smul, hk], fun δ => ?_⟩
      change a δ (z • k) = l δ (z • h) ∧ a δ (z • k) = t δ (z • h)
      rw [map_smul, map_smul, map_smul]
      exact ⟨congrArg (z • ·) (H δ).1, congrArg (z • ·) (H δ).2⟩
  · intro H
    have rel := compat.mp H
    have indep (k k' : V.algebra) (e : j k = j k') (δ : N.rows E) :
        a δ k = a δ k' := by
      have hz : a δ (k - k') = l δ 0 :=
        ((rel 0 (k - k') (by rw [map_zero, map_sub, e, sub_self])).2 δ).1
      rwa [map_sub, map_zero, sub_eq_zero] at hz
    refine ⟨unit.mpr (rel _ _ (by rw [map_one, map_one])), ?_, indep, ?_⟩
    · intro b hb h
      exact H _ _ (DFunLike.congr_fun hb h).symm
    · intro hj
      obtain ⟨s, hs⟩ := j.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hj)
      have js (c : C) : j (s c) = c := LinearMap.congr_fun hs c
      let t : C →ₗ[ℂ] (N.rows E → ℂ) :=
        LinearMap.pi fun δ => (Q.orbital δ.val).comp (A.left.comp s)
      have tj (k : V.algebra) (δ : N.rows E) :
          t (j k) δ = Q.orbital δ.val (A.left k) := indep _ _ (js _) δ
      refine ⟨t, ⟨tj, fun h δ => (rel h (s (i h)) (js _).symm).2 δ⟩, ?_⟩
      rintro t' ⟨tj', _⟩
      apply LinearMap.ext
      intro c
      obtain ⟨k, rfl⟩ := hj c
      exact funext fun δ => (tj' k δ).trans (tj k δ).symm

/-- The reductions of `UnramifiedStatement`, from the single-datum matching comparison
`Langlands.Endoscopy.Transfer.matching` and the spherical test identities `sphericalTests`. -/
theorem unramified : UnramifiedStatement.{u,v} :=
  unramifiedOfMatching Langlands.Endoscopy.Transfer.matching sphericalTests

end Langlands.Endoscopy.Transfer.Spherical
