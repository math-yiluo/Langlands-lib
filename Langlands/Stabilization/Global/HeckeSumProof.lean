import Langlands.Stabilization.Global.HeckeSystem

/-! # The sum over endoscopic data at a Hecke level: proof -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global

universe u v

namespace Langlands.Stabilization.Global
open HeckeSpectrum

namespace HeckeSystem
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {E : Type*}
  (B : HeckeSystem X E)

/-- Every ambient test at an admissible level has matching representatives at
the same level for all data: transfer of its Hecke bound for active data and
zero for the others. -/
theorem exists_levelMatching (hB : B.Admissible) {S : Finset (FinitePlace F)}
    (hS : X.V ⊆ S) (f : X.Level S) : ∃ g : ∀ e, (B.Y e).Level S,
      ∀ e, (B.M e).Matches (includeLevel f) (includeLevel (g e)) := by
  obtain ⟨b, hb⟩ := f.property.1.2.2.2
  have h : ∀ e, ∃ g : (B.Y e).Level S, (B.M e).Matches (includeLevel f) (includeLevel g) := by
    intro e
    by_cases he : e ∈ B.active S
    · obtain ⟨b', hb'⟩ := (hB.level S hS e he).transfer b
      obtain ⟨g, -, hg⟩ := hb' f hb
      exact ⟨g, hg⟩
    · refine ⟨0, ?_⟩
      have h0 : includeLevel (0 : (B.Y e).Level S) = 0 := rfl
      show (B.M e).orbital (includeLevel f) = (B.Y e).stable (includeLevel 0)
      rw [hB.inactive S hS f e he, h0, map_zero]
  exact ⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩

variable {B}

/-- The coefficient identity on classes for every quotient, from one-datum
expansions summed with the weights of the system and a global expansion
regrouping the sum. -/
theorem classIdentity_of_terms {Q : Type*} (q : ↥(X.U.CA X.D) → Q)
    {L : B.Forms} {P' : B.Levels} {A' : B.Classes} {P : X.U.LevelParts X.D}
    {A : X.U.ClassParts X.D}
    (R : ∀ S : Finset (FinitePlace F), E → (X.Level S →ₗ[ℂ] (↥(X.U.CAAt X.D S) →₀ ℂ)))
    (hR : ∀ S, X.V ⊆ S → ∀ e ∈ B.active S, (B.M e).Term S (L e) (P' e) (A' e) (R S e))
    (hP : ∀ S f, P S f = ∑ e ∈ B.active S, B.iota e • R S e f)
    (hA : ∀ S, X.V ⊆ S → ∀ f : X.Level S,
      Finsupp.mapDomain classOf (P S f) = A (includeLevel f)) :
    B.ClassIdentity q A A' := by
  intro S hS f g hg
  rw [← hA S hS f, ← Finsupp.mapDomain_comp, hP, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_comp, (hR S hS e he).group f (g e) (hg e he)]
  unfold HeckeMatching.classTerm
  rw [← Finsupp.mapDomain_comp]
  rfl

end HeckeSystem

open HeckeSystem in
/-- Adding the one-datum expansions of `HeckeTermStatement` over the active data,
with the weights of the system, gives level and global expansions of the total
distribution, with the coefficient formulas (3.3.6)–(3.3.10) of Arthur §3.3. -/
theorem heckeSum : HeckeSumStatement.{u, v} := by
  intro hLev hDesc hTerm F _ _ X E B hB hconv I L P' A' hTot hL
  have hmatch : ∀ S, X.V ⊆ S → ∀ f : X.Level S, ∃ g : ∀ e, (B.Y e).Level S,
      ∀ e, (B.M e).Matches (includeLevel f) (includeLevel (g e)) :=
    fun S hS f => B.exists_levelMatching hB hS f
  refine ⟨hmatch, ?_⟩
  have hR : ∀ S, X.V ⊆ S → ∀ e ∈ B.active S,
      ∃ R, (B.M e).Term S (L e) (P' e) (A' e) R := fun S hS e he =>
    (hTerm X (B.Y e) (B.M e) S hS (hB.lifts e) (hB.level S hS e he) (hconv S hS)
      (L e) (P' e) (A' e) (hL e)).2.exists
  choose! R hR using hR
  obtain ⟨P, hPf⟩ : ∃ P : X.U.LevelParts X.D,
      ∀ S f, P S f = ∑ e ∈ B.active S, B.iota e • R S e f :=
    ⟨fun S => ∑ e ∈ B.active S, B.iota e • R S e, fun S f => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]⟩
  have hPa : ∀ S f a, P S f a = ∑ e ∈ B.active S, B.iota e * R S e f a := by
    intro S f a
    rw [hPf, Finsupp.finsetSum_apply]
    rfl
  have hP : ExpandsAt X.V I P := by
    refine ⟨X.good, ?_, ?_, ?_⟩
    · intro S hS f
      obtain ⟨g, hg⟩ := hmatch S hS f
      rw [hPf, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl),
        hTot S hS f (fun e => includeLevel (g e)) (fun e _ => hg e)]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finsupp.sum_smul_index (fun _ => rfl), ← (hR S hS e he).total f _ (hg e),
        Finsupp.mul_sum]
    · intro S hS b
      have hC : ∀ e ∈ B.active S, ∃ C : Finset (X.U.CAAt X.D S),
          ∀ f : X.Level S, X.D.HasBound b f.val → (R S e f).support ⊆ C :=
        fun e he => (hR S hS e he).bound b
      choose! C hC using hC
      refine ⟨(B.active S).biUnion C, fun f hf => ?_⟩
      rw [hPf]
      exact Finsupp.support_finsetSum.trans
        (Finset.biUnion_mono fun e he => Finsupp.support_smul.trans (hC e he f hf))
    · intro S hS f h
      obtain ⟨u, hu⟩ := hconv S hS h f
      refine ⟨u, hu, fun c => ?_⟩
      rw [hPa, hPa, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(hR S hS e he).eigen h f u hu c, mul_left_comm]
  obtain ⟨-, -, ⟨A, hA, -⟩, -⟩ := hDesc hLev X.U X.D X.levels X.V I P hP
  refine ⟨P, A, hP, hA, ?_, classIdentity_of_terms id R hR hPf hA.group,
    fun q => classIdentity_of_terms q R hR hPf hA.group⟩
  intro S hS f g hg a
  rw [hPa]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [(hR S hS e he).level f (g e) (hg e he) a]

end Langlands.Stabilization.Global
