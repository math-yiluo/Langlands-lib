import Langlands.Stabilization.Local.WeightedCharacters.EndoscopicComparison
import Langlands.Stabilization.Local.WeightedCharacters.CompactComparisonProof
import Langlands.Stabilization.Local.WeightedCharacters.GlobalExpansionProof

/-! # Proof of compact comparison under endoscopic transfer -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer Coefficient Classical Finset

universe u v w k r i

variable {W : Type k} [Group W] [TopologicalSpace W]

open private Langlands.Stabilization.Local.WeightedCharacters.weight_factor from
  Langlands.Stabilization.Local.WeightedCharacters.GlobalExpansionProof

lemma Elliptic.weight_factor (D E F : Elliptic W) :
    D.weight F = E.weight F * D.weight E :=
  Langlands.Stabilization.Local.WeightedCharacters.weight_factor D E F

lemma Elliptic.weight_one (D E : Elliptic W) (h : barredCentreOrder D.D = barredCentreOrder E.D) :
    D.weight E = 1 := by
  unfold weight iLevi
  rw [ite_eq_left D.elliptic, h, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr E.finiteOrder), Rat.cast_one]

variable {T : Type} [CommGroup T] {Λ : Type w} [PartialOrder Λ] [Fintype Λ] [OrderTop Λ]
    {P : Translates W T Λ} {Ω : Type i} [PartialOrder Ω] [Fintype Ω]
    {R : Spectrum.{u,v,k,r,i} W Ω} {A B : Λ → Tests.{u,v}}

namespace ComparisonMaps

variable (C : ComparisonMaps P R (A := A) (B := B)) (f : (A ⊤).Q) (x : ∀ l, (B l).Q)

omit [Fintype Λ] in
lemma compatible_apply (l : Λ) (t : ↥(P.lower l)) (h : C.Compatible f x l t) :
    R.SI (C.mid l t) (C.thetaE f l t) = R.SI (C.mid l t) ((C.levi l t).lift (x l)) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker]
  apply h.1
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact h.2

/-- The sum defining `thetaE`, restricted to the upper translates in `U`. For the
full support it is `thetaE`; the inner comparison removes the identity. -/
def partialTheta (U : Finset ↥P.upper) (l : Λ) (t : ↥(P.lower l)) :=
  ∑ s ∈ U.filter (P.proj l · = t), (P.G s).weight (P.L l t) • C.input f l t s

lemma regroup (U : Finset ↥P.upper) (h : ∀ s ∈ U, C.Expands f s) :
    ∑ s ∈ U, (P.G s).weight P.M * R.cSI (C.top s) ((C.ambient s).lift f) =
      ∑ l, ∑ t, (P.L l t).weight P.M * R.SI (C.mid l t) (C.partialTheta f U l t) := by
  calc
    _ = ∑ s ∈ U, ∑ l, (P.G s).weight P.M *
        R.SI (C.mid l (P.proj l s)) (C.input f l (P.proj l s) s) := by
      refine sum_congr rfl fun s hs => ?_
      rw [show R.cSI (C.top s) ((C.ambient s).lift f) = _ from h s hs, mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [← sum_fiberwise U (P.proj l)]
      refine sum_congr rfl fun t _ => ?_
      rw [partialTheta, map_sum, mul_sum]
      refine sum_congr rfl fun s hs => ?_
      rw [(mem_filter.mp hs).2, map_smul, smul_eq_mul,
        Elliptic.weight_factor _ (P.L l t) P.M, mul_assoc]

omit [Fintype Λ] in
lemma partial_eq (s₀ : ↥P.upper) (l : Λ) (t : ↥(P.lower l)) (ht : t ≠ P.proj l s₀) :
    C.partialTheta f (univ.erase s₀) l t = C.thetaE f l t := by
  unfold partialTheta thetaE
  refine sum_congr ?_ fun _ _ => rfl
  ext s
  simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
  exact ⟨And.right, fun e => ⟨fun h => ht (h ▸ e.symm), e⟩⟩

omit [Fintype Λ] in
lemma inner_summand (s₀ : ↥P.upper) (l : Λ) (I : ℂ)
    (hweight : (P.L l (P.proj l s₀)).weight P.M = 1)
    (hcomp : ∀ t, t ≠ P.proj l s₀ → C.Compatible f x l t)
    (hsub : let t := P.proj l s₀
            R.SI (C.mid l t) ((C.levi l t).lift (x l)) = I -
              ∑ u ∈ univ.erase t, (P.L l u).weight P.M * R.SI (C.mid l u) ((C.levi l u).lift (x l))) :
    I - (∑ t, (P.L l t).weight P.M * R.SI (C.mid l t) (C.partialTheta f (univ.erase s₀) l t)) =
      R.SI (C.mid l (P.proj l s₀)) (C.innerTheta f x s₀ l) := by
  let t := P.proj l s₀
  have he : ∑ u ∈ univ.erase t, (P.L l u).weight P.M *
        R.SI (C.mid l u) (C.partialTheta f (univ.erase s₀) l u) =
      ∑ u ∈ univ.erase t, (P.L l u).weight P.M * R.SI (C.mid l u) ((C.levi l u).lift (x l)) := by
    refine sum_congr rfl fun u hu => ?_
    have hn := (mem_erase.mp hu).1
    rw [C.partial_eq f s₀ l u hn, C.compatible_apply f x l u (hcomp u hn)]
  change I - _ = R.SI (C.mid l t) ((C.levi l t).lift (x l) - C.partialTheta f (univ.erase s₀) l t)
  rw [← add_sum_erase _ _ (mem_univ t), he, hweight, one_mul, map_sub, hsub]
  abel

lemma corrected (m : Λ) (t₀ : ↥(P.lower m)) (hu : ∀ t, t = t₀) (hm : P.L m t₀ = P.M)
    (hc : ∀ l, l ≠ m → ∀ t, C.Compatible f x l t) :
    (∑ l, ∑ t, (P.L l t).weight P.M * R.SI (C.mid l t) (C.thetaE f l t)) =
      (∑ l, C.invariantE l (x l)) +
        R.SI (C.mid m t₀) (C.thetaE f m t₀ - (C.levi m t₀).lift (x m)) := by
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single_of_mem m (mem_univ _)]
  · rw [invariantE, ← sum_sub_distrib, sum_eq_single_of_mem t₀ (mem_univ _),
      hm, Elliptic.weight_one _ _ rfl, one_mul, one_mul, map_sub]
    exact fun b _ hb => (hb (hu b)).elim
  · intro l _ hl
    apply sub_eq_zero.mpr
    refine sum_congr rfl fun t _ => ?_
    rw [C.compatible_apply f x l t (hc l hl t)]

end ComparisonMaps

lemma ordinary_sum (D : CharacterMaps A B) (θ : ∀ l, CompactSystem.Row A (B l).Q)
    (hθ : ∀ l, D.compact.Recursion (D.phi l) (θ l)) (J : ∀ g, (B g).Test →ₗ[ℂ] ℂ)
    (hJ : D.ordinary.Recursion J (D.invariant J)) (f : (A ⊤).Q) :
    D.compactInvariant (fun g => (J g).comp (D.incl g)) ⊤ f =
      ∑ l, D.invariant J l (θ l ⊤ f) := by
  have h := ((compactComparison D θ hθ).2.2.2.1 J (D.invariant J) hJ).2.2
  rw [h, CharacterMaps.comparison]
  simp only [le_top, filter_true, LinearMap.sum_apply, LinearMap.comp_apply]

theorem endoscopicComparison : EndoscopicComparisonStatement.{u,v,w,k,r,i} := by
  intro W _ _ T _ Λ _ _ _ P Ω _ _ R A B D C θ f x
  refine ⟨fun l s => Elliptic.weight_factor _ _ _, ?_, ?_⟩
  · intro s₀ hs₀ horder hexp hcomp hθ J hJ hsub
    rw [ComparisonMaps.innerCompact, ordinary_sum D θ hθ J hJ f,
      C.regroup f _ (fun s hs => hexp s (mem_erase.mp hs).1), ← sum_sub_distrib]
    refine sum_congr rfl fun l _ => C.inner_summand f x s₀ l _ ?_ (hcomp l) (hsub l)
    apply Elliptic.weight_one
    apply horder
    simp only [Translates.proj, hs₀, map_one]
  · intro hexp
    have h := C.regroup f univ (fun s _ => hexp s)
    exact ⟨h, fun m t hu hm hc => h.trans (C.corrected f x m t hu hm hc)⟩

end Langlands.Stabilization.Local.WeightedCharacters
