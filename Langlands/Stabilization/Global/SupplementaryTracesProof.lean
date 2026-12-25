import Langlands.Stabilization.Global.SupplementaryTraces

/-! # Deriving supplementary vanishing from character probes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ComplexOrder
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Endoscopy.Tempered

namespace Langlands.Stabilization.Global

universe u i r s h m j v w t o p k z y

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {C : ComponentTerms.{s,h}}

namespace FamilySystem

variable {A : FamilySystem.{u,i,r} D L a}

private theorem hasFamilyBound (X : A.Fam) : ∃ b : A.FamilyBound, b.Contains X := by
  have h : Set.Finite {e | A.member e X ≠ 0} := X.property.1
  have htest : ∀ e, ∃ b : (A.H e).Bound, (A.H e).HasBound b (A.member e X).val :=
    fun e => (A.member e X).property.1.2.2.2
  choose bound hb using htest
  refine ⟨⟨h.toFinset, fun e _ => bound e⟩, ?_, fun e _ => hb e⟩
  intro e he
  exact by_contra fun hn => he (h.mem_toFinset.mpr hn)

namespace Expansion

variable {B : SpectralSide.{s,h,m,j} C} (E : A.Expansion B)
  {P : PlaceExpansion.{s,h,v,w,t,o,p} C}

private theorem finiteAt (hb : E.Bounded) (X : B.Fam) :
    ∃ K : Finset E.I, ∀ l ∉ K, E.term l X = 0 := by
  obtain ⟨b, hx⟩ := hasFamilyBound (E.families X)
  obtain ⟨K, h⟩ := hb b
  exact ⟨K, h X hx⟩

private theorem finiteLhs (hp : E.Presents) (X : B.Fam) (K : Finset E.I)
    (hK : ∀ l ∉ K, E.term l X = 0) : B.lhs X = ∑ l ∈ K, E.term l X := by
  unfold SpectralSide.lhs
  unfold Presents at hp
  simp_rw [hp]
  trans ∑ j, ∑ l ∈ K, if E.part l = j then E.term l X else 0
  · refine Finset.sum_congr rfl fun j _ => tsum_eq_sum fun l hl => ?_
    simp [hK l hl]
  rw [Finset.sum_comm]
  simp

private theorem finiteEval (hp : E.Presents) (hb : E.Bounded) (Q : Probe B P)
    (J : Finset E.I) (hout : ∀ l ∉ J, Q.eval (E.term l) = 0) :
    Q.eval B.lhs = ∑ l ∈ J, Q.eval (E.term l) := by
  choose K hK using fun b => E.finiteAt hb (Q.X b)
  let V := J ∪ Finset.univ.biUnion K
  have hv : ∀ b, B.lhs (Q.X b) = ∑ l ∈ V, E.term l (Q.X b) := by
    refine fun b => E.finiteLhs hp _ V fun l hl => hK b l fun h => hl ?_
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, h⟩)
  rw [Finset.sum_subset (show J ⊆ V from Finset.subset_union_left)
    (fun l _ hl => hout l hl)]
  unfold Probe.eval
  simp_rw [hv, Finset.mul_sum]
  exact Finset.sum_comm

private theorem zeroEval {U : Finset P.T} (R : E.OrbitBlock P U)
    (d : P.T → P.Hw → ℂ) (hd : ∀ τ ∈ U, P.trivialR τ → ∀ g, d τ g = 0)
    (heq : ∀ X f g, B.member X = P.prod f g → B.lhs X = ∑ τ ∈ U, d τ g * P.Θ τ f)
    (i : E.I) (hi : i ∈ R.indices) : (R.probe i).eval B.lhs = 0 := by
  let Q := R.probe i
  have h := fun b => heq (Q.X b) _ _ (Q.product b)
  change ∑ b, Q.coeff b * B.lhs (Q.X b) = 0
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  by_cases ht : P.trivialR τ
  · simp [hd τ hτ ht]
  exact R.kills i hi τ hτ ht (d τ)

private theorem evalTerm (Q : Probe B P) (l : E.I) :
    Q.eval (E.term l) = E.c l * Q.eval (E.character l) := by
  unfold Probe.eval term
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem leading {U : Finset P.T} (R : E.OrbitBlock P U)
    (hp : E.Presents) (hb : E.Bounded) (i : E.I) (hi : i ∈ R.indices) :
    (R.probe i).eval B.lhs = ∑ b ∈ R.terms i,
      (E.c (R.source b) : ℂ) * (∏ q, R.n b q) * R.mult b := by
  rw [E.finiteEval hp hb _ R.indices (R.outside i hi)]
  trans ∑ l ∈ R.indices, ∑ b ∈ R.terms i,
    if R.source b = l then (E.c l : ℂ) * (∏ q, R.n b q) * R.mult b else 0
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [E.evalTerm, R.entries i hi l hl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by split <;> simp [mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b h => by simp [(R.positive i hi b h).1]

private theorem zeroCoefficients (hmax : LeadingOrbitSumsStatement.{k,k,0,0,0})
    (E : Expansion.{u,i,r,s,h,m,j,k,z} A B)
    (hp : E.Presents) (hb : E.Bounded) (hiso : E.Isolates P)
    (U : Finset P.T) (d : P.T → P.Hw → ℂ) (hd : ∀ τ ∈ U, P.trivialR τ → ∀ g, d τ g = 0)
    (heq : ∀ X f g, B.member X = P.prod f g → B.lhs X = ∑ τ ∈ U, d τ g * P.Θ τ f)
    (l : E.I) : E.c l = 0 := by
  obtain ⟨R, hl⟩ := hiso U l
  let _ := R.order
  refine hmax R.indices (fun i => {i}) E.c R.terms R.source R.weight R.n R.mult
    (fun _ _ a _ => E.nonneg a) R.positive R.diagonal R.triangular ?_ l hl l (by simp)
  intro i hi
  simpa only [Finset.sum_singleton] using
    (E.leading R hp hb i hi).symm.trans (E.zeroEval R d hd heq i hi)

end Expansion
end FamilySystem

open FamilySystem

theorem supplementaryTraces :
    SupplementaryTracesStatement.{u,i,r,s,h,m,j,v,w,t,o,p,k,z,y} := by
  intro hmax F _ _ G _ W _ _ D L a C A e q B P E Y hmember hsurj hp hb hiso hinterp
  have hemb : B.Embeds := by
    intro f
    obtain ⟨X, hx⟩ := hsurj (Y.test f)
    refine ⟨E.families.symm X, Y.test.injective ?_⟩
    rw [hmember, Equiv.apply_symm_apply, hx]
  have hc := Expansion.zeroCoefficients hmax E hp hb hiso
  refine ⟨hemb, ?_, hc⟩
  intro U d hd heq
  have hzero := hc U d hd heq
  have hpiece : ∀ j X, B.piece j X = 0 := by
    intro j X
    rw [hp j X]
    simp [Expansion.term, hzero]
  refine ⟨hpiece, ?_⟩
  intro τ hτ g
  obtain ⟨f, hf⟩ := hinterp U τ hτ
  let v := Y.here.symm f
  obtain ⟨X, hx⟩ := hemb (P.prod v g)
  have ht : ∀ ρ ∈ U, P.Θ ρ v = if ρ = τ then 1 else 0 := by
    intro ρ hρ
    rw [Y.theta, show Y.here v = f from Y.here.apply_symm_apply f, hf ρ hρ]
  calc
    d τ g = ∑ ρ ∈ U, d ρ g * (if ρ = τ then (1 : ℂ) else 0) := by simp [hτ]
    _ = ∑ ρ ∈ U, d ρ g * P.Θ ρ v :=
      Finset.sum_congr rfl fun ρ hρ => by rw [ht ρ hρ]
    _ = B.lhs X := (heq X v g hx).symm
    _ = 0 := by simp [SpectralSide.lhs, hpiece]

end Langlands.Stabilization.Global
