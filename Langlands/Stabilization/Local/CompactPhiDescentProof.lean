import Langlands.Stabilization.Local.CompactPhiDescent
import Langlands.Stabilization.Local.CompactCharacterProof

/-! # Restriction of chambers and linear identities of compact maps -/

noncomputable section
open Classical Filter MeasureTheory

namespace Langlands.Stabilization.Local
open Chamber GMFamily Spectral HarmonicAnalysis

universe u v w t r s k

namespace Chamber.InducingFamily

variable {V : Type t} [AddCommGroup V] [Module ℂ V] {D : InducingFamily.{r,t} V}

private theorem isolate (D : InducingFamily.{r,t} V) {S : Finset D.E}
    (ω : parabolics S D.a → D.a → ℝ) (ν : parabolics S D.a → D.a →ₗ[ℝ] ℝ)
    (φ : AffineTorus D.Λ → ℂ) (x : D.Λ) :
    chamberSum D.σ (fun P y => if y = x.val then ω P y else 0) ν φ =
      ∑ P, summand D.σ ω ν φ x P := by
  unfold chamberSum
  rw [finsum_eq_single _ x]
  · simp [summand]
  · intro y hy
    have hn : y.val ≠ x.val := fun e => hy (Subtype.ext e)
    simp [summand, hn]

variable (L : D.DescentTerm) (ν : parabolics D.R D.a → D.a →ₗ[ℝ] ℝ)

private theorem DescentTerm.ambient :
    OnCorootRays (fun r : D.R => restrictedRoot D.a r) L.poles := by
  intro p hp
  obtain ⟨hne, r, h⟩ := L.rays p hp
  exact ⟨hne, ⟨r,L.sub r.property⟩, h⟩

private theorem DescentTerm.restrict (hd : ∀ P, DeepShift (D.w P) (ν P) L.poles)
    (f : V) (μ : D.Parameter) :
    chamberSum D.σ D.ω ν (Spectral.twist μ (L.J f)) = L.compact f μ := by
  unfold compact chamberSum
  apply congrArg finsum
  funext x
  simp only [summand_twist, ← Finset.mul_sum]
  apply congrArg (phase x μ * ·)
  let ωx : parabolics D.R D.a → D.a → ℝ :=
    fun P y => if y = x.val then D.ω P y else 0
  have e : restrictWeights L.sub ωx =
      fun Q y => if y = x.val then restrictWeights L.sub D.ω Q y else 0 := by
    funext Q y
    by_cases hy : y = x.val <;> simp [restrictWeights, ωx, hy]
  have h := chamberSum_restrict D.σ ωx L.sub L.neg D.full L.rays (L.rational f)
    D.dir hd L.dir L.deep
  rw [e, isolate, isolate] at h
  exact h

private theorem DescentTerm.support (hd : ∀ P, DeepShift (D.w P) (ν P) L.poles)
    (f : V) (μ : D.Parameter) (c : ℂ) :
    Function.HasFiniteSupport (fun x =>
      c * ∑ P, summand D.σ D.ω ν (Spectral.twist μ (L.J f)) x P) := by
  have hf := (((chamberInversion D.a D.neg).2 L.poles L.ambient).2 D.σ D.ω D.w
    ν ν (L.J f) 0 D.full D.partition D.dir hd hd (L.rational f)).1
  apply hf.subset
  intro x hx
  by_contra hn
  have hz (P) : summand D.σ D.ω ν (L.J f) x P = 0 := by_contra fun hp => hn ⟨P,hp⟩
  exact hx (by simp [summand_twist, hz])

variable {κ : Type k} [Fintype κ] {B : κ → D.DescentTerm} {d : κ → ℂ} {pre : Module.End ℂ V}

private theorem WeightedIdentity.summand_eq (h : D.WeightedIdentity B d pre)
    (hD : ∀ P, DeepShift (D.w P) (ν P) D.poles)
    (hd : ∀ j P, DeepShift (D.w P) (ν P) (B j).poles)
    (f : V) (μ : D.Parameter) (x : D.Λ) (P : parabolics D.R D.a) :
    summand D.σ D.ω ν (Spectral.twist μ (D.J (pre f))) x P =
      ∑ j, d j * summand D.σ D.ω ν (Spectral.twist μ ((B j).J f)) x P := by
  have e (t : D.Parameter) : coefficient (D.J (pre f)) x (contour (ν P) t) =
      ∑ j, d j * coefficient ((B j).J f) x (contour (ν P) t) := by
    simp only [coefficient, stripped, h f _ ((hD P).nonzero t) (fun j => (hd j P).nonzero t),
      Finset.sum_div, mul_div_assoc]
  simp only [summand_twist]
  unfold summand
  simp only [e]
  rw [integral_finsetSum _ (fun j _ =>
    (((B j).rational f).integrable D.full D.σ (hd j P) x).const_mul (d j)),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

theorem characterDescent : CharacterDescentStatement.{t,r,k} := by
  intro V _ _ D κ _ L d pre h f μ
  have hD : ∀ᶠ t : ℝ in atTop, ∀ P, DeepShift (D.w P) (t • D.w P) D.poles :=
    eventually_all.mpr fun P => ((chamberInversion D.a D.neg).2 D.poles D.rays).1 P _ (D.dir P)
  have hL : ∀ᶠ t : ℝ in atTop, ∀ j P, DeepShift (D.w P) (t • D.w P) (L j).poles :=
    eventually_all.mpr fun j => eventually_all.mpr fun P =>
      ((chamberInversion D.a D.neg).2 (L j).poles (L j).ambient).1 P _ (D.dir P)
  obtain ⟨t,hD',hL'⟩ := (hD.and hL).exists
  let ν := fun P => t • D.w P
  rw [((compactCharacter D).2.2.1 (pre f) μ ν hD').2]
  have e (x : D.Λ) :
      (∑ P, summand D.σ D.ω ν (Spectral.twist μ (D.J (pre f))) x P) =
        ∑ j, d j * ∑ P, summand D.σ D.ω ν (Spectral.twist μ ((L j).J f)) x P := by
    simp only [WeightedIdentity.summand_eq ν h hD' hL', Finset.mul_sum]
    exact Finset.sum_comm
  unfold chamberSum
  simp only [e]
  rw [finsum_sum_comm _ _ (fun j _ => (L j).support ν (hL' j) f μ (d j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_finsum]
  exact congrArg (d j * ·) ((L j).restrict ν (hL' j) f μ)

end Chamber.InducingFamily

namespace CompactSpectrum

theorem compactPhiDescent : CompactPhiDescentStatement.{u,v,w,t,r,s,k} := by
  refine ⟨InducingFamily.characterDescent, ?_⟩
  intro M _ _ B _ D ι O G _ _ I S hs κ _ L d pre T U h hT hU
  apply LinearMap.ext
  intro f
  apply hs
  intro i μ
  simp only [LinearMap.comp_apply, hT (pre f) i μ, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, smul_eq_mul, hU]
  exact InducingFamily.characterDescent (S.family i) (L i) d pre (h i) f μ

end CompactSpectrum
end Langlands.Stabilization.Local
