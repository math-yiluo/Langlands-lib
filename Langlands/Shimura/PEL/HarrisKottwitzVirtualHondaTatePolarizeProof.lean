import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTatePolarize
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateAverageProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalPolarizationLawsProof

/-! # Positive sums of pullbacks and prescribed adjoints -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel

namespace Langlands.Shimura.PEL.KottwitzPointCount

section
variable (P : Prerequisites.{0}) {k : Type} [Field k] [IsAlgClosed k]
    {X : AbelianScheme (Spec (CommRingCat.of k))} (W : DualWitness X)

omit [IsAlgClosed k] in
private theorem positiveWeight {μ : Hom0 X (W.dual P)} (hμ : W.IsRationalPolarization P μ)
    {q : ℚ} (hq : 0 < q) : W.IsRationalPolarization P (q • μ) := by
  obtain ⟨d, f, hd, hf, he⟩ := hμ
  have hn := Rat.num_pos.mpr hq
  have hn' : 0 < q.num.toNat := by omega
  refine ⟨d * q.den, q.num.toNat • f, Nat.mul_pos hd q.den_pos,
    W.isPolarization_of_positive_rational_multiple P hf (Nat.cast_pos.mpr hn')
      (by rw [map_nsmul, Nat.cast_smul_eq_nsmul]), ?_⟩
  rw [map_nsmul, he, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul, Nat.cast_mul,
    mul_assoc, mul_comm _ q, Rat.mul_den_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg hn.le,
    mul_comm]

private theorem positiveSum {ι : Type} [Fintype ι] [Nonempty ι]
    (ν : ι → Hom0 X (W.dual P)) (h : ∀ i, W.IsRationalPolarization P (ν i)) :
    W.IsRationalPolarization P (∑ i, ν i) := by
  classical
  suffices ∀ s : Finset ι, s.Nonempty → W.IsRationalPolarization P (∑ i ∈ s, ν i) from
    this _ Finset.univ_nonempty
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro _
    rw [Finset.sum_insert hi]
    rcases s.eq_empty_or_nonempty with h0 | hs
    · simpa [h0] using h i
    · exact (rationalPolarizationLaws P k X W _ (h i)).1 _ (ih hs)

omit [IsAlgClosed k] in
private theorem commutePull (μ : Hom0 X (W.dual P)) (u f g : End0 X)
    (H : comp0 _ _ _ f.asHom μ = comp0 _ _ _ μ (W.rationalMap P W g.asHom))
    (hf : Commute f u) (hg : Commute g u) :
    comp0 _ _ _ f.asHom (W.rationalPullback P W u.asHom μ) =
      comp0 _ _ _ (W.rationalPullback P W u.asHom μ) (W.rationalMap P W g.asHom) := by
  have hc (a b : End0 X) (h : Commute a b) :
      comp0 _ _ _ a.asHom b.asHom = comp0 _ _ _ b.asHom a.asHom :=
    congrArg End.asHom h.eq.symm
  have hd := congrArg (W.rationalMap P W) (hc g u hg)
  rw [W.rationalMap_comp P W W, W.rationalMap_comp P W W] at hd
  unfold DualWitness.rationalPullback
  simp only [comp0_assoc]
  rw [← comp0_assoc, hc f u hf, comp0_assoc, ← comp0_assoc f.asHom, H, comp0_assoc, hd]
end

set_option maxHeartbeats 1400000 in
theorem virtualPolarize {A : Type} [Ring A] [Nontrivial A] [Algebra ℚ A]
    [FiniteDimensional ℚ A] (σ : AlgebraInvolution ℚ A) (τ : A →ₗ[ℚ] ℚ)
    (P : Prerequisites.{0}) {k : Type} [Field k] [IsAlgClosed k]
    (X : AbelianScheme (Spec (CommRingCat.of k))) (W : DualWitness X)
    (ρ : A →ₐ[ℚ] End0 X) (μ : Hom0 X (W.dual P)) :
    VirtualPolarizeStatement σ τ P X W ρ μ := by
  intro hu hτ hμ
  obtain ⟨b,c,hc,h⟩ := virtualAverage σ τ hτ
  let T : A →ₗ[ℚ] A →ₗ[ℚ] Hom0 X (W.dual P) := LinearMap.mk₂ ℚ
    (fun x y => comp0 _ _ _ (comp0 _ _ _ (ρ x).asHom μ) (W.rationalMap P W (ρ y).asHom))
    (by intros; simp only [map_add, End.add_asHom, LinearMap.add_apply])
    (by intros; simp only [map_smul, End.smul_asHom, LinearMap.smul_apply])
    (by intros; simp only [map_add, End.add_asHom])
    (by intros; simp only [map_smul, End.smul_asHom])
  refine ⟨∑ i, c i • T (b i) (b i), ?_, ?_, ?_⟩
  · have : Nonempty (Fin (Module.finrank ℚ A)) := ⟨⟨0, Module.finrank_pos⟩⟩
    apply positiveSum P W
    intro i
    apply positiveWeight P W _ (hc i)
    have : IsIso (ρ (b i)).asHom := (CategoryTheory.isUnit_iff_isIso _).mp
      ((hu _ (b.ne_zero i)).map ρ)
    exact (rationalPolarizationLaws P k X W _ hμ).2 (asIso (ρ (b i)).asHom)
  · intro a
    have hl (x y a : A) : T (x * a) y = comp0 _ _ _ (ρ a).asHom (T x y) := by
      simp only [T, LinearMap.mk₂_apply, map_mul ρ]
      change comp0 _ _ _ (comp0 _ _ _ (comp0 _ _ _ (ρ a).asHom (ρ x).asHom) μ) _ = _
      simp only [comp0_assoc]
    have hr (x y a : A) : T x (y * a) = comp0 _ _ _ (T x y) (W.rationalMap P W (ρ a).asHom) := by
      simp only [T, LinearMap.mk₂_apply, map_mul ρ]
      change comp0 _ _ _ _ (W.rationalMap P W (comp0 _ _ _ (ρ a).asHom (ρ y).asHom)) = _
      simp only [W.rationalMap_comp P W W, comp0_assoc]
    simpa only [hl, hr, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply] using h _ T a
  · intro f g H hf hg
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun z => c i • z) (commutePull P W μ (ρ (b i)) f g H (hf _) (hg _))

end Langlands.Shimura.PEL.KottwitzPointCount
