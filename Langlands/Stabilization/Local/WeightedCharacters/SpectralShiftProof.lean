import Langlands.Stabilization.Local.WeightedCharacters.SpectralShift
import Langlands.Stabilization.Local.WeightedCharacters.AdjointLFactorProof
import Langlands.Global.Factors.FiniteComparisonProof

/-! # Proof of spectral translation for adjoint L-functions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.Stabilization.Coefficient
open Langlands.Global.FunctionalEquationComparison Langlands.LocalFactor
open Filter _root_.Polynomial
open scoped _root_.Topology

universe u v

variable {ι : Type v} {N : ι → ℕ} {p p' : ι → ℂ[X]} {L : ℂ → ℂ}

/-- Nonvanishing in the Euler half-plane rules out an identically zero germ. -/
theorem HasPartialL.nonzeroMeromorphic (hL : HasPartialL N p L) : NonzeroMeromorphic L := by
  refine ⟨hL.1, ?_⟩
  intro z hz
  obtain ⟨a, ha⟩ := hL.2.exists
  let w : ℂ := (a : ℂ) + 1
  have hw : a < w.re := by simp [w]
  have h : ∀ᶠ s : ℂ in 𝓝 w, a < s.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hw)
  have hm : MeromorphicOn L Set.univ := fun s _ => hL.1 s
  have ht := hm.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ z) (Set.mem_univ w) hz
  apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hL.1 w)).mpr _ ht
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs using (ha s hs).2.1

private lemma add_one_tendsto (z : ℂ) :
    Tendsto (fun s : ℂ => s + 1) (𝓝[≠] z) (𝓝[≠] (z + 1)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.add continuous_const).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, add_left_inj] using hs

/-- The normalizing ratio has only finite orders. -/
theorem weightRatio_nonzero (hL : NonzeroMeromorphic L) : NonzeroMeromorphic (weightRatio L) := by
  apply nonzeroMeromorphic_of_eventually
  · intro z
    exact (hL.1 z).div ((hL.1 (z + 1)).comp_analyticAt (g := fun s => s + 1) (by fun_prop))
  · intro z
    filter_upwards [hL.eventually_ne_zero z,
      (add_one_tendsto z).eventually (hL.eventually_ne_zero (z + 1))] with s hs hs' using
      div_ne_zero hs hs'

private lemma ratio_prod {J : Type} {M : J → ℂ → ℂ} {S : Finset J}
    (he : MeromorphicEq L (∏ j ∈ S, M j)) :
    MeromorphicEq (weightRatio L) (∏ j ∈ S, weightRatio (M j)) := by
  intro z
  filter_upwards [he z, (he (z + 1)).comp_tendsto (add_one_tendsto z)] with s h0 h1
  simp only [Function.comp_apply] at h1
  simp only [weightRatio, h0, h1, Finset.prod_apply, Finset.prod_div_distrib]

private lemma shifted_L (hL : HasPartialL N p L) (d : ℂ)
    (he : ∀ i (s : ℂ), (p' i).eval ((N i : ℂ) ^ (-s)) =
      (p i).eval ((N i : ℂ) ^ (-(d + s)))) : HasPartialL N p' (fun s => L (d + s)) := by
  refine ⟨fun s => (hL.1 (d + s)).comp_analyticAt (g := fun w => d + w) (by fun_prop), ?_⟩
  obtain ⟨a, ha⟩ := hL.2.exists
  filter_upwards [eventually_ge_atTop (a - d.re)] with b hb
  intro s hs
  have hd : a < (d + s).re := by rw [Complex.add_re, add_comm]; exact sub_lt_iff_lt_add.mp (hb.trans_lt hs)
  simpa only [he] using ha (d + s) hd

variable {W : Type u} [Group W] [TopologicalSpace W] {R : TwistedMatrixLGroup W}
  {b : W → ComplexGL R.n}

private lemma inside (E : EndoscopicDatum R b) (t : twistFixed R)
    (ht : t.val ∈ neutral (twistFixed R)) : (t.val, (1 : W)) ∈ E.group := by
  have hc : (neutral (twistFixed R) : Set (ComplexGL R.n)) = connectedComponentIn (twistFixed R : Set (ComplexGL R.n)) 1 := by
    rw [connectedComponentIn_eq_image (twistFixed R).one_mem]
    rfl
  change t.val ∈ (neutral (twistFixed R) : Set _) at ht
  rw [hc] at ht
  change t.val ∈ {g | MonoidHom.inl (ComplexGL R.n) W g ∈ E.group}
  rw [E.dual_eq]
  refine connectedComponentIn_mono 1 ?_ ht
  intro z hz
  refine ⟨hz.1.1, ?_⟩
  have h : Commute (E.s * R.twist⁻¹) z :=
    congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp hz.1.2 (E.s * R.twist⁻¹, 1) E.s_mem)
  have h' : Commute R.twist z := hz.2 _ rfl
  simpa only [inv_mul_cancel_right] using (h.mul_left h').eq

variable {n : ℕ}

private lemma scalar_action {G Z : Subgroup (ComplexGL n)} {α : Z →* ℂˣ} (t : Z)
    {g : ComplexGL n} {X : Mat n} (h : matrixAd g X ∈ adjointWeight G Z α) :
    matrixAd (t.val * g) X = (α t : ℂ) • matrixAd g X := by
  have he := Module.End.mem_eigenspace_iff.mp (((Submodule.mem_iInf _).mp h.2) t)
  rw [← he]
  change (t.val * g).val * (X * ((t.val * g)⁻¹).val) =
    t.val.val * (g.val * (X * (g⁻¹).val) * (t.val⁻¹).val)
  simp only [mul_inv_rev, Units.val_mul, mul_assoc]

private lemma shifted_eval {G Z : Subgroup (ComplexGL n)} {α : Z →* ℂˣ} (t : ι → Z)
    {g : ι → ComplexGL n} (h : ∀ i, ∀ X ∈ adjointWeight G Z α, matrixAd (g i) X ∈ adjointWeight G Z α)
    (k : ∀ i, ∀ X ∈ adjointWeight G Z α, matrixAd ((t i).val * g i) X ∈ adjointWeight G Z α)
    (d : ℂ) (hN : ∀ i, 1 < N i) (ht : ∀ i, (α (t i) : ℂ) = (N i : ℂ) ^ (-d))
    (i : ι) (s : ℂ) :
    (adjointEuler _ (fun j => (t j).val * g j) k i).eval ((N i : ℂ) ^ (-s)) =
      (adjointEuler _ g h i).eval ((N i : ℂ) ^ (-(d + s))) := by
  have e : (matrixAd ((t i).val * g i)).restrict (k i) =
      (α (t i) : ℂ) • (matrixAd (g i)).restrict (h i) := by
    apply LinearMap.ext
    intro X
    exact Subtype.ext (scalar_action _ (h i _ X.property))
  have hn : (N i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN i; omega)
  unfold adjointEuler
  rw [eulerPolynomial_eval, eulerPolynomial_eval, e, smul_smul, ht, ← Complex.cpow_add _ _ hn,
    neg_add, add_comm (-s)]

/-- The shift, uniqueness of the translated continuation, and the product
identity for the normalizing ratios. -/
theorem spectralShift : SpectralShiftStatement.{u,v} := by
  intro W _ _ R G α ι N hN x hx V g h L hL
  have hn := hL.nonzeroMeromorphic
  refine ⟨hn, weightRatio_nonzero hn, ?_, ?_⟩
  · intro t d ht hd y a
    have k : ∀ i, ∀ X ∈ V, matrixAd (a i) X ∈ V := by
      intro i X hX
      change matrixAd ((t i).val * g i) X ∈ V
      rw [scalar_action _ (h i X hX)]
      exact V.smul_mem _ (h i X hX)
    have e : ∀ i (s : ℂ), (adjointEuler V a k i).eval ((N i : ℂ) ^ (-s)) =
        (adjointEuler V g h i).eval ((N i : ℂ) ^ (-(d + s))) := shifted_eval t h k d hN hd
    have hm := shifted_L hL d e
    refine ⟨?_, ?_, k, e, hm, fun _ hF => HasPartialL.unique hF hm⟩
    · intro i
      have hi : ((t i).val, (1 : W)) ∈ R.group := (t i).property.1.1
      simpa only [y, shiftedFrobenius, Prod.mul_def, one_mul] using R.group.mul_mem hi (hx i)
    · intro b E i hi
      simpa only [y, shiftedFrobenius, Prod.mul_def, one_mul] using E.group.mul_mem (inside E (t i) (ht i)) hi
  · intro b E hG ht ha hxE hnorm hc P
    obtain ⟨_, k, S, hs, _, hf⟩ := adjointLFactorization E G hG ht α ha N hN x hxE hnorm hc
    exact ⟨k, S, hs, fun M hM => ratio_prod (M := M) (S := S) ((hf M hM).2 L hL)⟩

end Langlands.Stabilization.Local.WeightedCharacters
