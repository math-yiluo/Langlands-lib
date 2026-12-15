import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalOneBlockImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalWeightSpectrum

/-! # Localizing by exterior counts -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric LeviTensor Langlands.Automorphic
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open UniversalEnvelopingAlgebra
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} (B : BlockShape N) (s : Fin B.length → ℂ) (p q : Fin B.length)
  {W : Type} [AddCommGroup W] [Module ℂ W]
  (G : GLProd ℂ (blockRanks B Unit) →ₗ⁅ℂ⁆ Module.End ℂ W)
  {J : Type} (U : J → Submodule ℂ W) (T : Submodule ℂ W)
local notation "M" => blockRanks B Unit
local notation "L" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ M))

/-- Test the possible parameters on each coefficient subspace using one
corrected block center. The real parts include the inducing shift. -/
def RealDiagonalCountBound (r m : ℕ) (b t : ℝ) (P D : J → ℕ) (pad : Multiset ℝ) : Prop :=
  ∀ (i : J) (a : Fin (B.size p) → ℂ),
    (∀ z : (glReal (B.size p)).envelopingCenter,
      (∀ x ∈ U i, lift ℂ G (realDiagonalBlockCenter B s p z).val x = 0) →
        realPairedNormalizedCharacter (Equiv.refl _) (fun _ => rfl) a z = 0) →
    RealDiagonalWeightSpectrum r m b t (P i) (D i)
      ((realDiagonalShiftedSupport a (s p)).map Complex.re + pad)

private theorem weight_of_no_annihilator (r m : ℕ) (b t : ℝ) (P D : J → ℕ) (pad : Multiset ℝ)
    (h : RealDiagonalCountBound B s p G U r m b t P D pad)
    (μ : ∀ i, Fin (M i) → ℂ) (i : J)
    (ha : ∀ y : L, matrixLeviDiagonalCharacter M μ y ≠ 0 → ¬ ∀ x ∈ U i, lift ℂ G y.val x = 0) :
    RealDiagonalWeightSpectrum r m b t (P i) (D i) ((realDiagonalBlockSupport B μ p).map Complex.re + pad) := by
  let σ := Equiv.refl (Fin (B.size p))
  have hσ : Function.Involutive σ := fun _ => rfl
  have he := realDiagonalBlockCenter_character B s p μ σ hσ
  rw [(realDiagonalBlockCenter_eq_iff B s p σ hσ _ μ).mp he]
  apply h i
  intro z hz
  exact Classical.byContradiction fun hn => ha _ ((DFunLike.congr_fun he z).trans_ne hn) hz

variable (r l m : ℕ) (b b' t u : ℝ) (P D P' D' : J → ℕ) (pad : Multiset ℝ)

/-- A spanning family indexed by exterior counts allows simultaneous removal
of the pieces with entries on the unshifted block. -/
def RealDiagonalCountProjectionStatement [Fintype J] : Prop :=
  p ≠ q → (∀ a, a = p ∨ a = q) →
  0 < r → 0 < l → 0 ≤ u → u ≤ t → |b-b'| ≤ t-u →
  (∀ i, P i + P' i = r*m) → (∀ i, D i + D' i = r*m) →
  (∀ S : Submodule ℂ W, (∀ i, U i ≤ S) → S = ⊤) →
  (∀ i, P' i = 0 → D' i = 0 → U i ≤ T) →
  (∀ y : L, ∀ x ∈ T, lift ℂ G y.val x ∈ T) →
  RealDiagonalCountBound B s p G U r m b (t+m) P D 0 →
  RealDiagonalCountBound B s q G U l m b' u P' D' pad →
  ∀ μ : ∀ a, Fin (M a) → ℂ,
    (∑ a, realDiagonalBlockSupport B μ a).map Complex.re + pad =
      realDiagonalStrings r b t + realDiagonalStrings l b' u →
    ∃ y : L, matrixLeviDiagonalCharacter M μ y ≠ 0 ∧ ∀ x, lift ℂ G y.val x ∈ T

theorem realDiagonalCountProjection [Fintype J] :
    RealDiagonalCountProjectionStatement B s p q G U T r l m b b' t u P D P' D' pad := by
  classical
  intro hne hall hr hl hu hut hb hP hD hspan h0 hT hp hq μ hμ
  have huniv : Finset.univ = ({p,q} : Finset (Fin B.length)) := by
    ext i
    simp [hall i]
  rw [huniv, Finset.sum_pair hne,Multiset.map_add,add_assoc] at hμ
  let ν := matrixLeviDiagonalCharacter M μ
  let A := (lift ℂ G).comp (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ M))).val
  have hex (i : J) : ∃ y : L, ν y ≠ 0 ∧ ∀ x ∈ U i, A y x ∈ T := by
    by_cases h : ∃ y : L, ν y ≠ 0 ∧ ∀ x ∈ U i, lift ℂ G y.val x = 0
    · obtain ⟨y,hy,hy'⟩ := h
      refine ⟨y,hy,fun x hx => ?_⟩
      rw [show A y x = 0 from hy' x hx]; exact T.zero_mem
    push Not at h
    have ha (y : L) (hy : ν y ≠ 0) : ¬ ∀ x ∈ U i, lift ℂ G y.val x = 0 := by
      obtain ⟨x,hx,hx'⟩ := h y hy
      exact fun he => hx' (he x hx)
    have hp' := weight_of_no_annihilator B s p G U _ _ _ _ _ _ _ hp μ i ha
    have hq' := weight_of_no_annihilator B s q G U _ _ _ _ _ _ _ hq μ i ha
    rw [add_zero] at hp'
    obtain ⟨hz,hz'⟩ := realDiagonalWeightSpectrum r l m b b' t u hr hl hu hut hb _ _ _ _
      (hP i) (hD i) _ _ hμ hp' hq'
    refine ⟨1,by rw [map_one]; exact one_ne_zero,?_⟩
    intro x hx
    rw [map_one,Module.End.one_apply]
    exact h0 i hz hz' hx
  choose y hy hy' using hex
  refine ⟨∏ i, y i, by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => hy i),?_⟩
  have ht : T.comap (A (∏ i, y i)) = ⊤ := by
    apply hspan
    intro i x hx
    rw [Submodule.mem_comap,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),map_mul,Module.End.mul_apply]
    exact hT _ _ (hy' i x hx)
  exact fun x => (show x ∈ T.comap (A (∏ i, y i)) by rw [ht]; exact Submodule.mem_top)

#check RealDiagonalCountProjectionStatement
end Langlands.NormalizedIntertwining.Archimedean
