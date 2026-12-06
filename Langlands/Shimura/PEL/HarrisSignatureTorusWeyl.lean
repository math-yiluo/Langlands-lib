import Langlands.Shimura.PEL.HarrisKottwitzWeylQuotient
import Langlands.Shimura.Unitary.SignatureTorusWeyl
import Mathlib.Topology.Algebra.Group.Units

/-! # The real torus normalizer in the Harris signature product -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

private theorem mem_normalizer_pi_iff {I : Type*} [DecidableEq I]
    {G : I → Type*} [∀ i, Group (G i)] (T : ∀ i, Subgroup (G i)) (g : ∀ i, G i) :
    g ∈ Subgroup.normalizer (Subgroup.pi Set.univ T : Set (∀ i, G i)) ↔
      ∀ i, g i ∈ Subgroup.normalizer (T i : Set (G i)) := by
  simp only [Subgroup.mem_normalizer_iff]
  constructor
  · intro hg i t
    have hconj : g * Pi.mulSingle i t * g⁻¹ = Pi.mulSingle i (g i * t * (g i)⁻¹) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [Pi.mulSingle_eq_of_ne hj]
    simpa only [hconj, Subgroup.mulSingle_mem_pi, Set.mem_univ, true_implies] using
      hg (Pi.mulSingle i t)
  · intro hg t
    simp only [Subgroup.mem_pi, Set.mem_univ, true_implies]
    exact forall_congr' fun i => hg i (t i)

/-- The positive rank of the Harris signature at `i`. -/
abbrev harrisPositiveRank (n : ℕ) {I : Type*} [DecidableEq I] (d i : I) : ℕ :=
  if i = d then n - 1 else n

variable {I : Type*} [DecidableEq I] (n : ℕ) (d : I)

local notation "rankAt" => harrisPositiveRank n d
local notation "U" i => signatureUnitary n (rankAt i)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "T" i => signatureDiagonalTorus n (rankAt i)
local notation "N" i => Subgroup.normalizer (T i : Set (U i))

/-- The Harris unitary group as a topological product of its signature factors. -/
def harrisSignatureProductEquiv : (σ).unitary ≃ₜ* (∀ i : I, U i) where
  toFun g i := ⟨MulEquiv.piUnits (g : (I → M)ˣ) i,
    ((signatureAdjoint n (rankAt i)).mem_unitary_iff _).mpr
      (congrFun (((σ).mem_unitary_iff _).mp g.property) i)⟩
  invFun g := ⟨MulEquiv.piUnits.symm fun i => (g i).val,
    ((σ).mem_unitary_iff _).mpr (funext fun i =>
      ((signatureAdjoint n (rankAt i)).mem_unitary_iff _).mp (g i).property)⟩
  left_inv g := Subtype.ext (MulEquiv.piUnits.left_inv (g : (I → M)ˣ))
  right_inv _ := funext fun _ => Subtype.ext rfl
  map_mul' _ _ := funext fun _ => Subtype.ext rfl
  continuous_toFun := continuous_pi fun i =>
    (((continuous_apply i).comp
      (ContinuousMulEquiv.piUnits : (I → M)ˣ ≃ₜ* (I → Mˣ)).continuous).comp
        continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((ContinuousMulEquiv.piUnits : (I → M)ˣ ≃ₜ* (I → Mˣ)).symm.continuous.comp
      (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))).subtype_mk _

@[simp] theorem harrisSignatureProductEquiv_symm_matrix (g : ∀ i : I, U i) (j : I) :
    ((harrisSignatureProductEquiv n d).symm g).val.val j = (g j).val.val := rfl

private abbrev harrisProductDiagonalTorus : Subgroup (∀ i : I, U i) :=
  Subgroup.pi Set.univ fun i => T i

/-- In the Harris unitary group the diagonal torus consists of the points diagonal in
every signature factor. -/
def harrisDiagonalTorus : Subgroup (σ).unitary :=
  (harrisProductDiagonalTorus n d).comap (harrisSignatureProductEquiv n d).toMonoidHom

local notation "N∞" =>
  Subgroup.normalizer (harrisDiagonalTorus n d : Set (AlgebraInvolution.unitary σ))

private theorem mem_harrisDiagonalTorus_normalizer_iff (g : (σ).unitary) :
    g ∈ N∞ ↔ ∀ i, harrisSignatureProductEquiv n d g i ∈ N i := by
  rw [harrisDiagonalTorus, ← Subgroup.comap_normalizer_eq_of_surjective _
    (harrisSignatureProductEquiv n d).surjective]
  exact mem_normalizer_pi_iff (fun i => T i) _

private def harrisDiagonalNormalizerEquiv : N∞ ≃* (∀ i : I, N i) where
  toFun g i := ⟨harrisSignatureProductEquiv n d g.val i,
    (mem_harrisDiagonalTorus_normalizer_iff n d g.val).mp g.property i⟩
  invFun g := ⟨(harrisSignatureProductEquiv n d).symm (fun i => (g i).val), by
    apply (mem_harrisDiagonalTorus_normalizer_iff n d _).mpr
    rw [(harrisSignatureProductEquiv n d).apply_symm_apply]
    exact fun i => (g i).property⟩
  left_inv g := Subtype.ext ((harrisSignatureProductEquiv n d).symm_apply_apply g.val)
  right_inv g := by
    funext i
    apply Subtype.ext
    exact congrFun ((harrisSignatureProductEquiv n d).apply_symm_apply (fun j => (g j).val)) i
  map_mul' a b := by
    funext i
    apply Subtype.ext
    exact congrFun ((harrisSignatureProductEquiv n d).map_mul a.val b.val) i

/-- The permutation action of the normalizer of the diagonal Harris torus. -/
def harrisNormalizerPermutation : N∞ →* (I → Equiv.Perm (Fin n)) :=
  (MonoidHom.pi fun i => (signatureNormalizerPermutation n (rankAt i)).comp
    (Pi.evalMonoidHom (fun j => N j) i)).comp (harrisDiagonalNormalizerEquiv n d).toMonoidHom

/-- Its image, inside the complex permutation group, is the Harris signature subgroup. -/
theorem harrisNormalizerPermutation_range (hn : 0 < n) :
    (harrisNormalizerPermutation n d).range = harrisSignatureWeylSubgroup d hn := by
  ext w
  rw [mem_harrisSignatureWeylSubgroup_iff d hn]
  change (∃ g, harrisNormalizerPermutation n d g = w) ↔
    ∀ i j, (w i j).val < rankAt i ↔ j.val < rankAt i
  constructor
  · rintro ⟨g, rfl⟩ i j
    exact signatureNormalizerPermutation_preserves (harrisDiagonalNormalizerEquiv n d g i) j
  · intro hw
    have h (i : I) :=
      (mem_signatureNormalizerPermutation_range_iff (w i) (r := rankAt i)).mpr (hw i)
    choose g hg using h
    refine ⟨(harrisDiagonalNormalizerEquiv n d).symm g, ?_⟩
    funext i
    change signatureNormalizerPermutation n (rankAt i)
       (harrisDiagonalNormalizerEquiv n d ((harrisDiagonalNormalizerEquiv n d).symm g) i) = w i
    rw [MulEquiv.apply_symm_apply]
    exact hg i

/-- The permutation action is faithful modulo the real diagonal torus. -/
theorem harrisNormalizerPermutation_ker :
    (harrisNormalizerPermutation n d).ker = (harrisDiagonalTorus n d).subgroupOf N∞ := by
  ext g
  change harrisNormalizerPermutation n d g = 1 ↔ g.val ∈ harrisDiagonalTorus n d
  rw [funext_iff]
  change (∀ i, signatureNormalizerPermutation n (rankAt i)
    (harrisDiagonalNormalizerEquiv n d g i) = 1) ↔
    ∀ i, i ∈ Set.univ → (harrisSignatureProductEquiv n d g.val i) ∈ T i
  simp only [Set.mem_univ, true_implies]
  apply forall_congr'
  intro i
  change harrisDiagonalNormalizerEquiv n d g i ∈
    (signatureNormalizerPermutation n (rankAt i)).ker ↔ _
  rw [signatureNormalizerPermutation_ker]
  rfl

/-- The real normalizer modulo the diagonal Harris torus has the permutation
coordinates used in `HarrisWeylQuotient`. -/
def harrisDiagonalWeylEquiv (hn : 0 < n) :
    (N∞ ⧸ (harrisDiagonalTorus n d).subgroupOf N∞) ≃* harrisSignatureWeylSubgroup d hn :=
  (QuotientGroup.quotientMulEquivOfEq (harrisNormalizerPermutation_ker n d).symm).trans
    ((QuotientGroup.quotientKerEquivRange (harrisNormalizerPermutation n d)).trans
      (MulEquiv.subgroupCongr (harrisNormalizerPermutation_range n d hn)))

end Langlands.Shimura.KottwitzReal
