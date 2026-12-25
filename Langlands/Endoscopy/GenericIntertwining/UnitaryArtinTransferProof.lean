import Langlands.Endoscopy.GenericIntertwining.UnitaryArtinTransfer
import Langlands.HarmonicAnalysis.ConductorTransport

/-! # The two cosets in quadratic Weil transfer -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalReflection.Tower QuasiSplitUnitary Correspondence LocalClassField
open _root_.Langlands.LocalFactor.CommonClosure
open scoped Langlands.PadicField.CanonicalLocalField Classical Pointwise

universe u v

namespace UnitaryBlocks

/-- Transfer to a subgroup `H` of index two, computed with the left transversal
`{1, s⁻¹}` for any `s ∉ H`: for `x ∈ H` it is the image of `x * (s * x * s⁻¹)`,
and for `x ∉ H` it is the image of `x ^ 2`. The memberships are explicit
arguments. -/
theorem transfer_of_index_two {G : Type u} [Group G] (H : Subgroup G) [H.FiniteIndex]
    (hi : H.index = 2) {A : Type v} [CommGroup A] (φ : H →* A) (x s : G) (hs : s ∉ H) :
    (∀ (hx : x ∈ H) (hc : s * x * s⁻¹ ∈ H),
      φ.transfer x = φ (⟨x,hx⟩ * ⟨s * x * s⁻¹,hc⟩)) ∧
    (x ∉ H → ∀ h₂ : x ^ 2 ∈ H, φ.transfer x = φ ⟨x ^ 2,h₂⟩) := by
  let _ := H.fintypeQuotientOfFiniteIndex
  let a : G ⧸ H := (1 : G)
  let b : G ⧸ H := (s⁻¹ : G)
  have hab : a ≠ b := by
    change ¬ ((1 : G) : G ⧸ H) = ((s⁻¹ : G) : G ⧸ H)
    rw [QuotientGroup.eq]
    simpa using hs
  have hu : ({a,b} : Finset (G ⧸ H)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,← Nat.card_eq_fintype_card,← Subgroup.index_eq_card,hi]
    simp [hab]
  let f : G ⧸ H → G := fun q => if q = a then 1 else s⁻¹
  have hf (q) : (f q : G ⧸ H) = q := by
    have hq : q = a ∨ q = b := by
      simpa only [Finset.mem_insert,Finset.mem_singleton] using
        (show q ∈ ({a,b} : Finset (G ⧸ H)) by rw [hu]; exact Finset.mem_univ _)
    rcases hq with rfl | rfl <;> simp [f,Ne.symm hab] <;> rfl
  let T : H.LeftTransversal := ⟨Set.range f,Subgroup.isComplement_range_left hf⟩
  have ht (q) : (T.2.leftQuotientEquiv q : G) = f q :=
    Subgroup.IsComplement.leftQuotientEquiv_apply hf q
  have ha : x⁻¹ • a = a ↔ x ∈ H := by
    change ((x⁻¹ * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ _
    rw [QuotientGroup.eq]; simp
  have hb : x⁻¹ • b = a ↔ x ∉ H := by
    change ((x⁻¹ * s⁻¹ : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ _
    rw [QuotientGroup.eq]
    simp [Subgroup.mul_mem_iff_of_index_two hi,hs]
  constructor
  · intro hx hc
    rw [MonoidHom.transfer_def φ T]
    simp only [Subgroup.leftTransversals.diff,← hu, Finset.prod_insert (by simp [hab] : a ∉ ({b} : Finset _)),
      Finset.prod_singleton, ← map_mul]
    apply congrArg φ
    apply Subtype.ext
    simp [Subgroup.smul_apply_eq_smul_apply_inv_smul,ht,smul_eq_mul,
      f,ha,hb,hx,Ne.symm hab,mul_assoc]
  · intro hx h₂
    rw [MonoidHom.transfer_def φ T]
    simp only [Subgroup.leftTransversals.diff,← hu, Finset.prod_insert (by simp [hab] : a ∉ ({b} : Finset _)),
      Finset.prod_singleton, ← map_mul]
    apply congrArg φ
    apply Subtype.ext
    simp [Subgroup.smul_apply_eq_smul_apply_inv_smul,ht,smul_eq_mul,
      f,ha,hb,hx,Ne.symm hab,mul_assoc,pow_two]

end UnitaryBlocks

open UnitaryBlocks
attribute [local instance] QuasiSplitUnitary.intermediateAlgebra

/-- Proof of `UnitaryArtinTransferStatement`: the two coset formulas for
transfer at a lift of minus one, and the transported reciprocity candidate. -/
theorem unitaryArtinTransfer : UnitaryArtinTransferStatement.{u,v} := by
  intro p hp F D hd e he x hx s hs
  let B := baseExtension F
  let H := sub F D
  let τ := (abelianizationProjection H).toMonoidHom
  let ι := nestedWeilEquiv F B D bot_le
  have hi : H.index = 2 := (index_sub F D).trans hd
  have ht := transfer_of_index_two H hi τ x s hs
  have h := DFunLike.congr_fun (he.1.2.1 B D bot_le) (abelianizationProjection (base F) x)
  change e D (abelianizationMap (⟨ι.toMulEquiv.toMonoidHom,ι.continuous⟩ :
      H →ₜ* weilSubgroup F D) (τ.transfer x)) =
    B.unitsInclusion D bot_le (reciprocityUnits F e (baseExtension F) x) at h
  rw [hx,show B.unitsInclusion D bot_le (-1) = -1 from
    Units.map_neg_one (IntermediateField.inclusion (show B.field ≤ D.field from bot_le))] at h
  refine ⟨?_,?_,?_⟩
  · intro h₁ hc
    rw [ht.1 h₁ hc] at h
    exact h
  · intro h₁ h₂
    rw [ht.2 h₁ h₂] at h
    exact h
  · intro E κ
    let _ := (fieldData F D).topology
    let u := PadicField.ConductorTransport.unitsEquiv (D.asPadicField (p := p)) E κ
    let j := intermediateWeilOf F E D κ
    let r : ReciprocityCandidate E := ((abelianizationCongr j).trans (e D)).trans u
    refine ⟨r,fun z hz => ?_⟩
    change u (reciprocityUnits F e D (j (j.symm z))) = -1
    rw [j.apply_symm_apply, hz]
    exact Units.map_neg_one κ

end Langlands.Endoscopy.GenericIntertwining
