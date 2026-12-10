import Langlands.BaseChange.Unitary.FrobeniusUnitaryGroup
import Langlands.BaseChange.Unitary.KottwitzFixedPoint
import Langlands.Group.GL.LocalFieldTopology

/-!
# The fixed groups of the unitary Frobenius model
-/

set_option autoImplicit false

open Topology
open Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary

noncomputable section

private def subgroupEquivOfEmbedding {H A : Type*} [Group H] [Group A]
    [TopologicalSpace H] [TopologicalSpace A] (f : H →* A) (hf : IsEmbedding f)
    (S : Subgroup A) (hS : ∀ a, a ∈ S ↔ a ∈ f.range) : H ≃ₜ* S := by
  let g := f.codRestrict S fun x => (hS _).mpr ⟨x, rfl⟩
  have hg : IsEmbedding g := hf.codRestrict _ _
  let e := MulEquiv.ofBijective g ⟨hg.injective, fun a => by
    obtain ⟨x, hx⟩ := (hS a).mp a.property
    exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨e, hg.continuous, hg.isInducing.continuous_iff.mpr ?_⟩
  have h : (g : H → S) ∘ e.symm = id := funext e.apply_symm_apply
  change Continuous ((g : H → S) ∘ (e.symm : S → H))
  rw [h]
  exact continuous_id

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (D : UnramifiedUnitaryDatum n) [LinearOrder D.W]

/-- Kottwitz's level for the datum. -/
abbrev frobeniusLevel := D.frobeniusModel.kottwitz

/-- The quadratic twist uses one iteration of Frobenius. -/
def frobeniusTwist : KottwitzTwist D.frobeniusLevel.l :=
  ⟨1, 1, 1, by change (1 : ℤ) * 2 - 1 * 1 = 1; decide⟩

/-- The square-fixed point group is the linear group. -/
def frobeniusHEquiv : D.H ≃ₜ* D.frobeniusLevel.GE :=
  subgroupEquivOfEmbedding D.frobeniusModel.embed D.frobeniusModel.isEmbedding_embed
    D.frobeniusLevel.GE D.frobeniusModel.fixed_iff

@[simp] theorem frobeniusHEquiv_val (x : D.H) :
    ((D.frobeniusHEquiv x : D.frobeniusLevel.GE) : D.frobeniusModel.Ambient) =
      D.frobeniusModel.embed x := rfl

/-- The Frobenius fixed point group is the unitary group. -/
def frobeniusGEquiv : D.G ≃ₜ* D.frobeniusLevel.G := by
  let M := D.frobeniusModel
  have ht : M.twist = D.twist := D.frobeniusModel_twist
  refine subgroupEquivOfEmbedding (M.embed.comp D.G.subtype)
    (M.isEmbedding_embed.comp IsEmbedding.subtypeVal) D.frobeniusLevel.G fun a => ?_
  change M.σ a = a ↔ a ∈ (M.embed.comp D.G.subtype).range
  constructor
  · intro ha
    have ha₂ : (M.σ ^ 2) a = a := by rw [pow_two, MulAut.mul_apply, ha, ha]
    obtain ⟨g, rfl⟩ := (M.fixed_iff a).mp ha₂
    have hg : D.twist g = g := by
      apply M.isEmbedding_embed.injective
      exact (congrArg (fun t : MulAut D.H => M.embed (t g)) ht.symm).trans
        ((M.σ_embed g).symm.trans ha)
    exact ⟨⟨g, (D.mem_G_iff g).mpr hg⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    change M.σ (M.embed g.val) = M.embed g.val
    exact (M.σ_embed g.val).trans
      ((congrArg (fun t : MulAut D.H => M.embed (t g.val)) ht).trans
        (congrArg M.embed (D.twist_coe_G g)))

@[simp] theorem frobeniusGEquiv_val (x : D.G) :
    ((D.frobeniusGEquiv x : D.frobeniusLevel.G) : D.frobeniusModel.Ambient) =
      D.frobeniusModel.embed x.val := rfl

theorem frobeniusHEquiv_twist (x : D.H) :
    D.frobeniusHEquiv (D.twist x) = D.frobeniusLevel.theta D.frobeniusTwist (D.frobeniusHEquiv x) := by
  apply Subtype.ext
  rw [KottwitzLevel.theta_apply, show D.frobeniusTwist.j = 1 from rfl, zpow_one,
    D.frobeniusHEquiv_val, D.frobeniusHEquiv_val]
  rw [← D.frobeniusModel_twist]
  exact (D.frobeniusModel.σ_embed x).symm

theorem frobeniusHEquiv_mem_level (x : D.H) :
    D.frobeniusHEquiv x ∈ D.frobeniusLevel.KE ↔ x ∈ D.KH.subgroup := by
  change D.frobeniusModel.embed x ∈ D.frobeniusModel.integralMap.range ↔ _
  rw [D.frobeniusModel.mem_level_iff, D.frobeniusModel_level]

theorem frobeniusGEquiv_mem_level (x : D.G) :
    D.frobeniusGEquiv x ∈ D.frobeniusLevel.K ↔ x ∈ D.KG.subgroup := by
  change ((D.frobeniusGEquiv x : D.frobeniusLevel.G) : D.frobeniusModel.Ambient) ∈
    D.frobeniusModel.integralMap.range ↔ x.val ∈ D.KH.subgroup
  rw [D.frobeniusGEquiv_val, D.frobeniusModel.mem_level_iff, D.frobeniusModel_level]

theorem frobeniusHEquiv_norm (x : D.H) :
    D.frobeniusLevel.norm D.frobeniusTwist (D.frobeniusHEquiv x) = D.frobeniusHEquiv (D.norm x) := by
  change (([0, 1] : List ℕ).map fun i =>
      (D.frobeniusLevel.theta D.frobeniusTwist ^ i) (D.frobeniusHEquiv x)).prod =
    D.frobeniusHEquiv (x * D.twist x)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_zero,
    pow_one, MulAut.one_apply, mul_one, map_mul, D.frobeniusHEquiv_twist]

theorem isCompact_frobeniusLevel_KE : IsCompact (D.frobeniusLevel.KE : Set D.frobeniusLevel.GE) := by
  have h : D.frobeniusHEquiv '' (D.KH.subgroup : Set D.H) = D.frobeniusLevel.KE := by
    ext a
    obtain ⟨x, rfl⟩ := D.frobeniusHEquiv.surjective a
    rw [Set.mem_image, SetLike.mem_coe, D.frobeniusHEquiv_mem_level]
    exact ⟨fun ⟨y, hy, he⟩ => D.frobeniusHEquiv.injective he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  rw [← h]
  exact D.KH.isCompact.image D.frobeniusHEquiv.continuous

theorem isOpen_frobeniusLevel_KE : IsOpen (D.frobeniusLevel.KE : Set D.frobeniusLevel.GE) := by
  apply D.frobeniusHEquiv.toHomeomorph.isOpen_preimage.mp
  rw [show D.frobeniusHEquiv.toHomeomorph ⁻¹' (D.frobeniusLevel.KE : Set D.frobeniusLevel.GE) =
    (D.KH.subgroup : Set D.H) from Set.ext D.frobeniusHEquiv_mem_level]
  exact D.KH.openSubgroup.isOpen

omit [LinearOrder D.W] in
theorem locallyCompactSpace_H : LocallyCompactSpace D.H := by
  let (w : D.W) : LocallyCompactSpace (Matrix (Fin n) (Fin n) (D.B w)) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → D.B w))
  infer_instance

omit [LinearOrder D.W] in
theorem secondCountableTopology_H : SecondCountableTopology D.H := by
  let (w : D.W) : SecondCountableTopology (D.B w) :=
    Langlands.LocalFieldTopology.secondCountableTopology _
  let (w : D.W) : SecondCountableTopology (Matrix (Fin n) (Fin n) (D.B w)) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → D.B w))
  let : SecondCountableTopology D.R := inferInstanceAs (SecondCountableTopology (∀ w : D.W,
    Matrix (Fin n) (Fin n) (D.B w)))
  let : SecondCountableTopology D.Rᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

theorem locallyCompactSpace_frobeniusLevel_GE : LocallyCompactSpace D.frobeniusLevel.GE := by
  let := D.locallyCompactSpace_H
  exact D.frobeniusHEquiv.toHomeomorph.locallyCompactSpace_iff.mp inferInstance

theorem secondCountableTopology_frobeniusLevel_GE : SecondCountableTopology D.frobeniusLevel.GE := by
  let := D.secondCountableTopology_H
  exact D.frobeniusHEquiv.symm.toHomeomorph.secondCountableTopology

theorem conjugate_of_correspondsThrough
    {x : D.G} {δ : D.H} {c : D.frobeniusModel.Ambient}
    (hc : D.frobeniusLevel.correspondsThrough D.frobeniusTwist
      (D.frobeniusGEquiv x) (D.frobeniusHEquiv δ) c) :
    ∃ h : D.H, MulAut.conj h x.val = D.norm δ := by
  have hn := ((kottwitzFixedPointCorrespondence D.frobeniusLevel D.frobeniusTwist).1
    (D.frobeniusGEquiv x) (D.frobeniusHEquiv δ) c hc).1
  rw [D.frobeniusHEquiv_norm, D.frobeniusHEquiv_val, D.frobeniusGEquiv_val] at hn
  exact D.frobeniusModel.conjugacy_descends c hn.symm

end UnramifiedUnitaryDatum

end

end Langlands.BaseChange.Unitary
