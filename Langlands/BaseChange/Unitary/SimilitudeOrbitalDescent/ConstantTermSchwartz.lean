import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ConstantTerm
import Langlands.BaseChange.Unitary.SimilitudeLocalTopology
import Langlands.HarmonicAnalysis.Distribution.RenardCenterCriteriaProof
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! # Constant terms of Schwartz–Bruhat functions

The normalized constant term along a standard parabolic subgroup of a Schwartz–Bruhat function
on a unitary similitude group is a Schwartz–Bruhat function on the standard Levi subgroup. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Filter
open Langlands.HarmonicAnalysis
open scoped Pointwise

namespace Langlands.BaseChange.Unitary

universe u v r

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] {n : ℕ}
  [NeZero n] (C : SimilitudeModel.{u, v} S n) (P : StandardLeviShape C.unitary)

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

/-- The normalized constant term of a Schwartz–Bruhat function has compact support: its
support lies in the projection to the Levi of `P ∩ K · supp f · K`. -/
theorem hasCompactSupport_normalizedConstantTerm_of_schwartzBruhat (θ : C.G →* C.G)
    (hθ : ∀ k ∈ C.K.subgroup, θ k ∈ C.K.subgroup) (f : SchwartzBruhat C.G) :
    HasCompactSupport (C.normalizedConstantTerm P θ f) := by
  let K : Set C.G := C.K.subgroup
  have hK : IsCompact K := C.K.isCompact
  let T : Set C.G := K * tsupport f * K
  have hT : IsCompact T := (hK.mul f.hasCompactSupport).mul hK
  let A : Set (C.standardParabolic P) := Subtype.val ⁻¹' T
  have hA : IsCompact A :=
    (show IsClosedEmbedding (Subtype.val : C.standardParabolic P → C.G) from
      ⟨IsEmbedding.subtypeVal, by simpa using C.isClosed_standardParabolic P⟩).isCompact_preimage
      hT
  have hc : Continuous (C.parabolicLevi P) := continuous_induced_rng.2 (C.continuous_parabolicLevi P)
  refine HasCompactSupport.intro (hA.image hc) fun m hm => ?_
  have h : ∀ u : C.parabolicRadical P, ∀ k ∈ (C.K.subgroup : Set C.G),
      f (k⁻¹ * m.val * u.val * θ k) = 0 := by
    intro u k hk
    by_contra hne
    apply hm
    refine ⟨⟨m.val * u.val, (C.standardParabolic P).mul_mem
      (C.standardLevi_le_standardParabolic P m.property)
      (C.parabolicRadical_le_standardParabolic P u.property)⟩, ?_,
      C.parabolicLevi_mul_radical P m.property u.property⟩
    change m.val * u.val ∈ T
    exact ⟨k * (k⁻¹ * m.val * u.val * θ k), ⟨k, hk, _, subset_tsupport _ hne, rfl⟩, (θ k)⁻¹,
      inv_mem (hθ k hk), by group⟩
  unfold normalizedConstantTerm
  have h0 : ∀ u : C.parabolicRadical P, (∫ k in (C.K.subgroup : Set C.G),
      f (k⁻¹ * m.val * u.val * θ k) ∂C.normalizedHaar) = 0 :=
    fun u => setIntegral_eq_zero_of_forall_eq_zero fun k hk => h u k hk
  simp only [h0, integral_zero, mul_zero]

/-- Right translation by a point `m'` of `K` in the Levi fixes the normalized constant term
when `f` is right invariant under a subgroup containing all `θ(k)⁻¹ m' θ(k)`, `k ∈ K`. -/
theorem normalizedConstantTerm_mul_right_of_conj_mem (θ : C.G →* C.G)
    (f : SchwartzBruhat C.G) (V : Subgroup C.G) (hfV : ∀ g : C.G, ∀ v ∈ V, f (g * v) = f g)
    (m m' : C.standardLevi P) (hm'K : m'.val ∈ C.K.subgroup)
    (hm'V : ∀ k ∈ C.K.subgroup, (θ k)⁻¹ * m'.val * θ k ∈ V) :
    C.normalizedConstantTerm P θ f (m * m') = C.normalizedConstantTerm P θ f m := by
  have hδ := C.parabolicModulus_eq_one_of_mem_K P m' hm'K
  unfold normalizedConstantTerm
  rw [C.parabolicModulus_mul, hδ, mul_one]
  congr 1
  let I : C.parabolicRadical P → ℂ := fun u => ∫ k in (C.K.subgroup : Set C.G),
    f (k⁻¹ * m.val * u.val * θ k) ∂C.normalizedHaar
  have hI : ∫ u, I u ∂(C.parabolicRadicalHaar P).map (C.parabolicConj P m') =
      ∫ u, I (C.parabolicConj P m' u) ∂C.parabolicRadicalHaar P :=
    (C.parabolicConj P m').toHomeomorph.measurableEmbedding.integral_map _
  rw [C.map_parabolicConj_of_parabolicModulus_eq_one P m' hδ] at hI
  refine (integral_congr_ae (Eventually.of_forall fun u => ?_)).trans hI.symm
  refine setIntegral_congr_fun C.K.openSubgroup.isOpen.measurableSet fun k hk => ?_
  change f (k⁻¹ * (m.val * m'.val) * u.val * θ k) =
    f (k⁻¹ * m.val * (m'.val * u.val * m'.val⁻¹) * θ k)
  have h := hfV (k⁻¹ * m.val * (m'.val * u.val * m'.val⁻¹) * θ k) _ (hm'V k hk)
  rw [← h]
  group

/-- The normalized constant term of a Schwartz–Bruhat function is a Schwartz–Bruhat function
on the standard Levi subgroup. -/
theorem normalizedConstantTerm_mem_of_schwartzBruhat (θ : C.G →* C.G)
    (hθ : ∀ k ∈ C.K.subgroup, θ k ∈ C.K.subgroup) (f : SchwartzBruhat C.G) :
    C.normalizedConstantTerm P θ f ∈ schwartzBruhatSubmodule (C.standardLevi P) := by
  obtain ⟨V, -, -, hV⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance C.G {f} ⊤
  have hfV : ∀ g : C.G, ∀ v ∈ V.toSubgroup, f (g * v) = f g :=
    fun g v hv => (hV f (Finset.mem_singleton_self f)).2 ⟨v, hv⟩ g
  obtain ⟨W, hW⟩ := Distribution.RenardCenter.exists_openSubgroup_conj_mem
    (C.K.subgroup : Set C.G) C.K.isCompact V
  let W' : Subgroup (C.standardLevi P) :=
    (W.toSubgroup ⊓ C.K.subgroup).comap (C.standardLevi P).subtype
  have hW' : IsOpen (W' : Set (C.standardLevi P)) :=
    (W.isOpen.inter C.K.openSubgroup.isOpen).preimage continuous_subtype_val
  refine ⟨isLocallyConstant_of_mul_right_invariant W' hW' _ fun m m' hm' =>
      C.normalizedConstantTerm_mul_right_of_conj_mem P θ f V.toSubgroup hfV m m' hm'.2
        fun k hk => ?_,
    C.hasCompactSupport_normalizedConstantTerm_of_schwartzBruhat P θ hθ f⟩
  have h := hW _ (inv_mem (hθ k hk)) _ hm'.1
  rwa [inv_inv] at h

end SimilitudeModel

end Langlands.BaseChange.Unitary
