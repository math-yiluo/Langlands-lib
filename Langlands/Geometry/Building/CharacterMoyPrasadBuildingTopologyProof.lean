import Langlands.Geometry.Building.CharacterMoyPrasadBuildingTopologyStatement
import Langlands.Geometry.Building.CharacterMoyPrasadTopologyProof
import Langlands.Geometry.Building.KPCharacterMoyPrasadDescentProof
import Langlands.BruhatTits.IntegralModels.Transport.Model
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupTheory.SubgroupConjugation

/-! # The classical filtration at arbitrary points of the reduced building -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology Filter Set
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels
open Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology

namespace Langlands.Geometry.Building

/-- Transport all topology and jump assertions by a fixed conjugation. -/
theorem HasMoyPrasadTopology.conjugate {A : Type u} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] {p : ℕ} {J Jplus : ℝ≥0 → Subgroup A}
    (h : HasMoyPrasadTopology p J Jplus) (g : A) :
    HasMoyPrasadTopology p (fun r => (J r).map (MulAut.conj g).toMonoidHom)
      (fun r => (Jplus r).map (MulAut.conj g).toMonoidHom) := by
  let f := (MulAut.conj g).toMonoidHom
  let e := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
  have he : e 1 = 1 := map_one f
  have hb (K : ℝ≥0 → Subgroup A)
      (hk : (𝓝 (1 : A)).HasBasis (fun _ : ℝ≥0 => True) (fun r => (K r : Set A))) :
      (𝓝 (1 : A)).HasBasis (fun _ : ℝ≥0 => True) (fun r => ((K r).map f : Set A)) := by
    have hm := hk.map e
    rw [e.map_nhds_eq, he] at hm
    exact hm
  have hn {H : Subgroup A} (hH : H ≤ J 0) (hn : (H.subgroupOf (J 0)).Normal) :
      ((H.map f).subgroupOf ((J 0).map f)).Normal := by
    apply (Subgroup.normal_subgroupOf_iff_le_normalizer (Subgroup.map_mono hH)).mpr
    exact (Subgroup.map_mono ((Subgroup.normal_subgroupOf_iff_le_normalizer hH).mp hn)).trans
      (Subgroup.le_normalizer_map f)
  refine ⟨fun _ _ hrs => Subgroup.map_mono (h.antitone hrs),
    fun _ _ hrs => Subgroup.map_mono (h.antitonePlus hrs), ?_,
    fun r => e.isOpenMap _ (h.isOpen r), fun r => (h.isCompact r).image e.continuous,
    fun r => e.isOpenMap _ (h.isOpenPlus r), fun r => (h.isCompactPlus r).image e.continuous,
    hb J h.basis, hb Jplus h.basisPlus, ?_, ?_, ?_,
    fun r => hn (h.antitone zero_le) (h.normal r), ?_,
    fun r hr => (h.proP r hr).conjugate g, fun r => (h.proPPlus r).conjugate g⟩
  · intro r z
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨s, hs, has⟩ := (h.mem_plus r a).mp ha
      exact ⟨s, hs, a, has, rfl⟩
    · rintro ⟨s, hs, a, ha, rfl⟩
      exact ⟨a, (h.mem_plus r a).mpr ⟨s, hs, ha⟩, rfl⟩
  · intro b
    exact (h.finite_jumps b).subset fun r hr =>
      ⟨hr.1, fun heq => hr.2 (congrArg (Subgroup.map f) heq)⟩
  · intro r
    obtain ⟨t, ht, hc⟩ := h.right_const r
    exact ⟨t, ht, fun s hs hst => congrArg (Subgroup.map f) (hc s hs hst)⟩
  · intro r hr
    obtain ⟨t, ht, hc⟩ := h.left_const r hr
    exact ⟨t, ht, fun s hs hsr => congrArg (Subgroup.map f) (hc s hs hsr)⟩
  · intro r
    apply hn _ (h.normalPlus r)
    intro a ha
    obtain ⟨s, _, has⟩ := (h.mem_plus r a).mp ha
    exact h.antitone zero_le has

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

/-- Descent in one apartment and conjugation of the neutral model and quotient
give the full topology and kernel conclusions at every point. -/
theorem characterMoyPrasadBuildingTopology :
    CharacterMoyPrasadBuildingTopologyStatement.{u} := by
  have hd := characterMoyPrasadDescent.{u}
  intro F _ _ _ _ G _ P hP y
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  refine ⟨?_, (P.characterMoyPrasad_zero hP y _).mp rfl, ?_⟩
  · obtain ⟨g, x, rfl⟩ := P.exists_smul_apartmentMap y
    obtain ⟨t, L⟩ := P.unramifiedApartmentLift
    have ht := (characterMoyPrasadTopology F G P hP t L x).2.1
    have hw := funext fun r => (hd F G P hP t L x r).1
    have hs := funext fun r => (hd F G P hP t L x r).2.1
    rw [hw, hs] at ht
    rw [funext (P.characterMoyPrasad_smul hP g (P.apartmentMap x)),
      funext (P.characterMoyPrasadPlus_smul hP g (P.apartmentMap x)),
      funext (P.characterMoyPrasad_apartmentMap hP x),
      funext (P.characterMoyPrasadPlus_apartmentMap hP x)]
    exact ht.conjugate g
  · obtain ⟨g, x, rfl⟩ := P.exists_smul_apartmentMap y
    obtain ⟨t, L⟩ := P.unramifiedApartmentLift
    obtain ⟨⟨D, Q, hD, hQ⟩, hall⟩ := (characterMoyPrasadTopology F G P hP t L x).2.2
    obtain ⟨h0, hp, _⟩ := hall D Q hD hQ
    have h0' := h0.trans (hd F G P hP t L x 0).1
    have hp' := hp.trans (hd F G P hP t L x 0).2.1
    let f := G.innerIso g
    have hr : (Q.transport f).IsReductiveQuotient := hQ
    have hpos : (Q.transport f).positivePoints =
        P.characterMoyPrasadPlus hP (g • P.apartmentMap x) 0 := by
      rw [Q.transport_positivePoints f, hp', P.characterMoyPrasadPlus_smul,
        P.characterMoyPrasadPlus_apartmentMap, rationalPoints_map_innerIso g]
    refine ⟨D.transport f, Q.transport f, hr, ?_, hpos, ?_⟩
    · rw [D.transport_neutral_integralPoints f, h0', P.characterMoyPrasad_smul,
        P.characterMoyPrasad_apartmentMap, rationalPoints_map_innerIso g]
    · rw [(Q.transport f).ker_parahoricReduction hr.2.1, hpos]

end Langlands.Geometry.Building
