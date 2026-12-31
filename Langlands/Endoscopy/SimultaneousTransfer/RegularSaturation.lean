import Langlands.Endoscopy.SimultaneousTransfer.RegularNormBound
import Langlands.Endoscopy.SimultaneousTransfer.RegularOrbit
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleSlice
import Langlands.TraceFormula.TwistedSupportCompact

/-! # Closed rational saturation of compact sets of regular twisted points -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology QuotientIntegration
open scoped PointInstances

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

namespace RegularSlice
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (α : G ≅ G)

/-- Union of rational twisted conjugacy classes meeting the set. -/
def saturation (S : Set (rationalPoints G)) : Set (rationalPoints G) :=
  {y | ∃ p ∈ S, ∃ g, (rationalTwist α).conj g p = y}

variable {α} {p : rationalPoints G}

private theorem fixes_translate (m : RegularModel α p) {u : rationalPoints G}
    (hu : u ∈ (rationalTwist α).centralizer p) :
    neutralPoints m.i ≤ (rationalTwist α).centralizer (u * p) := by
  intro g hg
  have hg' := (schemeCentralizer G α p m.Z m.i m.represents).2.1 hg
  have he : g⁻¹ * p * rationalPoints.map α.hom g = p := hg'
  change g⁻¹ * (u * p) * rationalPoints.map α.hom g = u * p
  rw [← mul_assoc, (m.commute (((rationalTwist α).centralizer p).inv_mem hg') hu).eq,
    mul_assoc u, mul_assoc u, he]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α)
include hG hα

/-- The rational conjugacy relation is closed at any pair with regular second point. -/
theorem separate_orbits (m : RegularModel α p) {y : rationalPoints G}
    (hy : ∀ g, (rationalTwist α).conj g p ≠ y) :
    ∀ᶠ z : rationalPoints G × rationalPoints G in 𝓝 (y, p),
      ∀ g, (rationalTwist α).conj g z.2 ≠ z.1 := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨C, hc, hcy⟩ := exists_compact_mem_nhds y
  obtain ⟨K, hK, hnear⟩ := compact_regular hG hα m hc
  have hproper := semisimpleOrbitProper G hG α hα p m.toSemisimpleModel
    (schemeCentralizer G α p m.Z m.i m.represents).2.1
  have ho := leftQuotient_isOpenQuotientMap (neutralPoints m.i)
  obtain ⟨L, hl, hcov⟩ := TraceFormula.exists_isCompact_subset_image_of_isOpenMap ho.isOpenMap
    ho.surjective (hproper.isCompact_preimage hK)
  have hs : ∀ᶠ z : rationalPoints G × rationalPoints G in 𝓝 (y, p),
      ∀ a ∈ L, (rationalTwist α).conj a z.2 ≠ z.1 := by
    apply hl.eventually_forall_of_forall_eventually
    intro g _
    have ht : Continuous fun z : (rationalPoints G × rationalPoints G) × rationalPoints G =>
        (rationalTwist α).conj z.2 z.1.2 :=
      (continuous_snd.inv.mul continuous_fst.snd).mul
        ((continuous_rationalPointMap F α.hom.hom.hom).comp continuous_snd)
    exact (isOpen_ne_fun ht continuous_fst.fst).mem_nhds (hy g)
  obtain ⟨U, hu, V, hv, he⟩ := mem_nhds_prod_iff.mp hs
  have ht : Tendsto (fun u => u * p) (𝓝 (1 : rationalPoints G)) (𝓝 p) := by
    simpa only [one_mul] using
      (show Continuous (fun u : rationalPoints G => u * p) from continuous_id.mul continuous_const).tendsto 1
  have hslice := m.toSemisimpleModel.near hG hα (ht (inter_mem hv hnear))
  filter_upwards [((continuous_fst.tendsto (y, p)).eventually (inter_mem hu hcy)),
    (continuous_snd.tendsto (y, p)).eventually hslice] with z hz hz'
  obtain ⟨u, ⟨huv, hub⟩, hc', g, hg⟩ := hz'
  intro b hb
  rw [← hg, ← TwistedSpace.conj_mul] at hb
  have hq : (rationalTwist α).conj (g * b) p ∈ K := by
    apply hub (by rwa [mul_inv_cancel_right])
    rw [hb]
    exact hz.2
  obtain ⟨a, ha, eq⟩ := hcov (a := leftQuotientMap (neutralPoints m.i) (g * b)) hq
  have he' := congrArg (cosetOrbit (rationalTwist α) (u * p) (fixes_translate m hc')) eq
  exact he (Set.mk_mem_prod hz.1 huv) a ha (he'.trans hb)

/-- Compact regular sets have closed saturation even in the ambient point space. -/
theorem isClosed_saturation {S : Set (rationalPoints G)} (hc : IsCompact S)
    (hr : ∀ q ∈ S, Nonempty (RegularModel α q)) : IsClosed (saturation α S) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have h : ∀ᶠ x in 𝓝 y, ∀ q ∈ S, ∀ g, (rationalTwist α).conj g q ≠ x := by
    apply hc.eventually_forall_of_forall_eventually
    exact fun q hq => separate_orbits hG hα (hr q hq).some fun g he => hy ⟨q, hq, g, he⟩
  filter_upwards [h] with x hx
  rintro ⟨q, hq, g, he⟩
  exact hx q hq g he

end RegularSlice
end Langlands.Endoscopy.SimultaneousTransfer
