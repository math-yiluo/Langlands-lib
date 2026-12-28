import Langlands.Endoscopy.SimultaneousTransfer.NormFamily
import Langlands.Endoscopy.SimultaneousTransfer.MatchingVolume
import Langlands.Endoscopy.SimultaneousTransfer.StableLocal

/-! # Full orbital measures along a norm chart -/
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme QuotientIntegration
open scoped PointInstances
open private RegularSlice.subgroup_equiv from Langlands.Endoscopy.SimultaneousTransfer.StableLocal
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

section Components
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {dg : Measure G}
  {H K Z W : Subgroup G}

/-- An orbital measure together with its stabilizer, for comparisons across points. -/
def OrbitMeasure.packed (m : OrbitMeasure dg H) : Σ L, OrbitMeasure dg L := ⟨H, m⟩

variable [LocallyCompactSpace G]

theorem OrbitMeasure.eq_of_dh {m n : OrbitMeasure dg H} (h : m.dh = n.dh) : m = n := by
  obtain ⟨hm, dm, vm, cm⟩ := m
  obtain ⟨hn, dn, vn, cn⟩ := n
  change dm = dn at h
  subst dn
  have hv := IsCompatible.unique hm cm cn
  subst vn
  rfl

theorem OrbitMeasure.packed_eq {m : OrbitMeasure dg H} {n : OrbitMeasure dg K} (h : H = K)
    (e : H ≃ₜ* K) (he : ∀ a, (e a).val = a.val) (hp : MeasurePreserving e m.dh n.dh) :
    m.packed = n.packed := by
  subst K
  have hi : (e : H → H) = id := funext fun a => Subtype.ext (he a)
  have hm := hp.map_eq
  rw [hi, Measure.map_id] at hm
  rw [OrbitMeasure.eq_of_dh hm]

variable [T2Space G] [SecondCountableTopology G]

private theorem Components.eq_of_neutral {i : H ≤ Z} {m : OrbitMeasure dg H}
    {n n' : OrbitMeasure dg Z} (c : Components i m n) (c' : Components i m n') : n = n' := by
  let e := Subgroup.subgroupOfEquivOfLe i
  have he : Measurable e.symm := by
    apply Measurable.subtype_mk
    exact measurable_subtype_coe.subtype_mk
  have hi (ρ : Measure (H.subgroupOf Z)) (h : MeasurePreserving e ρ m.dh) :
      m.dh.map e.symm = ρ := by
    rw [← h.map_eq, Measure.map_map he h.measurable]
    rw [show e.symm ∘ e = id from funext e.symm_apply_apply, Measure.map_id]
  have ht : c.dhz = c'.dhz := (hi c.dhz c.transport).symm.trans (hi c'.dhz c'.transport)
  let : LocallyCompactSpace Z := n.closed.locallyCompactSpace
  let : SecondCountableTopology Z := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  apply OrbitMeasure.eq_of_dh
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [← c.count.integral_quotientAverageReal f f.continuous f.hasCompactSupport,
    ← c'.count.integral_quotientAverageReal f f.continuous f.hasCompactSupport]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | _ z => rw [quotientAverageReal_mk, quotientAverageReal_mk, ht]

theorem Components.packed_eq {i : H ≤ Z} {j : K ≤ W} {m : OrbitMeasure dg H}
    {m' : OrbitMeasure dg K} {n : OrbitMeasure dg Z} {n' : OrbitMeasure dg W}
    (c : Components i m n) (c' : Components j m' n') (h : m.packed = m'.packed) (hz : Z = W) :
    n.packed = n'.packed := by
  obtain rfl := congrArg Sigma.fst h
  subst W
  have : m = m' := by simpa [OrbitMeasure.packed] using h
  subst m'
  rw [c.eq_of_neutral c']

end Components

namespace LocalMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y : StableSpace F}
  (A : LocalMatching X Y) {δ ε : Regular Y.φ} {p q : Regular X.α}
  (h : A.N.SameConjugators (Y.E.project δ.val) (Y.E.project ε.val) p.val q.val)

include h in
theorem neutral_eq : (X.D.neutral p).packed = (X.D.neutral q).packed := by
  have hp : p.val ∈ A.N.locus Y.E δ ∧ q.val ∈ A.N.locus Y.E ε := by
    obtain ⟨x, y, t, r, hp, hd, hq, he⟩ := h
    have a : A.N.Related (Y.E.project δ.val) p.val := ⟨t, x, y, hp, hd⟩
    have b : A.N.Related (Y.E.project ε.val) q.val := ⟨r, x, y, hq, he⟩
    exact ⟨⟨⟨_, a, (X.D.model p).geometric⟩, p.property, a⟩,
      ⟨⟨_, b, (X.D.model q).geometric⟩, q.property, b⟩⟩
  obtain ⟨f⟩ := A.neutralMap hp.1
  obtain ⟨g⟩ := A.neutralMap hp.2
  have hs := h.neutral_source (X.D.model p) (X.D.model q)
  have ht := h.neutral_target (X.D.model p) (X.D.model q)
    (Y.S.projection δ).toSemisimpleModel (Y.S.projection ε).toSemisimpleModel
  obtain ⟨e, he⟩ := RegularSlice.subgroup_equiv hs.symm
  obtain ⟨j, hj⟩ := RegularSlice.subgroup_equiv ht
  have hv := Y.tori δ ε j 1 (fun a => by rw [hj, inv_one, one_mul, mul_one])
  let : LocallyCompactSpace (neutralPoints (X.D.model p).i) :=
    (X.D.neutral p).closed.locallyCompactSpace
  let : SecondCountableTopology (neutralPoints (X.D.model p).i) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  symm
  apply OrbitMeasure.packed_eq hs.symm e he
  apply ChartIso.Volume.preserving
  apply LocalVolume.compare e j f.localVolume g.localVolume g.continuous hv
  intro x
  apply Subtype.ext
  rw [hj]
  apply h.value (X.D.model p) (X.D.model q) (X.D.le p (e x).property) (f.graph (e x))
  rw [he]
  exact g.graph x

include h in
theorem full_eq : (X.D.full p).packed = (X.D.full q).packed :=
  (X.D.components p).packed_eq (X.D.components q) (A.neutral_eq h)
    (h.centralizer (X.D.model p) (X.D.model q))

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
