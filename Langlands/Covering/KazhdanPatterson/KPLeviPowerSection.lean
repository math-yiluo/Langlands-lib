import Langlands.Covering.KazhdanPatterson.KPLeviBlockSliceModel
import Langlands.Global.OrbitSection

/-! # Measurable representatives adapted to translations by a normal subgroup -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson
open Global Global.WeilSiegel Global.LeftCosetSpace

variable {G : Type} [Group G] (Γ N : Subgroup G)

/-- A Borel section of the automorphic quotient for which the discrepancy
under a translation by `N` belongs to the intersection with `N`. -/
structure PowerAdaptedSection [MeasurableSpace G] [MeasurableSpace (LeftCosetSpace Γ)] where
  rep : LeftCosetSpace Γ → G
  measurable : Measurable rep
  mk_rep : ∀ x, LeftCosetSpace.mk Γ (rep x) = x
  translate : ∀ x (p : N), ∃ a ∈ Γ ⊓ N, rep (rightTranslate Γ p.val x) = a * (rep x * p.val)

/-- The larger quotient records the orbit under right translations by `N`. -/
def blockOrbit : LeftCosetSpace Γ → LeftCosetSpace (Γ ⊔ N) :=
  lift Γ (LeftCosetSpace.mk (Γ ⊔ N)) (fun γ x => mk_subgroup_mul _ ⟨_, (le_sup_left : Γ ≤ Γ ⊔ N) γ.property⟩ x)

theorem continuous_blockOrbit [TopologicalSpace G] : Continuous (blockOrbit Γ N) :=
  continuous_lift _ _ _ (continuous_mk _)

theorem blockOrbit_translate [hN : N.Normal] (x : LeftCosetSpace Γ) (p : N) :
    blockOrbit Γ N (rightTranslate Γ p.val x) = blockOrbit Γ N x := by
  obtain ⟨g,rfl⟩ := mk_surjective Γ x
  symm
  exact (mk_eq_mk_iff _ _ _).mpr ((le_sup_right : N ≤ Γ ⊔ N) (hN.conj_mem _ p.property g))

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [SecondCountableTopology G] [SigmaCompactSpace G]
  [MeasurableSpace (LeftCosetSpace Γ)] [BorelSpace (LeftCosetSpace Γ)]

/-- Select a representative of each larger coset, then adjust it on the
left by an element of `N` to lift each point of the smaller quotient. -/
theorem PowerAdaptedSection.nonempty [hN : N.Normal] [SigmaCompactSpace N]
    [IsClosed (Γ : Set G)] [IsClosed ((Γ ⊔ N : Subgroup G) : Set G)] :
    Nonempty (PowerAdaptedSection Γ N) := by
  let : MeasurableSpace (LeftCosetSpace (Γ ⊔ N)) := borel _
  let : BorelSpace (LeftCosetSpace (Γ ⊔ N)) := ⟨rfl⟩
  obtain ⟨s,hs,hsec⟩ := exists_measurable_orbit_section (LeftCosetSpace.mk (Γ ⊔ N)) (continuous_mk _)
  let b := s ∘ blockOrbit Γ N
  have hb : Measurable b := hs.comp (continuous_blockOrbit Γ N).measurable
  let q : G × N → G × LeftCosetSpace Γ := fun u => (u.1, LeftCosetSpace.mk Γ (u.2.val * u.1))
  have hq : Continuous q := continuous_fst.prodMk ((continuous_mk Γ).comp
    ((continuous_subtype_val.comp continuous_snd).mul continuous_fst))
  let : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨c,hc,hqc⟩ := exists_measurable_orbit_section q hq
  have hr (x : LeftCosetSpace Γ) : (b x, x) ∈ Set.range q := by
    obtain ⟨g,rfl⟩ := mk_surjective Γ x
    have he : LeftCosetSpace.mk (Γ ⊔ N) (b (LeftCosetSpace.mk Γ g)) = LeftCosetSpace.mk (Γ ⊔ N) g := hsec _ ⟨g,rfl⟩
    obtain ⟨a,ha,n,hn,han⟩ := Subgroup.mem_sup_of_normal_right.mp ((mk_eq_mk_iff _ _ _).mp he)
    refine ⟨(b (LeftCosetSpace.mk Γ g),⟨n,hn⟩), Prod.ext rfl ?_⟩
    change LeftCosetSpace.mk Γ (n * b (LeftCosetSpace.mk Γ g)) = LeftCosetSpace.mk Γ g
    rw [← mk_subgroup_mul Γ ⟨a,ha⟩, ← mul_assoc, han, inv_mul_cancel_right]
  let u (x : LeftCosetSpace Γ) := (c (b x,x)).2
  have hu : Measurable u := (hc.comp (hb.prodMk measurable_id)).snd
  let r (x : LeftCosetSpace Γ) := (u x).val * b x
  have hrep (x) : LeftCosetSpace.mk Γ (r x) = x := by
    have h := hqc _ (hr x)
    have h1 : (c (b x,x)).1 = b x := congrArg Prod.fst h
    have h2 : LeftCosetSpace.mk Γ ((u x).val * (c (b x,x)).1) = x := congrArg Prod.snd h
    rwa [h1] at h2
  refine ⟨r, (measurable_subtype_coe.comp hu).mul hb, hrep, ?_⟩
  intro x p
  let y := rightTranslate Γ p.val x
  have he : LeftCosetSpace.mk Γ (r x * p.val) = LeftCosetSpace.mk Γ (r y) := by rw [hrep, ← rightTranslate_mk, hrep]
  refine ⟨r y * (r x * p.val)⁻¹, ⟨(mk_eq_mk_iff _ _ _).mp he,?_⟩, (inv_mul_cancel_right _ _).symm⟩
  have hby : b y = b x := congrArg s (blockOrbit_translate Γ N x p)
  have hxy : r y * (r x * p.val)⁻¹ = (u y).val * (b x * p.val⁻¹ * (b x)⁻¹) * (u x).val⁻¹ := by
    unfold r
    rw [hby]
    group
  rw [hxy]
  exact N.mul_mem (N.mul_mem (u y).property (hN.conj_mem _ (N.inv_mem p.property) _))
    (N.inv_mem (u x).property)

end Langlands.KazhdanPatterson
