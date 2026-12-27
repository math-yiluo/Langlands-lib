import Langlands.Endoscopy.SimultaneousTransfer.TransitionCompatibility
import Langlands.Endoscopy.SimultaneousTransfer.NormDensity
import Langlands.Endoscopy.SimultaneousTransfer.WeylAction

/-! # The Weyl group homomorphism of Levi transitions -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances

universe u v w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {Y : StableSpace F}

namespace SourceLevi
variable (L : SourceLevi X M)

omit [CharZero F] in
/-- Agreement at one point regular in both spaces determines the Weyl element. -/
theorem weyl_eq_of_at {n m : L.rationalNormalizer} (q : L.L.regular)
    (eq : (L.normalizerIso n).map q.val.val = (L.normalizerIso m).map q.val.val) :
    (QuotientGroup.mk n : L.Weyl) = QuotientGroup.mk m := by
  have he := congrArg L.L.chart.j eq
  rw [L.normalizerIso_conj, L.normalizerIso_conj] at he
  have hc : n.val⁻¹ * m.val ∈ (rationalTwist X.α).centralizer (L.L.ambient q).val := by
    change (rationalTwist X.α).conj (n.val⁻¹ * m.val) (L.L.chart.j q.val.val) = L.L.chart.j q.val.val
    rw [TwistedSpace.conj_mul, he, ← TwistedSpace.conj_mul, inv_mul_cancel, TwistedSpace.conj_one]
  rw [← L.L.centralizer_map_eq q] at hc
  obtain ⟨a, _, ha⟩ := hc
  exact QuotientGroup.eq.mpr ⟨a, ha⟩

omit [CharZero F] in
theorem normalizerIso_mul (n m : L.rationalNormalizer) (x : rationalPoints M.G) :
    (L.normalizerIso (n * m)).map x = (L.normalizerIso n).map ((L.normalizerIso m).map x) := by
  apply L.L.j_injective
  rw [L.normalizerIso_conj, L.normalizerIso_conj, L.normalizerIso_conj, Subgroup.coe_mul,
    mul_inv_rev, TwistedSpace.conj_mul]

omit [CharZero F] in
theorem normalizerIso_inside {n : L.rationalNormalizer} {a : rationalPoints M.G}
    (ha : L.L.chart.i a = n.val) (x : rationalPoints M.G) :
    (L.normalizerIso n).map x = (rationalTwist M.α).conj a⁻¹ x := by
  apply L.L.j_injective
  rw [L.normalizerIso_conj, L.L.j_conj, map_inv, ha]

end SourceLevi

namespace LocalMatching.Automorphisms
variable {A : LocalMatching M Y} (D : A.Automorphisms.{u,v}) (L : SourceLevi X M)

/-- Each representative has a source normalizer with the specified scalar.
No multiplicative choice of normalizers is needed. -/
def Lifts : Prop := ∀ g, ∃ n : L.rationalNormalizer,
  D.action.source g = L.normalizerIso n ∧ D.action.scalar g = (X.D.ω n.val)⁻¹

variable (lifts : D.Lifts L)

include D in
private theorem common : Nonempty L.L.regular := by
  obtain ⟨x⟩ := D.matched
  have : Nonempty (Regular M.α) := ⟨⟨x.val.2, x.property.2.1⟩⟩
  exact (LeviPerturbation.dense_common L.L).nonempty.to_subtype

private theorem unique {g : D.R} {m : L.rationalNormalizer}
    (hm : ∀ x, (D.action.source g).map x = (L.normalizerIso m).map x) :
    (QuotientGroup.mk (lifts g).choose : L.Weyl) = QuotientGroup.mk m := by
  obtain ⟨q⟩ := D.common L
  apply L.weyl_eq_of_at q
  rw [← (lifts g).choose_spec.1, hm]

/-- The homomorphism to the actual finite rational twisted Weyl group. -/
def weyl : D.R →* L.Weyl where
  toFun g := QuotientGroup.mk (lifts g).choose
  map_one' := by
    change (QuotientGroup.mk (lifts 1).choose : L.Weyl) = QuotientGroup.mk (1 : L.rationalNormalizer)
    apply D.unique L lifts
    intro x
    have h : (D.action.source 1).map x = x := by
      apply (D.action.source 1).mapEquiv.injective
      rw [ChartIso.mapEquiv_apply, ChartIso.mapEquiv_apply, ← D.action.source_mul, one_mul]
    rw [h, L.normalizerIso_inside (a := 1) (by rw [map_one, Subgroup.coe_one]), inv_one,
      TwistedSpace.conj_one]
  map_mul' g h := by
    change (QuotientGroup.mk (lifts (g * h)).choose : L.Weyl) =
      QuotientGroup.mk ((lifts g).choose * (lifts h).choose)
    apply D.unique L lifts
    intro x
    rw [D.action.source_mul, L.normalizerIso_mul, ← (lifts g).choose_spec.1, ← (lifts h).choose_spec.1]

theorem weyl_of_source {g : D.R} {n : L.rationalNormalizer}
    (hs : D.action.source g = L.normalizerIso n) :
    D.weyl L lifts g = QuotientGroup.mk n :=
  D.unique L lifts (fun _ => by rw [hs])

theorem exists_of_mem_ker {g : D.R} (hg : g ∈ (D.weyl L lifts).ker) :
    ∃ b : rationalPoints M.G, (∀ x, (D.action.source g).map x = (rationalTwist M.α).conj b x) ∧
      D.action.scalar g = M.D.ω b := by
  rw [MonoidHom.mem_ker] at hg
  obtain ⟨n, hs, ht⟩ := lifts g
  rw [D.weyl_of_source L lifts hs, QuotientGroup.eq_one_iff] at hg
  obtain ⟨a, ha⟩ := hg
  change L.L.chart.i a = n.val at ha
  refine ⟨a⁻¹, fun x => by rw [hs, L.normalizerIso_inside ha], ?_⟩
  rw [ht, map_inv, L.measures.character, MonoidHom.comp_apply]
  exact congrArg (fun z => (X.D.ω z)⁻¹) ha.symm

/-- Any rational conjugator realizing the chart action gives the same scalar. -/
theorem inner_source {g : D.R} {b : rationalPoints M.G}
    (hb : ∀ x, (D.action.source g).map x = (rationalTwist M.α).conj b x) :
    g ∈ (D.weyl L lifts).ker ∧ D.action.scalar g = M.D.ω b := by
  let n : L.rationalNormalizer := ⟨L.L.chart.i b⁻¹, L.levi_mem _⟩
  have h : g ∈ (D.weyl L lifts).ker := by
    have he : D.weyl L lifts g = QuotientGroup.mk n := by
      apply D.unique L lifts
      intro x
      rw [hb, L.normalizerIso_inside (a := b⁻¹) (n := n) rfl, inv_inv]
    rw [MonoidHom.mem_ker, he, QuotientGroup.eq_one_iff]
    exact ⟨b⁻¹, rfl⟩
  obtain ⟨a, ha, ht⟩ := D.exists_of_mem_ker L lifts h
  obtain ⟨x⟩ := D.matched
  have hc : a * b⁻¹ ∈ (rationalTwist M.α).centralizer x.val.2 := by
    change (rationalTwist M.α).conj (a * b⁻¹) x.val.2 = x.val.2
    rw [TwistedSpace.conj_mul, ← ha, hb, ← TwistedSpace.conj_mul, mul_inv_cancel, TwistedSpace.conj_one]
  have hw := A.A.centralizer_le_ker x.property hc
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hw
  exact ⟨h, ht.trans hw⟩

/-- The kernel consists exactly of representatives acting by rational
inner conjugation on the source. -/
theorem mem_ker_iff (g : D.R) : g ∈ (D.weyl L lifts).ker ↔
    ∃ b : rationalPoints M.G, ∀ x, (D.action.source g).map x = (rationalTwist M.α).conj b x := by
  constructor
  · intro h
    obtain ⟨b, hb, _⟩ := D.exists_of_mem_ker L lifts h
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    exact (D.inner_source L lifts hb).1

end LocalMatching.Automorphisms

namespace LocalFamily.Transitions
variable {Z : LocalFamily.{u,w} F} (D : Z.Transitions.{u,v,w})

def lowerWeyl (p : Z.Proper) (i : Z.Plus) (hi : Z.label i = some p) :
    (D.lower p i hi).R →* (Z.sourceLevi p).Weyl :=
  (D.lower p i hi).weyl (Z.sourceLevi p) (D.lifts p i hi)

end LocalFamily.Transitions

end Langlands.Endoscopy.SimultaneousTransfer
