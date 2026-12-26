import Langlands.Analysis.Local.OpenImageWeilFibration
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerIndex
import Langlands.Endoscopy.SimultaneousTransfer.InversionTransfer
import Langlands.Endoscopy.TwistedSpace

/-! # Quotient measures for the torus twisted by inversion -/
noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer
open MeasureTheory HarmonicAnalysis QuotientIntegration
open scoped ENNReal
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace OrbitMeasure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]

omit [LocallyCompactSpace G] in
private theorem countHaar [Finite G] : (Measure.count : Measure G).IsHaarMeasure :=
  { lt_top_of_isCompact := fun S _ => Measure.count_apply_lt_top.mpr S.toFinite
    open_pos := fun _ _ hS => Measure.count_ne_zero hS }

/-- With mass one on the trivial subgroup the quotient has the group measure. -/
def trivial : OrbitMeasure dg ⊥ where
  closed := by simp
  dh := Measure.count
  haar := countHaar
  ν := trivialQuotientMeasure dg
  compat := by
    simp only [Subsingleton.count_eq_dirac (1 : (⊥ : Subgroup G))]
    exact trivialQuotientMeasure_isCompatible dg (NeZero.ne dg)

/-- Fix counting measure on the finite subgroup and use the Weil quotient measure. -/
def counting (H : Subgroup G) [Finite H] : OrbitMeasure dg H where
  closed := Set.Finite.isClosed (Set.finite_coe_iff.mp (by infer_instance : Finite H))
  dh := Measure.count
  haar := countHaar
  ν := (compatibleMeasureExists_counting H dg).choose
  compat := (compatibleMeasureExists_counting H dg).choose_spec

private theorem count_trivial [Finite G] :
    IsCompatible (⊥ : Subgroup G) Measure.count Measure.count Measure.count := by
  have : (Measure.count : Measure G).IsHaarMeasure := countHaar
  have eq : trivialQuotientMeasure (Measure.count : Measure G) = Measure.count := by
    let e : G ≃ₜ LeftQuotient (⊥ : Subgroup G) := trivialQuotientHomeomorph.symm
    ext s hs
    change Measure.map e Measure.count s = _
    rw [Measure.map_apply e.measurable hs, Measure.count_apply (hs.preimage e.measurable),
      Measure.count_apply hs, Set.encard_preimage_of_bijective e.bijective]
  rw [← eq]
  exact (trivial (Measure.count : Measure G)).compat

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem index_trivial (H : Subgroup G) : componentIndex ⊥ H = Nat.card H := by
  unfold componentIndex
  rw [Subgroup.bot_subgroupOf]
  exact Nat.card_congr trivialQuotientHomeomorph.toEquiv

def trivialComponents (H : Subgroup G) [Finite H] :
    Components (bot_le : (⊥ : Subgroup G) ≤ H) (trivial dg) (counting dg H) where
  finite := by
    rw [Subgroup.bot_subgroupOf]
    exact Finite.of_injective trivialQuotientHomeomorph trivialQuotientHomeomorph.injective
  dhz := Measure.count
  haar := by rw [Subgroup.bot_subgroupOf]; exact countHaar
  transport := by
    let e := Subgroup.subgroupOfEquivOfLe (bot_le : (⊥ : Subgroup G) ≤ H)
    have : Subsingleton ↥((⊥ : Subgroup G).subgroupOf H) := by
      rw [Subgroup.bot_subgroupOf]
      infer_instance
    refine ⟨(continuous_of_const (fun _ _ => Subsingleton.elim _ _)).measurable, ?_⟩
    change Measure.map e Measure.count = Measure.count
    rw [Subsingleton.count_eq_dirac 1, Measure.map_dirac, map_one, Subsingleton.count_eq_dirac 1]
  count := by
    change IsCompatible ((⊥ : Subgroup G).subgroupOf H) Measure.count Measure.count Measure.count
    rw [Subgroup.bot_subgroupOf]
    exact count_trivial

end OrbitMeasure

namespace Inversion
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
  (dg : Measure Fˣ) [dg.IsHaarMeasure]

attribute [local instance] LocalFieldTopology.secondCountableTopology

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace Fˣ] [BorelSpace Fˣ] in
private theorem finiteCenter (p : Fˣ) : Finite ((space F).centralizer p) :=
  Nat.finite_of_card_ne_zero (by rw [centralizer_card]; decide)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero F] [BorelSpace Fˣ] in
private theorem rightInv : dg.IsMulRightInvariant :=
  ⟨fun g => by
    simp_rw [mul_comm _ g]
    exact map_mul_left_eq_self dg g⟩

attribute [local instance] finiteCenter rightInv

def fullMeasure (p : Fˣ) : OrbitMeasure dg ((space F).centralizer p) :=
  OrbitMeasure.counting dg _

def fullOrbital (p : Fˣ) (f : SchwartzBruhat Fˣ) : ℂ :=
  root F * SimultaneousTransfer.orbital (space F) p le_rfl (fullMeasure dg p) 1 f

private theorem topological (F : Type) [Field F] [TopologicalSpace F] [IsTopologicalRing F] :
    (space F).IsTopological :=
  TwistedSpace.ofAut_isTopological
    { toMulEquiv := MulEquiv.inv Fˣ
      continuous_toFun := continuous_inv
      continuous_invFun := continuous_inv }

theorem full_projection (p : Fˣ) :
    (trivialQuotientMeasure dg).map
      (leftQuotientProjection (bot_le : (⊥ : Subgroup Fˣ) ≤ (space F).centralizer p)) =
        (2 : ℝ≥0∞) • (fullMeasure dg p).ν := by
  have h := (centralizerIndex (space F) (topological F) p ⊥ bot_le
    (fun _ _ _ _ => Commute.all _ _) dg (OrbitMeasure.trivial dg) (fullMeasure dg p)
    ⟨OrbitMeasure.trivialComponents dg _⟩).1
  rw [OrbitMeasure.index_trivial, centralizer_card, Nat.cast_ofNat] at h
  exact h

theorem full_eq (p : Fˣ) (f : SchwartzBruhat Fˣ) :
    fullOrbital dg p f = orbital dg p f / 2 := by
  have h := (centralizerIndex (space F) (topological F) p ⊥ bot_le
    (fun _ _ _ _ => Commute.all _ _) dg (OrbitMeasure.trivial dg) (fullMeasure dg p)
    ⟨OrbitMeasure.trivialComponents dg _⟩).2 1 continuous_const f f.continuous
  have hf := h.2
  rw [OrbitMeasure.index_trivial, centralizer_card, Nat.cast_ofNat] at hf
  have he : SimultaneousTransfer.orbital (space F) p bot_le (OrbitMeasure.trivial dg) 1 f =
      ∫ x, f ((space F).conj x p) ∂dg := by
    unfold SimultaneousTransfer.orbital
    rw [show (OrbitMeasure.trivial dg).ν = trivialQuotientMeasure dg from rfl,
      integral_trivialQuotientMeasure]
    simp [weightedOrbit, descend_mk]
  rw [fullOrbital, ← hf, he]
  change _ = (root F * (∫ x, f ((space F).conj x p) ∂dg)) / 2
  ring

theorem full_sum (χ : Datum F) (j : (rows dg χ).regular) (f : SchwartzBruhat Fˣ)
    [Fintype (Classes F)] :
    (rows dg χ).row j f =
      root F * ∑ a : Classes F, factor χ (rep a) * fullOrbital dg (rep a) f := by
  rw [← transform_transfers dg χ f j]
  change root F / 2 * synthesis (Classes F) (fun a => orbital dg (rep a) f) χ = _
  rw [synthesis_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [full_eq, factor, cls_rep]
  ring

theorem transform_full (χ : Datum F) (f : SchwartzBruhat Fˣ) :
    transform dg ((source dg).classOf f) χ =
      point.classOf (root F * ∑ᶠ a : Classes F, factor χ (rep a) * fullOrbital dg (rep a) f) := by
  let := finiteClasses (F := F)
  let := Fintype.ofFinite (Classes F)
  let j : (rows dg χ).regular := ⟨(), Set.mem_univ _⟩
  rw [finsum_eq_sum_of_fintype, ← full_sum dg χ j f]
  exact (point.classOf_eq_iff _ _).mpr fun _ => transform_transfers dg χ f j

end Inversion
end Langlands.Endoscopy.SimultaneousTransfer
