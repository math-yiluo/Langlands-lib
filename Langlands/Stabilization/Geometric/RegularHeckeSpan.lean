import Langlands.Stabilization.Geometric.RegularHeckeInterpolation
import Langlands.Stabilization.Geometric.RegularCentralHaar

/-! Independence of the regular orbital span from the choice of compact type. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Langlands.Global Langlands.TraceFormula
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift DistributionBasis
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} (ζ : W.Character)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (hz : ∀ j z, W.embedAt V j z ∈ W.domain V j)
    (K K' K'' : ArchCompact W V)

namespace RegularArgument

abbrev All (W : GlobalCentralTorus M) (V : Finset (Place F)) := Σ j, RegularArgument W V j

/-- Expansion of a formal finite linear combination of regular orbital integrals. -/
def expand : (All W V →₀ ℂ) →ₗ[ℂ] ((hecke ζ V hV hz K).space →ₗ[ℂ] ℂ) :=
  Finsupp.linearCombination ℂ (fun a => heckeIntegral hV ζ hz K a.2.regular a.2.measure)

theorem expand_apply (t : All W V →₀ ℂ) (f : (hecke ζ V hV hz K).space) :
    expand ζ hV hz K t f = ∑ a ∈ t.support, t a * a.2.eval f.val := by
  rw [expand,Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rfl

theorem interpolate_expand (t : All W V →₀ ℂ) (f : (hecke ζ V hV hz K).space) :
    ∃ g : (hecke ζ V hV hz K').space, expand ζ hV hz K' t g = expand ζ hV hz K t f := by
  obtain ⟨g,hg⟩ := K'.interpolate_family hV f.property.2.1 f.property.2.2.1 hz
    (ζ := ζ) f.property.1 (fun i : ↥t.support => i.val.1) (fun i => i.val.2)
  refine ⟨g,?_⟩
  rw [expand_apply,expand_apply]
  exact Finset.sum_congr rfl fun i hi => congrArg (t i * ·) (hg ⟨i,hi⟩)

theorem ker_le : LinearMap.ker (expand ζ hV hz K) ≤ LinearMap.ker (expand ζ hV hz K') := by
  intro t ht
  apply LinearMap.mem_ker.mpr
  ext f
  obtain ⟨g,hg⟩ := interpolate_expand ζ hV hz K' K t f
  exact hg.symm.trans (DFunLike.congr_fun (LinearMap.mem_ker.mp ht) g)

theorem ker_eq : LinearMap.ker (expand ζ hV hz K) = LinearMap.ker (expand ζ hV hz K') :=
  le_antisymm (ker_le ζ hV hz K K') (ker_le ζ hV hz K' K)

abbrev span := LinearMap.range (expand ζ hV hz K)

/-- Use the same finite linear combinations in both spaces. -/
def changeCompact : span ζ hV hz K ≃ₗ[ℂ] span ζ hV hz K' :=
  (expand ζ hV hz K).quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ (ker_eq ζ hV hz K K')).trans
      (expand ζ hV hz K').quotKerEquivRange)

theorem changeCompact_apply (t : All W V →₀ ℂ) (ht : expand ζ hV hz K t ∈ span ζ hV hz K) :
    (changeCompact ζ hV hz K K' ⟨expand ζ hV hz K t,ht⟩).val = expand ζ hV hz K' t := by
  rw [changeCompact,LinearEquiv.trans_apply,LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

theorem changeCompact_trans (x : span ζ hV hz K) :
    changeCompact ζ hV hz K' K'' (changeCompact ζ hV hz K K' x) = changeCompact ζ hV hz K K'' x := by
  obtain ⟨_,t,rfl⟩ := x
  have e : changeCompact ζ hV hz K K' ⟨expand ζ hV hz K t,⟨t,rfl⟩⟩ =
      ⟨expand ζ hV hz K' t,⟨t,rfl⟩⟩ := Subtype.ext (changeCompact_apply _ _ _ _ _ _ _)
  rw [e]
  exact Subtype.ext ((changeCompact_apply _ _ _ _ _ _ _).trans (changeCompact_apply _ _ _ _ _ _ _).symm)

theorem single (a : All W V) : expand ζ hV hz K (Finsupp.single a 1) =
    heckeIntegral hV ζ hz K a.2.regular a.2.measure := by
  rw [expand,Finsupp.linearCombination_single,one_smul]

theorem simultaneous (t s : All W V →₀ ℂ) (f : (hecke ζ V hV hz K).space) :
    ∃ g : (hecke ζ V hV hz K').space, expand ζ hV hz K' t g = expand ζ hV hz K t f ∧
      expand ζ hV hz K' s g = expand ζ hV hz K s f := by
  let U := t.support ∪ s.support
  obtain ⟨g,hg⟩ := K'.interpolate_family hV f.property.2.1 f.property.2.2.1 hz
    (ζ := ζ) f.property.1 (fun i : ↥U => i.val.1) (fun i => i.val.2)
  have e (r : All W V →₀ ℂ) (hr : r.support ⊆ U) :
      expand ζ hV hz K' r g = expand ζ hV hz K r f := by
    rw [expand_apply,expand_apply]
    exact Finset.sum_congr rfl fun i hi => congrArg (r i * ·) (hg ⟨i,hr hi⟩)
  exact ⟨g,e t Finset.subset_union_left,e s Finset.subset_union_right⟩

end RegularArgument

namespace DistributionBasis.RegularLifts
variable {ζ} {δ : ζ.RegularStableClass V} (L : RegularLifts δ)

theorem stronglyRegular (c : ↥δ.orbits) (v : V) :
    ((M.localGroup v.val).component (L.component c v)).StronglyRegular ((L.point c).val v) := by
  have he : (⟨L.component c,(L.point c).val⟩ : M.Points V) ∈ c.val.val := by
    rw [← L.represents]
    exact W.mem_orbit _ _ _
  exact (δ.regular c.val c.property _ he v).1

def argument (c : ↥δ.orbits) : RegularArgument.All W V :=
  ⟨L.component c,L.point c,L.stronglyRegular c,L.measure c⟩

/-- The formal sum of the chosen measures on the different rational orbits. -/
def row : RegularArgument.All W V →₀ ℂ := ∑ c, Finsupp.single (L.argument c) 1

theorem expand_row (f : (hecke ζ V hV hz K).space) :
    RegularArgument.expand ζ hV hz K L.row f = ∑ c, L.value c f := by
  rw [row,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [RegularArgument.single]
  rfl

end DistributionBasis.RegularLifts

namespace DistributionBasis
open RegularArgument
variable {ζ hV hz K K'} (B : DistributionBasis ζ V (hecke ζ V hV hz K))
    (D : DistributionBasis ζ V (hecke ζ V hV hz K'))

/-- The specified regular stable sums determine the same lines under
the change of compact type. This allows separate scalar conventions. -/
def SameRegularLines : Prop :=
  ∀ δ : ζ.RegularStableClass V, ∃ (t : All W V →₀ ℂ) (a b : ℂˣ),
    expand ζ hV hz K t = (a : ℂ) • B.regularStableSum δ ∧
    expand ζ hV hz K' t = (b : ℂ) • D.regularStableSum δ

variable {B D}

theorem SameRegularLines.symm (h : B.SameRegularLines D) : D.SameRegularLines B := by
  intro δ
  obtain ⟨t,a,b,e,e'⟩ := h δ
  exact ⟨t,b,a,e',e⟩

theorem SameRegularLines.kernel (h : B.SameRegularLines D) {δ : ζ.RegularStableClass V}
    {L : RegularLifts δ} (hk : B.RegularKernelAt L) : D.RegularKernelAt L := by
  intro f hf
  obtain ⟨t,a,b,e,e'⟩ := h δ
  obtain ⟨g,ht,hs⟩ := simultaneous ζ hV hz K' K t L.row f
  rw [e,e',LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,hf,mul_zero] at ht
  rw [L.expand_row,L.expand_row] at hs
  exact hs.symm.trans (hk g ((mul_eq_zero.mp ht).resolve_left a.ne_zero))

theorem SameRegularLines.matches (h : B.SameRegularLines D) (P : HaarFamily W V) :
    P.MatchesBasis B ↔ P.MatchesBasis D := by
  constructor
  · intro hb δ
    obtain ⟨L,hm,hk⟩ := hb δ
    exact ⟨L,hm,h.kernel hk⟩
  · intro hd δ
    obtain ⟨L,hm,hk⟩ := hd δ
    exact ⟨L,hm,h.symm.kernel hk⟩

theorem sameRegularLines_of_lifts {P : HaarFamily W V}
    {N : B.RegularNormalization} {N' : D.RegularNormalization}
    (h : P.OnLifts N) (h' : P.OnLifts N') : B.SameRegularLines D := by
  intro δ
  obtain ⟨a,ha⟩ := N.orbitalRatio δ
  obtain ⟨b,hb⟩ := N'.orbitalRatio δ
  let L := N.lifts δ
  let t := (ζ.onPlaces V ((N'.lifts δ).centralOffset⁻¹ * L.centralOffset))⁻¹ * b
  have hd (c : ↥δ.orbits) : D.OrbitalRatio c.val (L.measure c) t :=
    HaarFamily.ratio_at_offset c (h' δ c) (h δ c) (hb c)
  refine ⟨L.row,a,t,?_,?_⟩
  · ext f
    rw [L.expand_row,LinearMap.smul_apply,regularStableSum,LinearMap.sum_apply,
      ← Finset.sum_attach δ.orbits,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => (ha c).value_eq f
  · ext f
    rw [L.expand_row,LinearMap.smul_apply,regularStableSum,LinearMap.sum_apply,
      ← Finset.sum_attach δ.orbits,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => (hd c).value_eq f

theorem sameRegularLines_iff {P : HaarFamily W V} (hp : P.Complete) (hc : P.CentralImages)
    {N : B.RegularNormalization} (hw : P.OnLifts N)
    (ho : ∀ (δ : ζ.RegularStableClass V) (c : ↥δ.orbits), D.HasOrbitalIntegral c.val)
    (hn : D.stablyNull = D.regularStableKernel) (z : ζ.RegularStableClass V → W.Points V) :
    B.SameRegularLines D ↔
      ∃ N' : D.RegularNormalization, P.OnLifts N' ∧ ∀ δ, (N'.lifts δ).centralOffset = z δ := by
  constructor
  · intro h
    exact (P.normalization_iff hp hc D z).mpr ⟨ho,hn,(h.matches P).mp hw.matches⟩
  · rintro ⟨N',hw',_⟩
    exact sameRegularLines_of_lifts hw hw'

end DistributionBasis
end Langlands.Stabilization.Geometric
