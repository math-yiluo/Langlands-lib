import Langlands.Stabilization.Geometric.LocalSourceHeight
import Langlands.Stabilization.Geometric.LocalCentralAverage
import Langlands.Stabilization.Geometric.LocalCentralSection

/-! # Realizing source rows with prescribed central character -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj Classical Pointwise

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Local Local.HeightChart Local.Weighted HarmonicAnalysis
open HarishChandraSchwartz TraceFormula.Ordinary
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F} {H : SourceHeight M}

/-- Central character data in the source chart, with compatible centralizer
measures and a proper height restriction to the chosen centre. -/
structure SourceCentre (M : SourceSpace F) where
  Z : Subgroup (rationalPoints M.G)
  central : Z ≤ centralPoints M.G
  measures : ∀ z : Z, CentralTranslation.Measures M ⟨z.val, central z.property⟩
  ζ : Z →* Circle
  smooth : IsLocallyConstant ζ
  compact : ∀ a : HeightImage M.α, IsCompact ((Z : Set (rationalPoints M.G)) ∩
    (fun x => (twistedHeight M.α).linear (Additive.ofMul x)) ⁻¹' {a})

namespace SourceCentre

variable (C : SourceCentre M) (E : H.Evaluations)

abbrev tests := centralAc (twistedHeight M.α) C.Z C.ζ
abbrev compactTests := centralCompact (twistedHeight M.α) C.Z C.ζ

def pointOf (z : C.Z) : centralPoints M.G := ⟨z.val, C.central z.property⟩

def shift (z : C.Z) : Regular M.α ↪ Regular M.α :=
  CentralTranslation.regular M.α (C.pointOf z)

/-- The regular row translation law on the invariant quotient. -/
def Compatible : Prop :=
  ∀ (z : C.Z) (p : Regular M.α) (x : M.tests.Q),
    E.row p (CentralTranslation.invariantMap (C.measures z) x) = E.row (C.shift z p) x

theorem ordinary_compatible (H : SourceHeight M) : C.Compatible H.ordinary :=
  fun z p x => CentralTranslation.invariant_eval (C.measures z) p x

theorem stable_compatible (H : SourceHeight M) (R : StableSource M) :
    C.Compatible (H.stable R) :=
  fun z => ((stableLocalizationLaws M R).2 (C.pointOf z) (C.measures z)).1

def testRow (p : Regular M.α) : SchwartzBruhat (rationalPoints M.G) →ₗ[ℂ] ℂ :=
  (E.row p).comp M.tests.classOf

theorem translate (h : C.Compatible E) (z : C.Z) (p : Regular M.α)
    (f : SchwartzBruhat (rationalPoints M.G)) :
    testRow E p (CentralTranslation.source M (C.pointOf z) f) = testRow E (C.shift z p) f :=
  h z p (M.tests.classOf f)

def values : C.tests →ₗ[ℂ] (sourceChart M).almost.Q :=
  (sourceChart M).almost.classOf.comp C.tests.subtype

def includeCompact : C.compactTests →ₗ[ℂ] C.tests :=
  Submodule.inclusion (centralCompact_le_centralAc _ _ _)

theorem eval_values (p : Regular M.α) (g : C.tests) :
    E.eval p (C.values g) = testRow E p
      ((twistedHeight M.α).slice ((twistedHeight M.α).height p.val) g.val) := by
  change E.eval p (C.values g) =
    testRow E p ((twistedHeight M.α).slice ((sourceChart M).ht p) g.val)
  erw [H.factors]
  rfl

theorem equivariant (h : C.Compatible E) (g : C.tests) (z : C.Z) (p : Regular M.α) :
    E.eval (C.shift z p) (C.values g) = (C.ζ z : ℂ)⁻¹ * E.eval p (C.values g) := by
  let D := twistedHeight M.α
  have he : CentralTranslation.source M (C.pointOf z) (D.slice (D.height (C.shift z p).val) g.val) =
      (C.ζ z : ℂ)⁻¹ • D.slice (D.height p.val) g.val := by
    apply Subtype.ext
    funext x
    change point (D.height (z.val * p.val)) (D.height (z.val * x)) * g.val.val (z.val * x) =
      (C.ζ z : ℂ)⁻¹ * (point (D.height p.val) (D.height x) * g.val.val x)
    rw [height_mul_left, height_mul_left, mem_centralAc.mp g.property z x]
    simp only [point, add_left_inj]
    ring_nf
  rw [C.eval_values, C.eval_values, ← C.translate E h, he]
  exact map_smul _ _ _

/-- Data on a shift-invariant subset of regular rows. -/
structure RegularData (J : Set (Regular M.α)) (b : Regular M.α → ℂ) : Prop where
  shift_mem : ∀ z p, p ∈ J → C.shift z p ∈ J
  law : ∀ z p, p ∈ J → b (C.shift z p) = (C.ζ z : ℂ)⁻¹ * b p

theorem compact_zero :
    IsCompact {z : C.Z | (twistedHeight M.α).linear (Additive.ofMul z.val) = 0} := by
  rw [Subtype.isCompact_iff]
  convert C.compact 0 using 1
  ext x
  exact ⟨fun ⟨z, hz, he⟩ => he ▸ And.intro z.property hz, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩

variable {J : Set (Regular M.α)} {b : Regular M.α → ℂ} {T : Set (HeightImage M.α)}

/-- Average the compact representative only over the distinct character-twisted
translates at height zero. These translates all have the same prescribed rows. -/
theorem average (h : C.Compatible E) (hb : C.RegularData J b)
    (f : SchwartzBruhat (rationalPoints M.G))
    (hf : ∀ p ∈ J, (twistedHeight M.α).height p.val ∈ T → testRow E p f = b p) :
    ∃ k : SchwartzBruhat (rationalPoints M.G),
      (∀ z : C.Z, (twistedHeight M.α).linear (Additive.ofMul z.val) = 0 →
        ∀ x, (C.ζ z : ℂ) * k (z.val * x) = k x) ∧
      ∀ p ∈ J, (twistedHeight M.α).height p.val ∈ T → testRow E p k = b p := by
  let D := twistedHeight M.α
  obtain ⟨K, hK⟩ := (D.includeTest f).property.1
  have hfin : (centralTwist.orbit D C.ζ f.val).Finite :=
    centralTwist.finite_orbit D C.ζ C.smooth hK C.compact_zero fun z hz => ⟨z, hz, rfl⟩
  let s := hfin.toFinset
  have hs : ∀ i, i ∈ s ↔ i ∈ centralTwist.orbit D C.ζ f.val := fun _ => hfin.mem_toFinset
  have hn : s.Nonempty := ⟨_, (hs _).mpr ⟨1, by simp, rfl⟩⟩
  have ht (i) (hi : i ∈ s) : ∃ k : SchwartzBruhat (rationalPoints M.G), k.val = i ∧
      ∀ p ∈ J, D.height p.val ∈ T → testRow E p k = b p := by
    obtain ⟨z, hz, rfl⟩ := (hs i).mp hi
    refine ⟨(C.ζ z : ℂ) • CentralTranslation.source M (C.pointOf z) f, rfl, fun p hp hu => ?_⟩
    have hu' : D.height (C.shift z p).val ∈ T := by
      change D.linear (Additive.ofMul z.val) = 0 at hz
      change D.height (z.val * p.val) ∈ T
      rwa [height_mul_left, hz, add_zero]
    rw [map_smul, C.translate E h, hf _ (hb.shift_mem z p hp) hu', hb.law z p hp,
      smul_eq_mul, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
  choose! k hk hv using ht
  refine ⟨(s.card : ℂ)⁻¹ • ∑ i ∈ s, k i, ?_, fun p hp hu => ?_⟩
  · intro z hz
    have eq : ((s.card : ℂ)⁻¹ • ∑ i ∈ s, k i : SchwartzBruhat (rationalPoints M.G)).val =
        (s.card : ℂ)⁻¹ • ∑ i ∈ s, i := by
      rw [Submodule.coe_smul, Submodule.coe_sum, Finset.sum_congr rfl hk]
    change ∀ x, (C.ζ z : ℂ) * ((s.card : ℂ)⁻¹ • ∑ i ∈ s, k i :
      SchwartzBruhat (rationalPoints M.G)).val (z.val * x) = _
    rw [eq]
    exact congrFun (centralTwist.average_fixed D C.ζ hs z hz)
  · rw [map_smul, map_sum, Finset.sum_congr rfl (fun i hi => hv i hi p hp hu),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    simp [Nat.ne_of_gt (Finset.card_pos.mpr hn)]

theorem eval_on_section (g : C.tests) (k : SchwartzBruhat (rationalPoints M.G))
    (hk : ∀ x, (twistedHeight M.α).height x ∈ T → g.val.val x = k x)
    (p : Regular M.α) (hp : (twistedHeight M.α).height p.val ∈ T) :
    E.eval p (C.values g) = testRow E p k := by
  let D := twistedHeight M.α
  have he : D.slice (D.height p.val) g.val = D.slice (D.height p.val) (D.includeTest k) := by
    apply Subtype.ext
    funext x
    change point (D.height p.val) (D.height x) * g.val.val x =
      point (D.height p.val) (D.height x) * k x
    by_cases hx : D.height x = D.height p.val
    · rw [hk x (hx.symm ▸ hp)]
    · simp [point, hx]
  rw [C.eval_values, he]
  have hu := E.eval_ofCompact p (M.tests.classOf k)
  change testRow E p (D.slice (H.height (H.parameter.index p)) (D.includeTest k)) = _ at hu
  erw [← H.factors] at hu
  exact hu

/-- Realize equivariant row values on the entire locus using only a compact
class on a section of the central height translations. -/
theorem realize_compact (h : C.Compatible E)
    (t : HeightSection (twistedHeight M.α) C.Z T) (hb : C.RegularData J b) (y : M.tests.Q)
    (hy : ∀ p ∈ J, (twistedHeight M.α).height p.val ∈ T → E.row p y = b p) :
    ∃ g : C.compactTests, ∀ p ∈ J, E.eval p (C.values (C.includeCompact g)) = b p := by
  obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective y
  obtain ⟨k, fix, hk⟩ := C.average E h hb f hy
  obtain ⟨K, hK⟩ := ((twistedHeight M.α).includeTest k).property.1
  have hc : C.Z ≤ Subgroup.center (rationalPoints M.G) := fun _ hz =>
    Subgroup.mem_center_iff.mpr fun x => (SimultaneousTransfer.commute_of_mem_center
      (C.central hz) x).eq.symm
  have hs : HasCompactSupportModulo C.Z k.val := k.property.2.hasCompactSupportModulo
  obtain ⟨g, hg⟩ := t.centralCompact_extension C.ζ (twistedHeight M.α) C.compact hc hK hs fix
  refine ⟨g, fun p hp => ?_⟩
  obtain ⟨z, hz⟩ := t.covers p.val
  have hv := (C.eval_on_section E (C.includeCompact g) k hg (C.shift z p) hz).trans
    (hk _ (hb.shift_mem z p hp) hz)
  exact mul_left_cancel₀ (inv_ne_zero (Circle.coe_ne_zero _))
    ((C.equivariant E h _ z p).symm.trans (hv.trans (hb.law z p hp)))

end SourceCentre
end Langlands.Stabilization.Geometric
