import Langlands.Endoscopy.EllipticSL2.OrbitInterpolation
import Langlands.Stabilization.Elliptic.SL2.OrbitalProof
import Langlands.Stabilization.Elliptic.RationalImageProof
import Langlands.Analysis.Local.QuotientMass

/-! # Prescribing all regular elliptic orbital integrals of adelic SL₂ -/

noncomputable section
open scoped CategoryTheory.MonObj
open MeasureTheory Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.BaseChange
open Langlands.Stabilization.Elliptic Langlands.Stabilization.Elliptic.SL2

namespace Langlands.Endoscopy.EllipticSL2.AdelicOrbit
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {p : ∀ E : Quadratics K, Presentation E}
  {T : TraceIndex p} {dg : AdelicVolume K (group K)}

local instance : _root_.AlgebraicGeometry.IsAffine (group K).X.left :=
  GroupScheme.SpecialLinear.isAffine_groupScheme (Fin 2) (CommRingCat.of K)

/-- Every adelic class above every nonsplit rational trace. -/
abbrev Index (T : TraceIndex p) := Σ t, AdelicClasses K (group K) (T.cl t)

variable (M : OrbitalData T dg)

def representative (i : Index T) : adelicLocus K (group K) (T.cl i.1) :=
  adelicPoint K (group K) (T.cl i.1) (M.adelic i.1) i.2

/-- The orbit parametrization by left cosets of the actual centralizer. -/
def orbit (i : Index T) :=
  twistedOrbitFunction (MonoidHom.id _) (representative M i).val id

def quotient (i : Index T) := (M.measures i.1).quotient (representative M i)

theorem orbit_class (i : Index T) (x : _) :
    ConjClasses.mk (orbit M i x) = i.2.val := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep x
  refine Eq.trans ?_ (M.adelic i.1 i.2).property
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, by
    change g * (g⁻¹ * (M.adelic i.1 i.2).val * g) * g⁻¹ = _
    group⟩)

private theorem class_injective :
    Function.Injective (fun i : Index T => i.2.val) := by
  rintro ⟨t, a⟩ ⟨s, b⟩ (h : a.val = b.val)
  have hG := GroupScheme.SpecialLinear.isConnectedReductive K (Fin 2) 0
  have := hG.isAffineHom
  have := hG.smooth
  have ht := T.cl.injective ((rationalImage K (group K)).1
    (a.property.symm.trans ((congrArg (fromAdeles K (group K)) h).trans b.property)))
  subst s
  rw [Subtype.ext h]

theorem closedOrbits : ClosedOrbits (orbit M) (quotient M) := by
  have := dg.finiteType
  have hG := GroupScheme.SpecialLinear.isConnectedReductive K (Fin 2) 0
  let e := InnerIdentification.refl (group K)
  obtain ⟨⟨L, hL⟩, -, -⟩ := strongIndex K p T
  have he (t) : e.image (L t) = T.cl t := (refl_image (L t)).trans (hL t)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id _)
      (by rw [MonoidHom.coe_id]; exact continuous_id)
    rw [range_twistedConj_id]
    apply regularAdelicOrbitClosed e hG hG (L i.1)
    rw [he]
    exact (representative M i).property
  · intro i j x y h
    exact class_injective ((orbit_class M i x).symm.trans
      ((congrArg ConjClasses.mk h).trans (orbit_class M j y)))
  · intro x
    obtain ⟨C, hc, hx⟩ := exists_compact_mem_nhds x
    have hfin := ((regularOrbitFiniteness e hG hG).2.1 C hc).1
    refine ⟨C, hx, ((hfin.image (fun a => a.2.val)).preimage
      (class_injective (T := T)).injOn).subset ?_⟩
    rintro i ⟨u, ⟨y, rfl⟩, hu⟩
    have ha : fromAdeles K (group K) i.2.val = fromClosure K (group K) (e.image (L i.1)) := by
      rw [he]
      exact i.2.property
    exact ⟨⟨L i.1, i.2.val, ha⟩, ⟨_, hu, orbit_class M i y⟩, rfl⟩
  · intro i
    have := (M.measures i.1).rightInvariant (representative M i)
    exact ((M.measures i.1).compatible (representative M i)).isOpenPosMeasure
  · intro i
    have := (M.measures i.1).rightInvariant (representative M i)
    have : (quotient M i).Regular := ((M.measures i.1).compatible (representative M i)).regular
    infer_instance

theorem value_eq (f : AdelicGroupPoints K (group K) → ℂ) (i : Index T) :
    M.value f i.1 i.2 = ∫ y, f (orbit M i y) ∂quotient M i := by
  unfold OrbitalData.value orbitalValue orbitalIntegral twistedOrbitalIntegral
  apply integral_congr_ae
  filter_upwards with y
  obtain ⟨g, rfl⟩ := Quotient.exists_rep y
  rfl

/-- Exact interpolation with an open support constraint on the ambient group. -/
theorem exists_test_iff {U : Set (AdelicGroupPoints K (group K))} (hU : IsOpen U)
    (w : Index T → ℂ) :
    (∃ f : AdelicGroupPoints K (group K) → ℂ, Continuous f ∧ HasCompactSupport f ∧
      Function.support f ⊆ U ∧ ∀ i : Index T, M.value f i.1 i.2 = w i) ↔
    (Function.support w).Finite ∧ ∀ i, w i ≠ 0 → ∃ y, orbit M i y ∈ U := by
  have := dg.finiteType
  simp only [value_eq M]
  exact (closedOrbits M).exists_test_iff hU w

/-- The full image of continuous compactly supported tests in elliptic orbital coordinates. -/
theorem exists_test (w : Index T → ℂ) (hw : (Function.support w).Finite) :
    ∃ f : AdelicGroupPoints K (group K) → ℂ, Continuous f ∧ HasCompactSupport f ∧
      ∀ i : Index T, M.value f i.1 i.2 = w i := by
  obtain ⟨f, hf, hc, -, he⟩ := (exists_test_iff M isOpen_univ w).mpr
    ⟨hw, fun i _ => ⟨Quotient.mk _ (1 : AdelicGroupPoints K (group K)), Set.mem_univ _⟩⟩
  exact ⟨f, hf, hc, he⟩

/-- Prescribe a table on one trace, with zero orbital integrals at every other trace. -/
theorem exists_trace (t : EllipticTrace K) (w : AdelicClasses K (group K) (T.cl t) → ℂ)
    (hw : (Function.support w).Finite) :
    ∃ f : AdelicGroupPoints K (group K) → ℂ, Continuous f ∧ HasCompactSupport f ∧
      M.value f t = w ∧ ∀ s, s ≠ t → M.value f s = 0 := by
  let e : AdelicClasses K (group K) (T.cl t) → Index T := fun a => ⟨t, a⟩
  have hi : Function.Injective e := by
    intro a b h
    cases h
    rfl
  have hu : (Function.support (Function.extend e w 0)).Finite := by
    refine (hw.image e).subset ?_
    intro i h
    by_cases he : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := he
      exact ⟨a, fun ha => h ((hi.extend_apply w 0 a).trans ha), rfl⟩
    · exact (h (Function.extend_apply' (f := e) w 0 i he)).elim
  obtain ⟨f, hf, hc, hv⟩ := exists_test M _ hu
  refine ⟨f, hf, hc, funext fun a => (hv (e a)).trans (hi.extend_apply w 0 a), ?_⟩
  intro s hs
  funext a
  exact (hv ⟨s, a⟩).trans (Function.extend_apply' (f := e) w 0 _ (fun ⟨_, h⟩ =>
    hs (congrArg Sigma.fst h).symm))

end Langlands.Endoscopy.EllipticSL2.AdelicOrbit
