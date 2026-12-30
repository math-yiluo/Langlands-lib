import Langlands.Stabilization.Geometric.UnipotentRegularPaths
import Langlands.Analysis.Local.QuotientProductPushforward

/-! # Parabolic coordinates on regular transfer quotients -/

noncomputable section
open Langlands.Global Langlands.Endoscopy Langlands.Endoscopy.Global
open Langlands.QuotientIntegration MeasureTheory
open scoped Classical NNReal ENNReal CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit

open Langlands.TraceFormula Langlands.TraceFormula.Ordinary.RationalTest OrbitalLift
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact place_secondCountable place_locallyCompact component_secondCountable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type} [Field F] [NumberField F] {v : Place F}
    {A C : LocalTestData v} {j : C.I} {l : A.I}

local instance pointMeasurable (U : Component (AtPlace F v)) : MeasurableSpace U.points := borel _
local instance pointBorel (U : Component (AtPlace F v)) : BorelSpace U.points := ⟨rfl⟩

/-- Ordinary parabolic coordinates and the positive half modulus. -/
structure Parabolic (C A : LocalTestData v) (j : C.I) (l : A.I) where
  i : (C.C j).points →ₜ* (A.C l).points
  inj : Function.Injective i
  U : Subgroup (A.C l).points
  closed : IsClosed (U : Set (A.C l).points)
  du : Measure U
  dk : Measure (A.K l)
  [haarU : du.IsHaarMeasure]
  [haarK : dk.IsHaarMeasure]
  action : (C.C j).points → (U ≃ₜ* U)
  ad : ∀ y u, (action y u).val = i y * u.val * (i y)⁻¹
  root : (C.C j).points → ℝ≥0
  pos : ∀ y, 0 < root y
  modulus : ∀ y, du.map (action y) = ((root y : ℝ≥0∞) ^ 2)⁻¹ • du

attribute [instance] Parabolic.haarU Parabolic.haarK

namespace Parabolic

variable (P : Parabolic C A j l)

abbrev Fibre := P.U × (A.K l)

def uk (z : P.Fibre) := z.1.val * z.2.val

def shift (y : (C.C j).points) (z : P.Fibre) : P.Fibre :=
  ⟨(P.action y).symm z.1⁻¹ * z.1,z.2⟩

def argument (y : (C.C j).points) (z : P.Fibre) :=
  z.2.val⁻¹ * (P.i y * z.1.val) * z.2.val

def constant (f : A.Test) (y : (C.C j).points) : ℂ :=
  (P.root y : ℂ) * ∫ z, A.eval l (P.argument y z) f ∂P.du.prod P.dk

theorem argument_shift (y : (C.C j).points) (z : P.Fibre) :
    P.argument y (P.shift y z) = (P.uk z)⁻¹ * P.i y * P.uk z := by
  have h := P.ad y ((P.action y).symm z.1⁻¹)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  have he : P.i y * ((P.action y).symm z.1⁻¹).val = z.1.val⁻¹ * P.i y :=
    (eq_mul_inv_iff_mul_eq.mp h).symm
  change z.2.val⁻¹ * (P.i y * (((P.action y).symm z.1⁻¹).val * z.1.val)) * z.2.val = _
  rw [← mul_assoc (P.i y), he]
  unfold uk
  group

variable (c : C.OrbitalInputs) (a : A.OrbitalInputs) (p : C.Reg j) (r : A.Reg l)

/-- Iwasawa integration and the same centralizer with the same Haar
measure on the two sides of a regular inclusion. -/
structure Common where
  image : P.i p.val = r.val
  iwasawa : a.measures.dg l = ((c.measures.dg j).prod (P.du.prod P.dk)).map
    (fun q : (C.C j).points × P.Fibre => P.i q.1 * P.uk q.2)
  iso : C.stabilizer j p ≃ₜ* A.stabilizer l r
  inclusion : ∀ h, (iso h).val = P.i h.val
  preserving : MeasurePreserving iso (c.measures.orbit j p).dh (a.measures.orbit l r).dh

/-- The absolute Jacobian for the radical substitution, and constancy
of the half modulus along the Levi orbit. -/
def Jacobian (d : ℝ≥0) : Prop :=
  0 < d ∧ ∀ m : (C.C j).points,
    let y := m⁻¹ * p.val * m
    P.du.map (fun u => (P.action y).symm u⁻¹ * u) = (d : ℝ≥0∞)⁻¹ • P.du ∧
      P.root y = P.root p.val

local instance sndU : SecondCountableTopology P.U :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance sndK : SecondCountableTopology (A.K l) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance lcU : LocallyCompactSpace P.U := P.closed.locallyCompactSpace
local instance compactK : CompactSpace (A.K l) := isCompact_iff_compactSpace.mp (A.compact l)

theorem shift_measure {d : ℝ≥0} (hd : P.Jacobian p d) (m : (C.C j).points) :
    MeasurePreserving (P.shift (m⁻¹ * p.val * m)) (P.du.prod P.dk)
      ((d : ℝ≥0∞)⁻¹ • (P.du.prod P.dk)) := by
  let y := m⁻¹ * p.val * m
  let u := fun t : P.U => (P.action y).symm t⁻¹ * t
  have hu : Measurable u := (((P.action y).symm.continuous.comp continuous_inv).mul
    continuous_id).measurable
  change MeasurePreserving (Prod.map u id) _ _
  refine ⟨hu.prodMap measurable_id,?_⟩
  have he : P.du.map u = (d : ℝ≥0∞)⁻¹ • P.du := (hd.2 m).1
  rw [← Measure.map_prod_map _ _ hu measurable_id,he,Measure.map_id,Measure.prod_smul_left]

namespace Common

variable {P c a p r} (H : P.Common c a p r)

def cosets : LeftQuotient (C.stabilizer j p) × P.Fibre → LeftQuotient (A.stabilizer l r) :=
  quotientProductMap _ _ P.i P.uk (fun t => H.inclusion t ▸ (H.iso t).property)

theorem preserving_cosets : MeasurePreserving H.cosets
    ((c.measures.quotient j p).prod (P.du.prod P.dk)) (a.measures.quotient l r) := by
  have hK : Continuous P.uk := by unfold uk; fun_prop
  let := c.measures.haar j
  let := a.measures.haar l
  let := leftQuotient_secondCountableTopology (C.stabilizer j p)
  have hi : a.measures.dg l = (1 : ℝ≥0) • ((c.measures.dg j).prod (P.du.prod P.dk)).map
      (fun q : (C.C j).points × P.Fibre => P.i q.1 * P.uk q.2) := by
    rw [one_smul,H.iwasawa]
  refine ⟨(continuous_quotientProductMap _ _ P.i P.uk hK _).measurable,?_⟩
  symm
  have he := quotientMeasure_eq_smul_map_product _ _ P.i P.uk
    (c.measures.orbit j p).closed (a.measures.orbit l r).closed hK H.iso H.inclusion
    _ _ _ _ H.preserving.map_eq (P.du.prod P.dk) _ _
    (c.measures.orbit j p).compat (a.measures.orbit l r).compat 1 hi
  rw [one_smul] at he
  exact he

theorem cosets_eval (m : (C.C j).points) (z : P.Fibre) :
    (A.ordinary l).orbitFunction r.val id (H.cosets (Quotient.mk _ m,z)) =
      P.argument (m⁻¹ * p.val * m) (P.shift (m⁻¹ * p.val * m) z) := by
  change (P.i m * P.uk z)⁻¹ * r.val * (P.i m * P.uk z) = _
  rw [P.argument_shift, ← H.image, map_mul, map_mul, map_inv]
  group

include H in
theorem classical {d : ℝ≥0} (hd : P.Jacobian p d)
    (f : A.Test) (g : C.Test) (hf : Continuous (f l).val)
    (hg : ∀ y, C.eval j y g = P.constant f y) :
    c.classical ⟨j,p⟩ g =
      (P.root p.val : ℂ) * (d : ℂ) * a.classical ⟨l,r⟩ f := by
  let F₀ := A.restrictOrbit l r f
  let G₀ := C.restrictOrbit j p g
  let vol := c.measures.quotient j p
  let m := P.du.prod P.dk
  let := leftQuotient_secondCountableTopology (C.stabilizer j p)
  let := leftQuotient_locallyCompactSpace (C.stabilizer j p)
  have hvol : vol.Regular := (c.measures.orbit j p).compat.regular
  have hc := H.preserving_cosets
  have hi : Integrable (F₀ ∘ H.cosets) (vol.prod m) :=
    hc.integrable_comp_of_integrable (a.converges l r f)
  have he : a.classical ⟨l,r⟩ f = ∫ q, ∫ z, F₀ (H.cosets (q,z)) ∂m ∂vol := by
    change (∫ q, F₀ q ∂a.measures.quotient l r) = _
    have hfm : AEStronglyMeasurable F₀ ((vol.prod m).map H.cosets) := by
      rw [hc.map_eq]
      exact (a.converges l r f).aestronglyMeasurable
    rw [← hc.map_eq,integral_map hc.measurable.aemeasurable hfm]
    exact integral_prod _ hi
  have hq (q : LeftQuotient (C.stabilizer j p)) :
      G₀ q = (P.root p.val : ℂ) * (d : ℂ) * ∫ z, F₀ (H.cosets (q,z)) ∂m := by
    induction q using Quotient.inductionOn with
    | h x =>
      let y := x⁻¹ * p.val * x
      let T := fun z => A.eval l (P.argument y z) f
      have ht : Continuous T := by
        apply hf.comp
        unfold argument
        fun_prop
      have heval (q' : LeftQuotient (A.stabilizer l r)) :
          F₀ q' = A.eval l ((A.ordinary l).orbitFunction r.val id q') f := by
        induction q' using Quotient.inductionOn with | h t => rfl
      have hcomp (z : P.Fibre) : F₀ (H.cosets (Quotient.mk _ x,z)) = T (P.shift y z) := by
        rw [heval,H.cosets_eval]
      have map : MeasurePreserving (P.shift y) m ((d : ℝ≥0∞)⁻¹ • m) := P.shift_measure p hd x
      change C.eval j y g = _
      simp_rw [hcomp]
      rw [hg,constant,show P.root y = P.root p.val from (hd.2 x).2,
        ← integral_map map.measurable.aemeasurable ht.aestronglyMeasurable,
        map.map_eq,integral_smul_measure,ENNReal.toReal_inv,ENNReal.coe_toReal,Complex.real_smul]
      change (P.root p.val : ℂ) * (∫ z, T z ∂m) =
        (P.root p.val : ℂ) * (d : ℂ) * ((((d : ℝ)⁻¹ : ℝ) : ℂ) * (∫ z, T z ∂m))
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.1.ne'
      rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel_right₀ hd']
  rw [he,← integral_const_mul]
  exact congrArg (fun u => ∫ q, u q ∂vol) (funext hq)

include H in
theorem normalized {d : ℝ≥0} (hd : P.Jacobian p d)
    (f : A.Test) (g : C.Test) (hf : Continuous (f l).val)
    (hg : ∀ y, C.eval j y g = P.constant f y) (k : ℂ)
    (hk : (C.weight j p : ℂ) * ((P.root p.val : ℂ) * (d : ℂ)) = k * (A.weight l r : ℂ)) :
    c.orbital ⟨j,p⟩ g = k * a.orbital ⟨l,r⟩ f := by
  change (C.weight j p : ℂ) * c.classical ⟨j,p⟩ g =
    k * ((A.weight l r : ℂ) * a.classical ⟨l,r⟩ f)
  rw [H.classical hd f g hf hg,← mul_assoc,hk,mul_assoc]

end Common
end Parabolic
end Langlands.Stabilization.Geometric.RegularOrbit
