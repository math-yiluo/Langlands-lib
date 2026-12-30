import Langlands.Endoscopy.GenericIntertwining.CellGallery

/-! # Evaluating an independently normalized Jacquet form on a translated window -/

noncomputable section
open Filter Topology MeasureTheory
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining
open Whittaker
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {K K' U : Subgroup G} {χ : U →* ℂˣ}
    {D : Parabolic G} {d : JacquetCell U} {ω : Module.Dual ℂ V}

namespace JacquetCell
/-- The central-fiber Jacquet formula on a compact open piece where the
character is constant, allowing a nontrivial value of the character. -/
def Reads (d : JacquetCell U) (χ : U →* ℂˣ) (K' : Subgroup G) (D : Parabolic G)
    (τ : Representation ℂ D.M V) (ω : Module.Dual ℂ V) (Ω : functionals U χ (D.ind τ)) : Prop :=
  ∀ (f : D.sections τ) (A : Set d.domain), IsCompact A → IsOpen A →
    (∀ n ∈ A, d.long⁻¹ * (n : G) ∈ K') → ∀ e : ℂˣ, (∀ n ∈ A, χ (Subgroup.inclusion d.le n) = e) →
    ∀ v : V, (∀ n : d.domain, D.eval τ f (d.long⁻¹ * n) = if n ∈ A then v else 0) →
    Ω.val f = (d.μ.real A : ℂ) * (ω v * (e : ℂ)⁻¹)

theorem Continues.reads {τ : ℂ → Representation ℂ D.M V}
    {Ω : ∀ z, functionals U χ (D.ind (τ z))} {S B : Set ℂ}
    (h : d.Continues χ D K' τ ω Ω S B) : d.Reads χ K' D (τ 0) ω (Ω 0) := by
  intro f A hc ho hk e he v hv
  obtain ⟨F, hf, rfl⟩ := h.lifts f
  have := d.haar
  apply h.eval_zero hf (analyticOnNhd_const (v := (d.μ.real A : ℂ) * (ω v * (e : ℂ)⁻¹)))
  intro z _
  have hi : d.integrand χ D (τ z) ω (F z) = A.indicator (fun _ => ω v * (e : ℂ)⁻¹) := by
    funext n
    simp only [integrand, Set.indicator]
    by_cases hn : n ∈ A
    · rw [hf z _ (hk n hn), hv, ite_eq_left hn, ite_eq_left hn, he n hn]
    · rw [OpenCell.flat_eval_eq_zero hf h.iwasawa (by rw [hv, ite_eq_right hn]) z,
        ite_eq_right hn, map_zero, zero_mul]
  unfold HasIntegral
  rw [hi]
  exact ⟨(integrable_indicator_iff ho.measurableSet).2 (integrableOn_const hc.measure_lt_top.ne),
    (integral_indicator_const _ ho.measurableSet).trans Complex.real_smul⟩

end JacquetCell

namespace LeviParabolic.ChamberCell
variable {M : Subgroup G} {Q : LeviParabolic M} {π : ℂ → Representation ℂ M V}
    {a : Q.ChamberCell K π U χ} {r : G}

/-- Identify the external Jacquet coordinates with the chamber coordinates
after translation by `r`. Only the preimage of the window has to be compactly
positioned, and the two Haar measures need not agree. -/
structure WindowChange (a : Q.ChamberCell K π U χ) (d : JacquetCell U) (K' : Subgroup G)
    (r : G) where
  coord : d.domain ≃ₜ a.cell.domain
  shift : Q.P
  phase : ℂˣ
  equation : ∀ n : d.domain, r⁻¹ * (d.long⁻¹ * (n : G)) =
    (shift : G) * (a.cell.long⁻¹ * (coord n : G))
  inside : ∀ n : d.domain, coord n ∈ a.window.carrier → d.long⁻¹ * (n : G) ∈ K'
  constant : ∀ n : d.domain, coord n ∈ a.window.carrier → χ (Subgroup.inclusion d.le n) = phase

namespace WindowChange
variable (c : a.WindowChange d K' r)

def support : Set d.domain := c.coord ⁻¹' a.window.carrier

def action : V →ₗ[ℂ] V :=
  twist Q.toParabolic.half.toMonoidHom ((π 0).comp Q.split.projection) c.shift

/-- Ratio of the external value to the normalized chamber value, including
the normalized parabolic action, the character phase and the actual volumes. -/
def ratio (ω : Module.Dual ℂ V) : ℂ :=
  ((d.μ.real c.support : ℂ) * (ω (c.action a.seed) * (c.phase : ℂ)⁻¹)) /
    ((a.cell.μ.real a.window.carrier : ℂ) * a.ω a.seed)

omit [BorelSpace G] in
theorem evaluate {τ : Representation ℂ D.M V} {Ω : functionals U χ (D.ind τ)}
    (h : d.Reads χ K' D τ ω Ω) (f : D.sections τ)
    (hf : ∀ g, D.eval τ f g = Q.toParabolic.eval (π 0) (a.test 0) (r⁻¹ * g)) :
    Ω.val f = c.ratio ω := by
  let v := a.window.normalize a.ω a.seed
  have hv (n : d.domain) : D.eval τ f (d.long⁻¹ * n) =
      if n ∈ c.support then c.action v else 0 := by
    rw [hf, c.equation, OpenCell.eval_mul, test, a.window.test_eval, a.window.value_cell]
    change c.action (if c.coord n ∈ a.window.carrier then v else 0) = _
    by_cases hn : c.coord n ∈ a.window.carrier
    · rw [ite_eq_left hn, ite_eq_left (show n ∈ c.support from hn)]
    · rw [ite_eq_right hn, map_zero, ite_eq_right (show n ∉ c.support from hn)]
  rw [h f c.support (c.coord.isCompact_preimage.mpr a.window.compact)
    (a.window.isOpen.preimage c.coord.continuous) c.inside c.phase c.constant _ hv]
  unfold v JacquetCell.Window.normalize ratio
  rw [map_smul, map_smul, smul_eq_mul, div_eq_mul_inv]
  ring

omit [BorelSpace G] in
theorem ratio_one (hm : d.μ.real c.support = a.cell.μ.real a.window.carrier)
    (hv : ω (c.action a.seed) = (c.phase : ℂ) * a.ω a.seed) : c.ratio ω = 1 := by
  rw [ratio, hm, hv, mul_comm (c.phase : ℂ), mul_assoc (a.ω a.seed),
    mul_inv_cancel₀ c.phase.ne_zero, mul_one,
    div_self (mul_ne_zero a.window.volume_ne_zero a.nonzero)]

/-- Change the long representative by both a parabolic element and a shift
in the integration domain. The character need not kill that shift. -/
def recenter (a : Q.ChamberCell K π U χ) (d : JacquetCell U) (hd : d.domain = a.cell.domain)
    {r : G} (hr : r ∈ K) (p : Q.P) (hp : (p : G) ∈ K) (u : d.domain)
    (he : r⁻¹ * d.long⁻¹ = (p : G) * (a.cell.long⁻¹ * (u : G))) :
    a.WindowChange d K r := by
  let i : d.domain ≃ₜ a.cell.domain := Homeomorph.setCongr
    (congrArg (fun L : Subgroup G => (L : Set G)) hd)
  let e := (Homeomorph.mulLeft u).trans i
  have hv (n : d.domain) : r⁻¹ * (d.long⁻¹ * (n : G)) =
      (p : G) * (a.cell.long⁻¹ * (e n : G)) := by
    change _ = (p : G) * (a.cell.long⁻¹ * ((u : G) * n))
    rw [← mul_assoc, he, mul_assoc, mul_assoc]
  refine ⟨e, p, (χ (Subgroup.inclusion d.le u))⁻¹, hv, ?_, ?_⟩
  · intro n hn
    rw [← inv_mul_cancel_left (r⁻¹) (d.long⁻¹ * (n : G)), hv, inv_inv]
    exact K.mul_mem hr (K.mul_mem hp (a.window.inside _ hn))
  · intro n hn
    have h : χ (Subgroup.inclusion d.le (u * n)) = 1 := a.window.trivialOn _ hn
    rw [map_mul, map_mul] at h
    exact eq_inv_of_mul_eq_one_right h

theorem recenter_volume (hd : d.domain = a.cell.domain)
    (hr : r ∈ K) (p : Q.P) (hp : (p : G) ∈ K) (u : d.domain)
    (he : r⁻¹ * d.long⁻¹ = (p : G) * (a.cell.long⁻¹ * (u : G))) :
    d.μ.real (recenter a d hd hr p hp u he).support =
      d.μ.real (Subgroup.inclusion (le_of_eq hd) ⁻¹' a.window.carrier) := by
  have := d.haar
  exact congrArg ENNReal.toReal (measure_preimage_mul d.μ u
    (Subgroup.inclusion (le_of_eq hd) ⁻¹' a.window.carrier))

end WindowChange
end LeviParabolic.ChamberCell
namespace PairAssembly.WeylWeights.CellGallery
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable
universe u v
variable [SecondCountableTopology G] [LocallyCompactSpace D.M] {P : Parabolic G}
    {w : Lift D P} {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ}
    {δ : Direction m} {l : List (Root m)} {k : Type*} [Field k]
    {ι : Type*} [Fintype ι] {η : Type*} {σ : SignedPermutation m}
    {π : Representation ℂ D.M V} {A : D.M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {x : PairAssembly.{u,v} F (ConductorExponent.base F) m}
    {W : x.WeylWeights w δ l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π A q z)}

local notation "ρ" => W.twists π A q

/-- Independent ordinary Jacquet normalizations are compared on the inducing
spaces using the two measured windows. -/
theorem ordinary_iff_ratios (y : w.JacquetLine K' ρ) (C : W.CellGallery K π A q T y.U y.ρ)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (s : C.source.WindowChange y.left K' 1) (t : C.target.WindowChange y.right K' w.rep) :
    w.WhittakerEquation (ρ 0) (W.ambientOperator K ρ T) (y.Ω 0) (y.Ωw 0) ↔
      t.ratio y.ωw = s.ratio y.ω := by
  rw [C.ordinary_iff h hl he hL, t.evaluate y.target.reads _ (fun _ => rfl),
    s.evaluate y.source.reads _ (by intro g; rw [inv_one, one_mul])]

/-- The residual source changes coordinates via the conjugator. The returned
target form is transported to the original self-lift before evaluation. -/
theorem exceptional_iff_ratios {P' : Parabolic G} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ δ l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π A q z)}
    (ε : Conjugator D P')
    (y : (ε.residual w₀).JacquetLine K' (fun z => ε.toLift.act (W.twists π A q z)))
    (C : W.CellGallery K π A q T y.U y.ρ)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hL : W.L.Standard)
    (s : C.source.WindowChange y.left K' ε.rep) (t : C.target.WindowChange y.right K' w₀.rep) :
    w₀.ExceptionalEquation ε (W.twists π A q 0) (W.ambientOperator K (W.twists π A q) T)
      (y.Ω 0) (ε.target w₀ (W.twists π A q 0) (y.Ωw 0)) ↔ t.ratio y.ωw = s.ratio y.ω := by
  have hτ := ε.target_continues w₀ y.target
  rw [C.exceptional_iff ε h hl he hL, t.evaluate hτ.reads _ (fun _ => rfl),
    s.evaluate y.source.reads _ (fun _ => rfl)]

end PairAssembly.WeylWeights.CellGallery
end Langlands.Endoscopy.GenericIntertwining
