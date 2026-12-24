import Langlands.Stabilization.Geometric.OrbitalLift
import Langlands.Stabilization.Geometric.LocalCentralEpsilon

/-! # Orbital charts of ordinary orbital integrals in a height chart -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.TraceFormula.Ordinary
open Langlands.HarmonicAnalysis Langlands.HarishChandraSchwartz
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open scoped Classical

universe u v w

namespace Langlands.Stabilization.Geometric

variable {M : Type u} [Group M] [TopologicalSpace M] {B : Type v} [AddCommGroup B]

local instance orbitBorel (a : M) :
    MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id M) a)) := borel _

/-- The height is a class function. -/
theorem HeightChart.height_conj (D : HeightChart M B) (x y : M) :
    D.height (x⁻¹ * y * x) = D.height y := by
  unfold HeightChart.height
  rw [ofMul_mul, ofMul_mul, map_add, map_add, ofMul_inv, map_neg]
  abel

/-- The height of a left translate. -/
theorem HeightChart.height_mul (D : HeightChart M B) (z g : M) :
    D.height (z * g) = D.linear (Additive.ofMul z) + D.height g := by
  unfold HeightChart.height
  rw [ofMul_mul, map_add]
  abel

omit [TopologicalSpace M] in
/-- The orbit function of a sum of tests. -/
theorem twistedOrbitFunction_add (y : M) (f g : M → ℂ) :
    twistedOrbitFunction (MonoidHom.id M) y (f + g) =
      twistedOrbitFunction (MonoidHom.id M) y f + twistedOrbitFunction (MonoidHom.id M) y g := by
  funext q
  exact Quotient.inductionOn q fun _ => rfl

omit [TopologicalSpace M] in
/-- The orbit function of a scalar multiple of a test. -/
theorem twistedOrbitFunction_smul (y : M) (c : ℂ) (f : M → ℂ) :
    twistedOrbitFunction (MonoidHom.id M) y (c • f) =
      c • twistedOrbitFunction (MonoidHom.id M) y f := by
  funext q
  exact Quotient.inductionOn q fun _ => rfl

variable (D : HeightChart M B) (haar : HaarFrame.{u}) {ι : Type w} (y : ι → M)
  (m : ∀ t, OrbitalLift.QuotientMeasure (y t))

/-- The ordinary orbital integral at `y t` for the measure `m t`, as a distribution, when the
orbit functions of all compact tests are integrable. -/
def orbitDistribution
    (hint : ∀ t (f : SchwartzBruhat M),
      Integrable (twistedOrbitFunction (MonoidHom.id M) (y t) f) (m t).ν) (t : ι) :
    Distribution M where
  toFun f := orbitalIntegral (y t) (m t).ν f
  map_add' f g := by
    change ∫ q, twistedOrbitFunction (MonoidHom.id M) (y t) (⇑f + ⇑g) q ∂(m t).ν =
      (∫ q, twistedOrbitFunction (MonoidHom.id M) (y t) f q ∂(m t).ν) +
        ∫ q, twistedOrbitFunction (MonoidHom.id M) (y t) g q ∂(m t).ν
    rw [twistedOrbitFunction_add]
    exact integral_add (hint t f) (hint t g)
  map_smul' c f := by
    change ∫ q, twistedOrbitFunction (MonoidHom.id M) (y t) (c • ⇑f) q ∂(m t).ν =
      c • ∫ q, twistedOrbitFunction (MonoidHom.id M) (y t) f q ∂(m t).ν
    rw [twistedOrbitFunction_smul]
    exact integral_smul c _

/-- The orbital chart whose value at `t` is the ordinary orbital integral at `y t` for the
measure `m t`, and whose height at `t` is the height of `y t`. -/
def orbitChart
    (hint : ∀ t (f : SchwartzBruhat M),
      Integrable (twistedOrbitFunction (MonoidHom.id M) (y t) f) (m t).ν) :
    OrbitalChart D ι where
  haar := haar
  ht t := D.height (y t)
  value := orbitDistribution y m hint
  atHeight t b f := by
    change ∫ q, twistedOrbitFunction (MonoidHom.id M) (y t) (D.compactCut b f) q ∂(m t).ν =
      b (D.height (y t)) * ∫ q, twistedOrbitFunction (MonoidHom.id M) (y t) f q ∂(m t).ν
    rw [← integral_const_mul]
    congr 1
    funext q
    refine Quotient.inductionOn q fun g => ?_
    change b (D.height (g⁻¹ * y t * g)) * f (g⁻¹ * y t * g) =
      b (D.height (y t)) * f (g⁻¹ * y t * g)
    rw [HeightChart.height_conj D]

variable (hint : ∀ t (f : SchwartzBruhat M),
  Integrable (twistedOrbitFunction (MonoidHom.id M) (y t) f) (m t).ν)

theorem orbitChart_ht (t : ι) : (orbitChart D haar y m hint).ht t = D.height (y t) := rfl

/-- On compact tests the chart gives the ordinary orbital integral. -/
theorem orbitChart_value (t : ι) (f : SchwartzBruhat M) :
    (orbitChart D haar y m hint).value t f = orbitalIntegral (y t) (m t).ν f := rfl

section Almost

variable [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]

/-- On almost compact tests the chart also gives the ordinary orbital integral: the orbit of
`y t` lies in the height slice of `y t`. -/
theorem orbitChart_almost (t : ι) (φ : D.ac) :
    (orbitChart D haar y m hint).almost.orbital t φ = orbitalIntegral (y t) (m t).ν φ.val := by
  change ∫ q, twistedOrbitFunction (MonoidHom.id M) (y t) (D.slice (D.height (y t)) φ) q
      ∂(m t).ν = ∫ q, twistedOrbitFunction (MonoidHom.id M) (y t) φ.val q ∂(m t).ν
  congr 1
  funext q
  refine Quotient.inductionOn q fun g => ?_
  change point (D.height (y t)) (D.height (g⁻¹ * y t * g)) * φ.val (g⁻¹ * y t * g) =
    φ.val (g⁻¹ * y t * g)
  rw [HeightChart.height_conj D]
  simp [point]

/-- The same identity on `ζ⁻¹`-equivariant almost compact tests. -/
theorem orbitChart_central (Z : Subgroup M) (ζ : Z →* Circle) (t : ι) (φ : centralAc D Z ζ) :
    (centralTests (orbitChart D haar y m hint) Z ζ).orbital t φ =
      orbitalIntegral (y t) (m t).ν φ.val.val :=
  orbitChart_almost D haar y m hint t φ.val

end Almost

/-- An index of a central translate: the class of `z * y t`. -/
structure CentralTranslate (Z : Subgroup M) (ι : Type w) where
  z : Z
  t : ι

instance (Z : Subgroup M) : SMul Z (CentralTranslate Z ι) :=
  ⟨fun z p => ⟨z * p.z, p.t⟩⟩

omit [TopologicalSpace M] in
theorem CentralTranslate.smul_def (Z : Subgroup M) (z : Z) (p : CentralTranslate Z ι) :
    z • p = ⟨z * p.z, p.t⟩ := rfl

omit [TopologicalSpace M] in
/-- Every central translate is a translate of an index with trivial central part. -/
theorem CentralTranslate.covers (Z : Subgroup M) (p : CentralTranslate Z ι) :
    ∃ (z : Z) (l : CentralTranslate Z ι), l ∈ {l : CentralTranslate Z ι | l.z = 1} ∧ z • l = p :=
  ⟨p.z, ⟨1, p.t⟩, rfl, by rw [CentralTranslate.smul_def, mul_one]⟩

section Central

variable [IsTopologicalGroup M] (Z : Subgroup M)

/-- The orbital chart of the central translates `z * y t`. Its value at `⟨z, t⟩` is the orbital
integral at `y t` of the left translate of the test by `z`. -/
def centralOrbitChart : OrbitalChart D (CentralTranslate Z ι) where
  haar := haar
  ht p := D.height (p.z.val * y p.t)
  value p := (orbitDistribution y m hint p.t).comp
    (Hecke.TestFunction.pullback (Homeomorph.mulLeft p.z.val)).toLinearMap
  atHeight p b f := by
    change ∫ q, twistedOrbitFunction (MonoidHom.id M) (y p.t)
        (fun g => D.compactCut b f (p.z.val * g)) q ∂(m p.t).ν =
      b (D.height (p.z.val * y p.t)) * ∫ q, twistedOrbitFunction (MonoidHom.id M) (y p.t)
        (fun g => f (p.z.val * g)) q ∂(m p.t).ν
    rw [← integral_const_mul]
    congr 1
    funext q
    refine Quotient.inductionOn q fun g => ?_
    change b (D.height (p.z.val * (g⁻¹ * y p.t * g))) * f (p.z.val * (g⁻¹ * y p.t * g)) =
      b (D.height (p.z.val * y p.t)) * f (p.z.val * (g⁻¹ * y p.t * g))
    rw [HeightChart.height_mul D p.z.val (g⁻¹ * y p.t * g), HeightChart.height_conj D,
      ← HeightChart.height_mul D]

theorem centralOrbitChart_ht (p : CentralTranslate Z ι) :
    (centralOrbitChart D haar y m hint Z).ht p = D.height (p.z.val * y p.t) := rfl

/-- On compact tests the value at `⟨z, t⟩` is the orbital integral at `y t` of the translate
by `z`. -/
theorem centralOrbitChart_value (p : CentralTranslate Z ι) (f : SchwartzBruhat M) :
    (centralOrbitChart D haar y m hint Z).value p f =
      orbitalIntegral (y p.t) (m p.t).ν (fun g => f (p.z.val * g)) := rfl

/-- At an index with trivial central part the value is the orbital integral at `y t`. -/
theorem centralOrbitChart_value_one (t : ι) (f : SchwartzBruhat M) :
    (centralOrbitChart D haar y m hint Z).value ⟨1, t⟩ f = orbitalIntegral (y t) (m t).ν f := by
  rw [centralOrbitChart_value]
  congr 1
  funext g
  exact congrArg f (one_mul g)

/-- For central `z`, the value at `⟨z, t⟩` is the orbital integral at `z * y t`, with the
measure `m t` on the common centralizer quotient. -/
theorem centralOrbitChart_value_eq_integral (p : CentralTranslate Z ι)
    (hz : ∀ g, Commute p.z.val g) (f : SchwartzBruhat M) :
    (centralOrbitChart D haar y m hint Z).value p f = OrbitalLift.integral (m p.t) p.z.val hz f :=
  (OrbitalLift.integral_eq (m p.t) p.z.val hz f).symm

variable [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]

/-- On almost compact tests the value at `⟨z, t⟩` is the orbital integral at `y t` of the
translate by `z`: the translated orbit lies in the height slice of `z * y t`. -/
theorem centralOrbitChart_almost (p : CentralTranslate Z ι) (φ : D.ac) :
    (centralOrbitChart D haar y m hint Z).almost.orbital p φ =
      orbitalIntegral (y p.t) (m p.t).ν (fun g => φ.val (p.z.val * g)) := by
  change ∫ q, twistedOrbitFunction (MonoidHom.id M) (y p.t)
      (fun g => D.slice (D.height (p.z.val * y p.t)) φ (p.z.val * g)) q ∂(m p.t).ν =
    ∫ q, twistedOrbitFunction (MonoidHom.id M) (y p.t) (fun g => φ.val (p.z.val * g)) q
      ∂(m p.t).ν
  congr 1
  funext q
  refine Quotient.inductionOn q fun g => ?_
  change point (D.height (p.z.val * y p.t)) (D.height (p.z.val * (g⁻¹ * y p.t * g))) *
      φ.val (p.z.val * (g⁻¹ * y p.t * g)) = φ.val (p.z.val * (g⁻¹ * y p.t * g))
  rw [HeightChart.height_mul D p.z.val (g⁻¹ * y p.t * g), HeightChart.height_conj D,
    ← HeightChart.height_mul D]
  simp [point]

/-- The same identity on `ζ⁻¹`-equivariant almost compact tests. -/
theorem centralOrbitChart_central (ζ : Z →* Circle) (p : CentralTranslate Z ι)
    (φ : centralAc D Z ζ) :
    (centralTests (centralOrbitChart D haar y m hint Z) Z ζ).orbital p φ =
      orbitalIntegral (y p.t) (m p.t).ν (fun g => φ.val.val (p.z.val * g)) :=
  centralOrbitChart_almost D haar y m hint Z p φ.val

/-- Central translation of classes: the value of a `ζ⁻¹`-equivariant test at `z • p` is
`ζ(z)⁻¹` times its value at `p`. -/
theorem isCentralTranslation_centralOrbitChart (ζ : Z →* Circle) :
    IsCentralTranslation (centralOrbitChart D haar y m hint Z) Z ζ := by
  intro z p φ
  rw [centralOrbitChart_central, centralOrbitChart_central]
  change (∫ q, twistedOrbitFunction (MonoidHom.id M) (y p.t)
      (fun g => φ.val.val ((z * p.z).val * g)) q ∂(m p.t).ν) =
    (ζ z : ℂ)⁻¹ * ∫ q, twistedOrbitFunction (MonoidHom.id M) (y p.t)
      (fun g => φ.val.val (p.z.val * g)) q ∂(m p.t).ν
  rw [← integral_const_mul]
  congr 1
  funext q
  refine Quotient.inductionOn q fun g => ?_
  change φ.val.val ((z * p.z).val * (g⁻¹ * y p.t * g)) =
    (ζ z : ℂ)⁻¹ * φ.val.val (p.z.val * (g⁻¹ * y p.t * g))
  rw [Subgroup.coe_mul, mul_assoc]
  exact (mem_centralAc.mp φ.property) z _

end Central

end Langlands.Stabilization.Geometric
