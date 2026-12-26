import Langlands.Stabilization.Geometric.LocalOrbitChart
import Langlands.Stabilization.Geometric.LocalShalikaGerm
import Langlands.Stabilization.Local.Weighted.GermsProof
import Langlands.Stabilization.Ordinary.Local.CentralProjectionProof
import Langlands.Endoscopy.Weighted.OrbitalSupportProof
import Langlands.Topology.LocallyProfiniteProof

/-! # Central projection and the ordinary local orbital quotient -/

noncomputable section

open Set MeasureTheory Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.TraceFormula.Ordinary Langlands.Hecke
open Langlands.HarmonicAnalysis Langlands.HarishChandraSchwartz
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open scoped Pointwise Classical

set_option autoImplicit false

universe u v w s

namespace Langlands.Stabilization.Geometric

variable {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [TotallyDisconnectedSpace M] {B : Type v} [AddCommGroup B]
  (D : HeightChart M B) {Z : Subgroup M} [Z.Normal] [MeasurableSpace Z] [BorelSpace Z]
  (ω : SmoothUnitaryCharacter Z) (dz : Measure Z) [dz.IsHaarMeasure]
  (hZ : IsClosed (Z : Set M)) (hc : Z ≤ Subgroup.center M)
  (hD : ∀ b : B, IsCompact ((Z : Set M) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}))

include hD in
theorem centralAverage_mem_ac (f : SchwartzBruhat M) :
    (CentralCharacterTest.average ω dz hZ hc f : M → ℂ) ∈ D.ac ∧
    HasCompactSupportModulo Z (CentralCharacterTest.average ω dz hZ hc f) := by
  let F := CentralCharacterTest.average ω dz hZ hc f
  have hs : HasCompactSupportModulo Z F := by
    refine ⟨Function.support (f : M → ℂ), TestFunction.isCompact_support f, ?_⟩
    have ht : tsupport (F : M → ℂ) = Function.support (F : M → ℂ) :=
      (show IsClosed (Function.support (F : M → ℂ)) from
        (F.locallyConstant.isClopen_fiber 0).compl.isClosed).closure_eq
    rw [ht]
    intro x hx
    obtain ⟨y, hy, he⟩ := CentralCharacterTest.quotientSupport_average_subset ω dz hZ hc f
      (show QuotientGroup.mk x ∈ CentralCharacterTest.quotientSupport Z F from ⟨x, hx, rfl⟩)
    exact ⟨x / y, QuotientGroup.eq_iff_div_mem.mp he.symm, y, hy, div_mul_cancel x y⟩
  refine ⟨mem_ac_of_hasCompactSupportModulo D hD ?_ hs, hs⟩
  obtain ⟨K, -, hK⟩ := exists_isBiInvariant_schwartzBruhat f ⊤
  refine ⟨K, fun a ha b hb x => ?_⟩
  simp only [CentralCharacterTest.average_apply]
  apply integral_congr_ae
  filter_upwards with z
  have e : a * z.val = z.val * a := Subgroup.mem_center_iff.mp (hc z.property) a
  rw [← mul_assoc, ← mul_assoc, ← e, mul_assoc a, hK a ha b hb]

/-- Projection onto the compact-modulo-centre subspace in the height chart. -/
def centralCompactAverage : SchwartzBruhat M →ₗ[ℂ] centralCompact D Z ω.toMonoidHom where
  toFun f := ⟨⟨CentralCharacterTest.average ω dz hZ hc f,
    (centralAverage_mem_ac D ω dz hZ hc hD f).1⟩,
    mem_centralCompact.mpr ⟨(CentralCharacterTest.average ω dz hZ hc f).equivariant,
      (centralAverage_mem_ac D ω dz hZ hc hD f).2⟩⟩
  map_add' f g := Subtype.ext (Subtype.ext (congrArg (fun F : CentralCharacterTest Z ω => F.val)
    (map_add (CentralCharacterTest.average ω dz hZ hc) f g)))
  map_smul' c f := Subtype.ext (Subtype.ext (congrArg (fun F : CentralCharacterTest Z ω => F.val)
    (map_smul (CentralCharacterTest.average ω dz hZ hc) c f)))

theorem centralCompactAverage_apply (f : SchwartzBruhat M) (x : M) :
    (centralCompactAverage D ω dz hZ hc hD f).val.val x =
      ∫ z : Z, (ω z : ℂ) * f (z.val * x) ∂dz := rfl

/-- Every compact-modulo-centre test is the weighted central average of a compact test. -/
theorem surjective_centralCompactAverage :
    Function.Surjective (centralCompactAverage D ω dz hZ hc hD) := by
  intro φ
  obtain ⟨K, hK⟩ := φ.val.property.1
  have hl := HarishChandraSchwartz.IsBiInvariant.isLocallyConstant hK
  obtain ⟨he, C, hC, hs⟩ := mem_centralCompact.mp φ.property
  have hq : IsCompact (CentralCharacterTest.quotientSupport Z φ.val.val) := by
    refine (hC.image (QuotientGroup.continuous_mk (N := Z))).of_isClosed_subset
      (CentralCharacterTest.isClopen_quotientSupport_of_equivariant (ω := ω) hl he).isClosed ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, y, hy, rfl⟩ := hs (subset_closure hx)
    exact ⟨y, hy, (QuotientGroup.eq_iff_div_mem.mpr (by rwa [mul_div_cancel_right])).symm⟩
  let F : CentralCharacterTest Z ω := ⟨φ.val.val, hl, hq, he⟩
  obtain ⟨f, hf, -⟩ := Ordinary.Local.centralProjection M Z hZ hc ω dz F
  exact ⟨f, Subtype.ext (Subtype.ext (congrArg (fun φ : CentralCharacterTest Z ω => φ.val) hf))⟩

/-- The two commuting actions used in the central orbital quotient. -/
abbrev centralConjugation (hc : Z ≤ Subgroup.center M) : MulAction (Z × M) M where
  smul a x := a.1.val * (a.2 * x * a.2⁻¹)
  one_smul x := by change (1 : M) * (1 * x * 1⁻¹) = _; simp
  mul_smul a b x := by
    change (a.1.val * b.1.val) * (a.2 * b.2 * x * (a.2 * b.2)⁻¹) =
      a.1.val * (a.2 * (b.1.val * (b.2 * x * b.2⁻¹)) * a.2⁻¹)
    have he := Subgroup.mem_center_iff.mp (hc b.1.property) a.2
    rw [← mul_assoc a.2 b.1.val, he]
    simp only [mul_inv_rev, mul_assoc]

private local instance orbitSpaceBorel (a : M) :
    MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id M) a)) := borel _

private local instance orbitSpaceBorelSpace (a : M) :
    BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id M) a)) := ⟨rfl⟩

omit [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M] in
theorem orbitalIntegral_conjugate_function (a : M) (m : OrbitalLift.QuotientMeasure a)
    (g : M) (f : M → ℂ) :
    orbitalIntegral a m.ν (fun x => f (g * x * g⁻¹)) = orbitalIntegral a m.ν f := by
  let C := twistedCentralizer (MonoidHom.id M) a
  let e := rightTranslate C g⁻¹
  have hp : MeasurePreserving e m.ν m.ν := m.invariant g⁻¹
  let F := twistedOrbitFunction (MonoidHom.id M) a f
  have he : twistedOrbitFunction (MonoidHom.id M) a (fun x => f (g * x * g⁻¹)) = F ∘ e := by
    funext q
    refine Quotient.inductionOn q fun x => ?_
    change f (g * (x⁻¹ * a * x) * g⁻¹) = f ((x * g⁻¹)⁻¹ * a * (x * g⁻¹))
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [he]
  exact hp.integral_comp e.measurableEmbedding F

theorem centralCompactAverage_translate (z : Z) (g : M) (f F : SchwartzBruhat M)
    (hF : ∀ x, F x = f (z.val * (g * x * g⁻¹))) (x : M) :
    (centralCompactAverage D ω dz hZ hc hD F).val.val x =
      (ω z : ℂ)⁻¹ * (centralCompactAverage D ω dz hZ hc hD f).val.val (g * x * g⁻¹) := by
  change _ = (ω z : ℂ)⁻¹ * CentralCharacterTest.average ω dz hZ hc f (g * x * g⁻¹)
  rw [← CentralCharacterTest.equivariant, centralCompactAverage_apply,
    CentralCharacterTest.average_apply]
  apply integral_congr_ae
  filter_upwards with w
  have h₁ := Subgroup.mem_center_iff.mp (hc w.property) g
  have h₂ := Subgroup.mem_center_iff.mp (hc w.property) z.val
  rw [hF, ← mul_assoc g, h₁, mul_assoc w.val, mul_assoc w.val, ← mul_assoc z.val, h₂]
  simp only [mul_assoc]

variable (haar : HaarFrame.{u}) {ι : Type w} (y : ι → M)
  (m : ∀ t, OrbitalLift.QuotientMeasure (y t))
  (hint : ∀ t (f : SchwartzBruhat M),
    Integrable (twistedOrbitFunction (MonoidHom.id M) (y t) f) (m t).ν)
  (S : Set (CentralTranslate Z ι))

local notation "A" => centralCompactTests (centralOrbitChart D haar y m hint Z) Z ω.toMonoidHom S

/-- The value of a projected compact test at any translated index. -/
theorem eval_centralCompactAverage (f : SchwartzBruhat M) (j : S) :
    (A).eval j ((A).classOf (centralCompactAverage D ω dz hZ hc hD f)) =
      orbitalIntegral (y j.val.t) (m j.val.t).ν
        (fun x => (centralCompactAverage D ω dz hZ hc hD f).val.val (j.val.z.val * x)) :=
  centralOrbitChart_almost D haar y m hint Z j.val _

theorem classOf_centralCompactAverage_translate (z : Z) (g : M) (f F : SchwartzBruhat M)
    (hF : ∀ x, F x = f (z.val * (g * x * g⁻¹))) :
    (A).classOf (centralCompactAverage D ω dz hZ hc hD F) =
      (ω z : ℂ)⁻¹ • (A).classOf (centralCompactAverage D ω dz hZ hc hD f) := by
  apply (orbitalQuotient A).2
  intro j
  rw [map_smul, eval_centralCompactAverage, eval_centralCompactAverage, smul_eq_mul,
    ← orbitalIntegral_conjugate_function _ _ g
      (fun x => (centralCompactAverage D ω dz hZ hc hD f).val.val (j.val.z.val * x))]
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [← integral_const_mul]
  congr 1
  funext q
  refine Quotient.inductionOn q fun x => ?_
  let b := x⁻¹ * y j.val.t * x
  change (centralCompactAverage D ω dz hZ hc hD F).val.val (j.val.z.val * b) =
    (ω z : ℂ)⁻¹ * (centralCompactAverage D ω dz hZ hc hD f).val.val
      (j.val.z.val * (g * b * g⁻¹))
  have he := Subgroup.mem_center_iff.mp (hc j.val.z.property) g
  rw [centralCompactAverage_translate D ω dz hZ hc hD z g f F hF, ← mul_assoc g, he]
  simp only [mul_assoc]

private theorem orbit_nonarchimedean (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] :
    NonarchimedeanGroup G where
  is_nonarchimedean U hU := by
    obtain ⟨H, -, hH⟩ :=
      ((Langlands.Topology.LocallyProfiniteProof.vanDantzig G).mp
        Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨H, hH⟩

variable {Y : Type s} (π : M → Y)

/-- A class map constant on combined central translation and conjugacy orbits
gives a support criterion for the projected orbital integrals. -/
theorem eval_centralCompactAverage_zero
    (hi : ∀ (z : Z) (g x : M), π (z.val * (g * x * g⁻¹)) = π x)
    (j : S) (f : SchwartzBruhat M) (hf : ∀ x, π x = π (y j.val.t) → f x = 0) :
    (A).eval j ((A).classOf (centralCompactAverage D ω dz hZ hc hD f)) = 0 := by
  rw [eval_centralCompactAverage]
  unfold orbitalIntegral twistedOrbitalIntegral
  apply integral_eq_zero_of_ae
  filter_upwards with q
  refine Quotient.inductionOn q fun g => ?_
  change (centralCompactAverage D ω dz hZ hc hD f).val.val
    (j.val.z.val * (g⁻¹ * y j.val.t * g)) = 0
  rw [centralCompactAverage_apply]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  rw [hf, mul_zero]
  · rfl
  · simpa only [Subgroup.coe_mul, mul_assoc, inv_inv] using hi (z * j.val.z) g⁻¹ (y j.val.t)

variable [TopologicalSpace Y]

/-- Ordinary orbital quotient for central translates of the given lifts.
The fibres of `π` are finite unions of conjugacy classes modulo `Z`. -/
def centralOrbitSpace [SigmaCompactSpace M] (hp : Continuous π)
    (hi : ∀ (z : Z) (g x : M), π (z.val * (g * x * g⁻¹)) = π x)
    (hf : ∀ c, ∃ T : Finset M, ∀ x, π x = c →
      ∃ a ∈ T, ∃ (z : Z) (g : M), z.val * (g * a * g⁻¹) = x) :
    OrbitalSpace A (fun j : S => π (y j.val.t)) := by
  letI : LocallyCompactSpace Z := hZ.locallyCompactSpace
  letI : SigmaCompactSpace Z := hZ.sigmaCompactSpace
  letI : MulAction (Z × M) M := centralConjugation hc
  letI : ContinuousSMul (Z × M) M := by
    constructor
    change Continuous (fun a : (Z × M) × M => a.1.1.val * (a.1.2 * a.2 * a.1.2⁻¹))
    fun_prop
  refine {
    G := Z × M
    nonarch := orbit_nonarchimedean _
    X := M
    π := π
    cont := hp
    invariant := fun a x => hi a.1 a.2 x
    finite := ?_
    ω := (Circle.toUnits.comp (ω.toMonoidHom.comp (MonoidHom.fst Z M)))⁻¹
    smooth := (ω.locallyConstant.comp_continuous continuous_fst).comp (fun x => (Circle.toUnits x)⁻¹)
    test := (A).classOf.comp (centralCompactAverage D ω dz hZ hc hD)
    onto := ?_
    transforms := ?_
    fiber := eval_centralCompactAverage_zero D ω dz hZ hc hD haar y m hint S π hi }
  · intro c
    obtain ⟨T, hT⟩ := hf c
    refine (T.finite_toSet.image (Quotient.mk (MulAction.orbitRel (Z × M) M))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, z, g, he⟩ := hT x hx
    exact ⟨a, ha, (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨(z, g), he⟩)).symm⟩
  · exact (Submodule.mkQ_surjective _).comp (surjective_centralCompactAverage D ω dz hZ hc hD)
  · intro a f
    exact classOf_centralCompactAverage_translate D ω dz hZ hc hD haar y m hint S
      a.1 a.2 f (TestFunction.pullback (Homeomorph.smul a) f) (fun _ => rfl)

/-- For a commutative Levi the quotient by the central subgroup is itself a
class space. Each fibre is a single orbit. -/
def commutativeOrbitSpace [SigmaCompactSpace M] (hcomm : ∀ x y : M, x * y = y * x) :
    OrbitalSpace A (fun j : S => (QuotientGroup.mk (y j.val.t) : M ⧸ Z)) := by
  have hcent : Z ≤ Subgroup.center M := fun _ _ => Subgroup.mem_center_iff.mpr fun _ => hcomm _ _
  refine centralOrbitSpace D ω dz hZ hcent hD haar y m hint S
    (QuotientGroup.mk : M → M ⧸ Z) QuotientGroup.continuous_mk ?_ ?_
  · intro z g x
    rw [hcomm g x, mul_inv_cancel_right, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff _).2 z.property, one_mul]
  · intro c
    refine Quotient.inductionOn c fun a => ?_
    refine ⟨{a}, fun x hx => ⟨a, Finset.mem_singleton_self _, ⟨x / a,
      QuotientGroup.eq_iff_div_mem.mp hx⟩, 1, ?_⟩⟩
    change x / a * (1 * a * 1⁻¹) = x
    simp

variable [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
  {T : Tests.{u,w}} {p : T.Index → Y}

/-- The orbit-count theorem supplies the finite-dimensional local quotient
used to represent singular forms by compact tests. -/
theorem finiteDimensional_localTests_of_orbitalSpace
    (P : OrbitalSpace T p) (c : Y) : FiniteDimensional ℂ (LocalTests T (classFilter p c)) :=
  (orbitalSupport.2.1 T Y p P c).1

theorem isGerm_shalikaGerm_of_orbitalSpace (P : OrbitalSpace T p) (c : Y) :
    IsGerm T (classFilter p c) (shalikaGerm T p c) :=
  isGerm_shalikaGerm T p Langlands.Stabilization.Local.Weighted.ordinaryShalikaLaws
    (finiteDimensional_localTests_of_orbitalSpace P) c


end Langlands.Stabilization.Geometric
