import Langlands.Endoscopy.GenericIntertwining.LeviSpecialization
import Langlands.Endoscopy.GenericIntertwining.TranslatedCoefficient
import Langlands.Endoscopy.GenericIntertwining.EmptyStep
import Langlands.Endoscopy.GenericIntertwining.ResidualFamily

/-! # Translation of both Jacquet continuations and the coefficient equation -/

open Filter Topology MeasureTheory
noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

universe u v

namespace Conjugator

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {D F : Parabolic G} (ε : Conjugator D F) (w : Lift D D)
    {π : ℂ → Representation ℂ D.M V} {K : Subgroup G}
    {U : Subgroup G} {χ : U →* ℂˣ} {c : JacquetCell U} {S B : Set ℂ}
    {ω : Module.Dual ℂ V}

/-- Pull the left Jacquet cell and its continuation back to the original source. -/
theorem source_continues (hε : ε.rep ∈ K)
    (hi : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
    {Ω : ∀ z, Whittaker.functionals U χ (F.ind (ε.toLift.act (π z)))}
    (h : c.Continues χ F K (fun z => ε.toLift.act (π z)) ω Ω S B) :
    (c.pullback ε.rep).Continues χ D K π ω
      (fun z => Whittaker.functionalsComap (ε.left (π z)).toIntertwiningMap (Ω z)) S B where
  compact := h.compact
  isOpen := h.isOpen
  iwasawa := hi
  lifts f := by
    obtain ⟨g, hg, h₀⟩ := h.lifts (ε.left (π 0) f)
    let t : ∀ z, D.sections (π z) := fun z => (ε.left (π z)).symm (g z)
    have he (z : ℂ) : ε.left (π z) (t z) = g z := (ε.left (π z)).apply_symm_apply _
    refine ⟨t, ?_, (ε.left (π 0)).injective ((he 0).trans h₀)⟩
    intro z k hk
    have ht := hg z (ε.rep * k) (K.mul_mem hε hk)
    rw [← he z, ← he 0, left_eval, left_eval, inv_mul_cancel_left] at ht
    exact ht
  zero := h.zero
  connected := h.connected
  openSet := h.openSet
  region := h.region
  openRegion := h.openRegion
  nonempty := h.nonempty
  integral z hz f := by
    have ht := h.integral z hz (ε.left (π z) f)
    unfold JacquetCell.HasIntegral at ht
    rw [JacquetCell.integrand_left] at ht
    exact ht
  analytic f hf := h.analytic _ (ε.flat hε hf)

/-- The inverse target alignment is constant on the inducing space. -/
theorem target_continues
    {Ω : ∀ z, Whittaker.functionals U χ (D.ind ((ε.residual w).act (ε.toLift.act (π z))))}
    (h : c.Continues χ D K (fun z => (ε.residual w).act (ε.toLift.act (π z))) ω Ω S B) :
    c.Continues χ D K (fun z => w.act (π z)) ω
      (fun z => ε.target w (π z) (Ω z)) S B := by
  have hi (z : ℂ) (v : V) : ((ε.factor w).align (π z)).symm v = v := by
    apply ((ε.factor w).align (π z)).injective
    exact (((ε.factor w).align (π z)).apply_symm_apply v).trans
      ((ε.factor w).correction_one (π z) rfl v).symm
  have h' := h.comap (fun z => ((ε.factor w).align (π z)).symm)
    (fun z v => (hi z v).trans (hi 0 v).symm)
  have he : ω.comp ((ε.factor w).align (π 0)).symm.toLinearEquiv.toLinearMap = ω := by
    apply LinearMap.ext
    intro v
    exact congrArg ω (hi 0 v)
  rw [he] at h'
  exact h'

variable (y : (ε.residual w).JacquetLine K (fun z => ε.toLift.act (π z)))
    (hε : ε.rep ∈ K) (hi : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)

/-- Both functionals viewed on the original parabolic. -/
def jacquetBack : w.JacquetLine K π where
  U := y.U
  ρ := y.ρ
  left := y.left.pullback ε.rep
  right := y.right
  ω := y.ω
  ωw := y.ωw
  Ω z := Whittaker.functionalsComap (ε.left (π z)).toIntertwiningMap (y.Ω z)
  Ωw z := ε.target w (π z) (y.Ωw z)
  S := y.S
  B := y.B
  B' := y.B'
  source := ε.source_continues hε hi y.source
  target := ε.target_continues w y.target

variable {J : ∀ z, (F.ind (ε.toLift.act (π z))).IntertwiningMap
      (D.ind ((ε.residual w).act (ε.toLift.act (π z))))}

theorem jacquetBack_meromorphic
    (hm : ∀ f : ∀ z, F.sections (ε.toLift.act (π z)), Flat F K (fun z => ε.toLift.act (π z)) f →
      MeromorphicOn (fun z => (y.Ωw z).val (J z (f z))) y.S)
    (f : ∀ z, D.sections (π z)) (hf : Flat D K π f) :
    MeromorphicOn (fun z => ((ε.jacquetBack w y hε hi).Ωw z).val
      (ε.translate w (π z) (J z) (f z))) y.S := by
  simp only [jacquetBack, target_translate]
  exact hm _ (ε.flat hε hf)

theorem jacquetBack_coefficient {s : ℂ} {C : ℂ → ℂ}
    (hc : ∃ᶠ z in 𝓝[≠] s, ∀ v : F.sections (ε.toLift.act (π z)),
      C z * (y.Ωw z).val (J z v) = (y.Ω z).val v) :
    ∃ᶠ z in 𝓝[≠] s, ∀ v : D.sections (π z),
      C z * ((ε.jacquetBack w y hε hi).Ωw z).val (ε.translate w (π z) (J z) v) =
        ((ε.jacquetBack w y hε hi).Ω z).val v := by
  refine hc.mono fun z hz v => ?_
  simp only [jacquetBack, target_translate]
  exact hz (ε.left (π z) v)

theorem jacquetBack_equation
    (R : (D.ind (π 0)).IntertwiningMap (D.ind (w.act (π 0))))
    (h : w.WhittakerEquation (π 0) R ((ε.jacquetBack w y hε hi).Ω 0)
      ((ε.jacquetBack w y hε hi).Ωw 0)) :
    w.ExceptionalEquation ε (π 0) R (y.Ω 0) (ε.target w (π 0) (y.Ωw 0)) :=
  h

include hε hi in
/-- Reduce an exceptional coefficient comparison to a comparison on the
original model with its translated operator and Jacquet data. -/
theorem exceptional_of_jacquetBack {s : ℂ} {C : ℂ → ℂ}
    (R : (D.ind (π 0)).IntertwiningMap (D.ind (w.act (π 0))))
    (hs : s ∈ y.S) (hc : MeromorphicOn C y.S)
    (he : ∃ᶠ z in 𝓝[≠] s, ∀ v : F.sections (ε.toLift.act (π z)),
      C z * (y.Ωw z).val (J z v) = (y.Ω z).val v)
    (hm : ∀ f : ∀ z, F.sections (ε.toLift.act (π z)), Flat F K (fun z => ε.toLift.act (π z)) f →
      MeromorphicOn (fun z => (y.Ωw z).val (J z (f z))) y.S)
    (h : ∀ t : w.JacquetLine K π, s ∈ t.S → MeromorphicOn C t.S →
      (∃ᶠ z in 𝓝[≠] s, ∀ v : D.sections (π z),
        C z * (t.Ωw z).val (ε.translate w (π z) (J z) v) = (t.Ω z).val v) →
      (∀ f : ∀ z, D.sections (π z), Flat D K π f →
        MeromorphicOn (fun z => (t.Ωw z).val (ε.translate w (π z) (J z) (f z))) t.S) →
      w.WhittakerEquation (π 0) R (t.Ω 0) (t.Ωw 0)) :
    w.ExceptionalEquation ε (π 0) R (y.Ω 0) (ε.target w (π 0) (y.Ωw 0)) :=
  ε.jacquetBack_equation w y hε hi R
    (h (ε.jacquetBack w y hε hi) hs hc (ε.jacquetBack_coefficient w y hε hi he)
      (ε.jacquetBack_meromorphic w y hε hi hm))

end Conjugator

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open MeasureTheory

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

open HarmonicAnalysis MeasureTheory.Measure

attribute [local instance] pointCountable pointMeasurable pointBorel
attribute [local instance] quotientFieldCountable

variable [MeasurableSpace k] [BorelSpace k] {V : Type v} [AddCommGroup V] [Module ℂ V]


namespace CompactModel.IntegralFamily

variable {C : CompactModel i} {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure k}
    {w : Lift (datum χ) (datum ψ)} {π : ℂ → Representation ℂ (datum χ).M V}
    {S₀ : Set (LeviParabolic (datum χ).M)} {L : ∀ z, SameLeviFamily (datum χ).M (π z)}
    {X : IntegralFamily T μ₀ w π}
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient (datum χ).N w.pullback.N 1)]

    {ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1)}
    {r : ℂ → LeviParabolic (datum χ).M → LeviParabolic (datum χ).M → ℂ}
    {R₀ : SameLeviFamily (datum χ).M (π 0)} {κ : ℂ → ℂ} {s : ℂ}
    {J : ∀ z, ((datum χ).ind (π z)).IntertwiningMap ((datum ψ).ind (w.act (π z)))}

/-- Specialize directly from an evaluated coefficient and a limit of scalar
products. This also applies to a chain on a translated source. -/
theorem LeviPresentation.of_coefficient (H : X.LeviPresentation S₀ L ν)
    (y : w.JacquetLine C.K.toSubgroup π) (hs : s ∈ y.S)
    {c a : ℂ → ℂ} (hc : MeromorphicOn c y.S)
    (he : ∃ᶠ z in 𝓝[≠] s, ∀ f : (datum χ).sections (π z),
      c z * (y.Ωw z).val (J z f) = (y.Ω z).val f)
    (hp : Tendsto (c * a) (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hJ : ∀ z (hz : X.domain z), J z = X.J z hz)
    (hm : ∀ f : ∀ z, (datum χ).sections (π z), Flat (datum χ) C.K.toSubgroup π f →
      MeromorphicOn (fun z => (y.Ωw z).val (J z (f z))) y.S)
    (hreg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), X.domain z)
    (hR : SameLeviFamily.IsNormalizedValue C.K.toSubgroup S₀ π L r 0 R₀)
    (hκ : AnalyticAt ℂ κ 0)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      a z * (κ z * (r z (datum χ).toLevi w.pullback)⁻¹) = 1) :
    w.WhittakerEquation (π 0) (w.normalizedOperator (π 0) R₀ (κ 0)) (y.Ω 0) (y.Ωw 0) := by
  obtain ⟨B, ha, hb, U, hu, O, ho, _, hd, hn⟩ := hR
  let e := y.evaluations H.compact H.source H.target ha hκ (J := J) hm
  have ht : w.normalizedOperator (π 0) (B 0) (κ 0) = w.normalizedOperator (π 0) R₀ (κ 0) := by
    unfold Lift.normalizedOperator
    rw [hb _ H.source _ H.target]
  rw [← ht]
  refine e.whittaker_of_frequent_scaling hs hc (fun f _ => he.mono fun z hz => hz (f z)) ?_ hp
  refine ((frequent_open hu ho hd).and_eventually
    (hreg.and ((H.decomposition 0).and hr))).mono ?_
  rintro z ⟨hz, hz', hD, heq⟩ f
  rw [hJ z hz', hD hz', normalized_smul (B z) (L z) _ _ (hn z hz _ H.source _ H.target) f,
    ← mul_smul, heq, one_smul]

end CompactModel.IntegralFamily

namespace CompactModel.IntegralFamily

variable {C : CompactModel i} {T : C.IntegralLift} {μ₀ : AdditiveHaarMeasure k}
    {w : Lift (datum χ) (datum χ)} {π : ℂ → Representation ℂ (datum χ).M V}
    {τ : ℂ → Representation ℂ (datum ψ).M V}
    {S₀ : Set (LeviParabolic (datum χ).M)} {L : ∀ z, SameLeviFamily (datum χ).M (π z)}
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    {ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1)}
    {r : ℂ → LeviParabolic (datum χ).M → LeviParabolic (datum χ).M → ℂ}
    {R₀ : SameLeviFamily (datum χ).M (π 0)} {κ : ℂ → ℂ} {s : ℂ}

set_option maxHeartbeats 600000 in
/-- For a self-lift the coefficient may come from the residual family.
Only the original same-Levi normalized value occurs. -/
theorem exceptional_on_action (ε : Conjugator (datum χ) (datum ψ))
    (hε : moved χ ε.rep = ψ) (hK : ε.rep ∈ C.K)
    {Y : IntegralFamily T μ₀ (ε.residual w) (fun z => ε.toLift.act (π z))}
    (H : (translateBack ε w Y hε hK).LeviPresentation S₀ L ν)
    (y : (ε.residual w).JacquetLine C.K.toSubgroup (fun z => ε.toLift.act (π z))) (hs : s ∈ y.S)
    {J : ∀ z, ((datum ψ).ind (ε.toLift.act (π z))).IntertwiningMap ((datum χ).ind ((ε.residual w).act (ε.toLift.act (π z))))}
    {c a : ℂ → ℂ} (hc : MeromorphicOn c y.S)
    (he : ∃ᶠ z in 𝓝[≠] s, ∀ f : (datum ψ).sections (ε.toLift.act (π z)),
      c z * (y.Ωw z).val (J z f) = (y.Ω z).val f)
    (hp : Tendsto (c * a) (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hJ : ∀ z (hz : Y.domain z), J z = Y.J z hz)
    (hm : ∀ f : ∀ z, (datum ψ).sections (ε.toLift.act (π z)), Flat (datum ψ) C.K.toSubgroup (fun z => ε.toLift.act (π z)) f →
      MeromorphicOn (fun z => (y.Ωw z).val (J z (f z))) y.S)
    (hreg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Y.domain z)
    (hR : SameLeviFamily.IsNormalizedValue C.K.toSubgroup S₀ π L r 0 R₀)
    (hκ : AnalyticAt ℂ κ 0)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      a z * (κ z * (r z (datum χ).toLevi w.pullback)⁻¹) = 1) :
    w.ExceptionalEquation ε (π 0) (w.normalizedOperator (π 0) R₀ (κ 0))
      (y.Ω 0) (ε.target w (π 0) (y.Ωw 0)) := by
  refine ε.exceptional_of_jacquetBack w y hK (C.iwasawa χ) _ hs hc he hm ?_
  intro t ht hc' he' hm'
  have hj : ∀ z (hz : Y.domain z),
      ε.translate w (π z) (J z) = ε.translate w (π z) (Y.J z hz) :=
    fun z hz => congrArg (ε.translate w (π z)) (hJ z hz)
  exact H.of_coefficient (J := fun z => ε.translate w (π z) (J z))
    t ht hc' he' hp hj hm' hreg hR hκ hr

set_option maxHeartbeats 600000 in
/-- Identify the residual inducing actions pointwise before applying the translation. -/
theorem exceptional_of_coefficient (ε : Conjugator (datum χ) (datum ψ))
    (hε : moved χ ε.rep = ψ) (hK : ε.rep ∈ C.K)
    (hπ : ∀ z, τ z = ε.toLift.act (π z))
    {Y : IntegralFamily T μ₀ (ε.residual w) τ}
    (H : (fromResidual ε w Y hε hK hπ).LeviPresentation S₀ L ν)
    (y : (ε.residual w).JacquetLine C.K.toSubgroup τ) (hs : s ∈ y.S)
    {J : ∀ z, ((datum ψ).ind (τ z)).IntertwiningMap ((datum χ).ind ((ε.residual w).act (τ z)))}
    {c a : ℂ → ℂ} (hc : MeromorphicOn c y.S)
    (he : ∃ᶠ z in 𝓝[≠] s, ∀ f : (datum ψ).sections (τ z),
      c z * (y.Ωw z).val (J z f) = (y.Ω z).val f)
    (hp : Tendsto (c * a) (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hJ : ∀ z (hz : Y.domain z), J z = Y.J z hz)
    (hm : ∀ f : ∀ z, (datum ψ).sections (τ z), Flat (datum ψ) C.K.toSubgroup τ f →
      MeromorphicOn (fun z => (y.Ωw z).val (J z (f z))) y.S)
    (hreg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Y.domain z)
    (hR : SameLeviFamily.IsNormalizedValue C.K.toSubgroup S₀ π L r 0 R₀)
    (hκ : AnalyticAt ℂ κ 0)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      a z * (κ z * (r z (datum χ).toLevi w.pullback)⁻¹) = 1) :
    let Z := FiberValue.reindex (w := ε.residual w) (ρ := y.ρ) (π := τ 0)
      ⟨J 0, y.Ω 0, y.Ωw 0⟩ (hπ 0)
    w.ExceptionalEquation ε (π 0) (w.normalizedOperator (π 0) R₀ (κ 0))
      Z.source (ε.target w (π 0) Z.target) := by
  have e : τ = fun z => ε.toLift.act (π z) := funext hπ
  subst τ
  exact exceptional_on_action ε hε hK H y hs hc he hp hJ hm hreg hR hκ hr

end CompactModel.IntegralFamily
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
