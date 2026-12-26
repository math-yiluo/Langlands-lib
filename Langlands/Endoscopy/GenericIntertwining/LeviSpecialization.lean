import Langlands.Endoscopy.GenericIntertwining.LeviScaling

/-! # Specialization from a dense set of same-Levi normalizations -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTable SignedPermutation Induction MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

open Filter InversionProduct Langlands.LocalFactor.CommonClosure
open scoped _root_.Topology

universe u v z

section Specialization

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {D E : Parabolic G} {w : Lift D E}
    {π : ℂ → Representation ℂ D.M V}
    {J R : ∀ z, (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))}

/-- The equation for the unnormalized operator and the rescaling formula
may each be known only at accumulating parameters, at different centers. -/
theorem Lift.LineEvaluations.whittaker_of_frequent_scaling (y : w.LineEvaluations π J R)
    {s : ℂ} (hs : s ∈ y.S) {C r : ℂ → ℂ} (hC : MeromorphicOn C y.S)
    (h : ∀ f : ∀ z, D.sections (π z), Flat D y.K π f → ∃ᶠ z in 𝓝[≠] s,
      C z * (y.Ωw z).val (J z (f z)) = (y.Ω z).val (f z))
    (hn : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : D.sections (π z), J z f = r z • R z f)
    (hp : Tendsto (C * r) (𝓝[≠] (0 : ℂ)) (𝓝 1)) :
    w.WhittakerEquation (π 0) (R 0) (y.Ω 0) (y.Ωw 0) := by
  apply LinearMap.ext
  intro f₀
  obtain ⟨f, hf, rfl⟩ := y.source.lifts f₀
  have ha := y.source.analytic f hf
  have hb := y.mero f hf
  have hg : LocalCoefficientGerm C (fun z => (y.Ω z).val (f z))
      (fun z => (y.Ωw z).val (J z (f z))) s :=
    (((hC.mul hb) s hs).frequently_eq_iff_eventuallyEq (ha.meromorphicOn s hs)).mp (h f hf)
  have h₀ := hg.continueOn y.source.connected hs y.source.zero hC ha.meromorphicOn hb
  have ht : 1 * (y.Ωw 0).val (R 0 (f 0)) = (y.Ω 0).val (f 0) := by
    refine tendsto_nhds_unique_of_frequently_eq (hp.mul (y.regular f hf).continuousWithinAt)
      (ha 0 y.source.zero).continuousAt.continuousWithinAt ?_
    refine (hn.and_eventually h₀).mono ?_
    rintro z ⟨hz, he⟩
    change C z * (y.Ωw z).val (J z (f z)) = (y.Ω z).val (f z) at he
    rw [hz, map_smul, smul_eq_mul, ← mul_assoc] at he
    exact he
  rw [one_mul] at ht
  exact ht

/-- The two Jacquet continuations used in the compact picture. -/
structure Lift.JacquetLine (w : Lift D E) (K : Subgroup G) (π : ℂ → Representation ℂ D.M V) where
  U : Subgroup G
  ρ : U →* ℂˣ
  left : JacquetCell U
  right : JacquetCell U
  ω : Module.Dual ℂ V
  ωw : Module.Dual ℂ V
  Ω : ∀ z, Whittaker.functionals U ρ (D.ind (π z))
  Ωw : ∀ z, Whittaker.functionals U ρ (E.ind (w.act (π z)))
  S : Set ℂ
  B : Set ℂ
  B' : Set ℂ
  source : left.Continues ρ D K π ω Ω S B
  target : right.Continues ρ E K (fun z => w.act (π z)) ωw Ωw S B'

namespace Lift.JacquetLine

variable {K : Subgroup G} (y : w.JacquetLine K π)
    {S₀ : Set (LeviParabolic D.M)} {B : ∀ z, SameLeviFamily D.M (π z)} {κ : ℂ → ℂ}

/-- Analyticity on the target functional follows from a finite flat expansion
of the same-Levi operator. -/
theorem analytic (hw : w.rep ∈ K) (hs : D.toLevi ∈ S₀) (ht : w.pullback ∈ S₀)
    (ha : SameLeviFamily.HolomorphicAt K S₀ π B 0) (hκ : AnalyticAt ℂ κ 0)
    (f : ∀ z, D.sections (π z)) (hf : Flat D K π f) :
    AnalyticAt ℂ (fun z => (y.Ωw z).val (w.normalizedOperator (π z) (B z) (κ z) (f z))) 0 := by
  obtain ⟨n, a, g, h₁, h₂, h₃⟩ := ha D.toLevi hs w.pullback ht f
    (fun z z' x hx => (hf z x hx).trans (hf z' x hx).symm)
  let T (z : ℂ) : w.pullback.toParabolic.sections (π z) →ₗ[ℂ] E.sections (w.act (π z)) :=
    (w.transports_pullback.conjugator.left (π z)).toIntertwiningMap.toLinearMap
  let t (i : Fin n) (z : ℂ) := T z (g i z)
  have ht' (i : Fin n) : Flat E K (fun z => w.act (π z)) (t i) := by
    intro z x hx
    exact h₂ i z 0 _ (K.mul_mem (K.inv_mem hw) hx)
  have hsum : AnalyticAt ℂ (fun z => κ z * ∑ i, a i z * (y.Ωw z).val (t i z)) 0 := by
    refine hκ.mul (Finset.analyticAt_fun_sum _ fun i _ => ?_)
    exact (h₁ i).mul (y.target.analytic (t i) (ht' i) 0 y.target.zero)
  apply hsum.congr
  filter_upwards [h₃] with z hz
  change _ = (y.Ωw z).val (κ z • T z (B z D.toLevi w.pullback (f z)))
  rw [hz, map_smul, smul_eq_mul]
  simp only [map_sum, map_smul, smul_eq_mul, t]

/-- The finite expansion supplies continuity at the normalized value. -/
def evaluations (hw : w.rep ∈ K) (hs : D.toLevi ∈ S₀) (ht : w.pullback ∈ S₀)
    (ha : SameLeviFamily.HolomorphicAt K S₀ π B 0) (hκ : AnalyticAt ℂ κ 0)
    (hm : ∀ f : ∀ z, D.sections (π z), Flat D K π f →
      MeromorphicOn (fun z => (y.Ωw z).val (J z (f z))) y.S) :
    w.LineEvaluations π J (fun z => w.normalizedOperator (π z) (B z) (κ z)) where
  U := y.U
  χ := y.ρ
  K := K
  cell := y.left
  ω := y.ω
  Ω := y.Ω
  Ωw := y.Ωw
  S := y.S
  A := y.B
  source := y.source
  mero := hm
  regular f hf := (y.analytic hw hs ht ha hκ f hf).continuousAt

end Lift.JacquetLine
end Specialization

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

open HarmonicAnalysis Plancherel
set_option maxHeartbeats 500000
set_option maxRecDepth 4096


attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

attribute [local instance] pointCountable pointMeasurable pointBorel

/-- An open subset dense in a neighborhood of zero supplies parameters
accumulating at zero, whether or not it contains zero. -/
theorem frequent_open {U O : Set ℂ} (hu : U ∈ 𝓝 (0 : ℂ)) (ho : IsOpen O)
    (hd : U ⊆ closure O) : ∃ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ O := by
  by_cases h : (0 : ℂ) ∈ O
  · exact ((ho.eventually_mem h).filter_mono nhdsWithin_le_nhds).frequently
  have hh : (0 : ℂ) ∈ closure O := hd (mem_of_mem_nhds hu)
  rw [nhdsWithin, frequently_inf_principal]
  exact (mem_closure_iff_frequently.mp hh).mono fun z hz =>
    ⟨show z ≠ 0 from fun e => h (e ▸ hz), hz⟩

set_option maxHeartbeats 2000000

attribute [local instance] fieldTopology fieldValuative fieldLocal fieldMeasurable fieldBorel

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
variable {G : GroupScheme (Spec (CommRingCat.of E.field))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of E.field))} {i : S.toGrp ⟶ G}
    {χ ξ : (Gm (Spec (CommRingCat.of E.field))).toGrp ⟶ G}
    {K : OpenSubgroup (RationalPoint E.field G.X)} {m : ℕ}
    {w : Lift (datum χ) (datum ξ)} {V : Type z} [AddCommGroup V] [Module ℂ V]
    {σ : SignedPermutation m}

open PairAssembly

variable {x : PairAssembly.{u,v} F E m} {d : Direction m}
    {l : List (Root m)} {A : ArthurLine (InversionField F E)}
    {g : Root m → List ShahidiGrade} {s : ℂ}
    {π : ℂ → Representation ℂ (datum χ).M V}
    {J R : ∀ z, ((datum χ).ind (π z)).IntertwiningMap ((datum ξ).ind (w.act (π z)))}

variable {C : CompactModel i}
/-- The scalar comparison is needed only at points accumulating at zero. -/
theorem RegularValues.whittaker_frequent (hA : A.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : w.LineEvaluations π J R) (hs : s ∈ y.S) (hg : x.MatchesGrades d l g s)
    (hr : RegularValues C x d σ g y s)
    (hn : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : (datum χ).sections (π z), R z f = (A.scalar x.lam z)⁻¹ • J z f) :
    w.WhittakerEquation (π 0) (R 0) (y.Ω 0) (y.Ωw 0) := by
  refine y.whittaker_of_frequent_scaling hs (C := fun z => (x.factors.table.coefficients d l z).prod)
    (r := x.factors.table.normalizer d l)
    ?_ ?_ ?_ (x.factors.table.limit d h.stable hl he)
  · rw [← x.factors.table.coefficient_eq]
    exact (x.factors.table.product d l).coefficient_meromorphic y.S
  · intro f _
    exact (hr.coefficient hl he y hg).mono fun z hz => hz (f z)
  have red := x.reduction d hA
  refine (hn.and_eventually (red.scalar.and red.scalar_ne)).mono ?_
  rintro z ⟨hz, h₁, h₂⟩ f
  rw [hz, ← h₁, smul_inv_smul₀ h₂]

namespace CompactModel.IntegralFamily.LeviPresentation

variable {T : C.IntegralLift} {X : IntegralFamily T x.μ.val w π}
    {S₀ : Set (LeviParabolic (datum χ).M)} {L : ∀ z, SameLeviFamily (datum χ).M (π z)}
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    {ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1)}
    {r : ℂ → LeviParabolic (datum χ).M → LeviParabolic (datum χ).M → ℂ}
    {R₀ : SameLeviFamily (datum χ).M (π 0)} {κ : ℂ → ℂ}

/-- Specialize an actual same-Levi normalized value using only the dense open
set appearing in its definition. No value of the unnormalized integral at
zero or nonvanishing of its normalizer at zero is required. -/
theorem whittaker (H : X.LeviPresentation S₀ L ν)
    (y : w.JacquetLine C.K.toSubgroup π)
    (hA : A.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (hs : s ∈ y.S) (hg : x.MatchesGrades d l g s)
    (chain : X.ChainAt (fun z j => (x.line d j).shahidi x.lam (g j) (slope d j) z)
      σ y.Ω y.Ωw s)
    (hJ : ∀ z (hz : X.domain z), J z = X.J z hz)
    (hm : ∀ f : ∀ z, (datum χ).sections (π z), Flat (datum χ) C.K.toSubgroup π f →
      MeromorphicOn (fun z => (y.Ωw z).val (J z (f z))) y.S)
    (hreg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), X.domain z)
    (hR : SameLeviFamily.IsNormalizedValue C.K.toSubgroup S₀ π L r 0 R₀)
    (hκ : AnalyticAt ℂ κ 0)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      κ z * (r z (datum χ).toLevi w.pullback)⁻¹ = (A.scalar x.lam z)⁻¹) :
    w.WhittakerEquation (π 0) (w.normalizedOperator (π 0) R₀ (κ 0)) (y.Ω 0) (y.Ωw 0) := by
  obtain ⟨B, ha, hb, U, hu, O, ho, _, hd, hn⟩ := hR
  let e := y.evaluations H.compact H.source H.target ha hκ (J := J) hm
  have ht : w.normalizedOperator (π 0) (B 0) (κ 0) = w.normalizedOperator (π 0) R₀ (κ 0) := by
    unfold Lift.normalizedOperator
    rw [hb _ H.source _ H.target]
  rw [← ht]
  refine RegularValues.whittaker_frequent hA h hl he e hs hg
    (IntegralFamily.ChainAt.regularValues e chain hJ) ?_
  refine ((frequent_open hu ho hd).and_eventually
    (hreg.and ((H.decomposition 0).and hr))).mono ?_
  rintro z ⟨hz, hz', hD, heq⟩ f
  rw [hJ z hz', hD hz', ← heq]
  exact normalized_smul (B z) (L z) _ _ (hn z hz _ H.source _ H.target) f

end CompactModel.IntegralFamily.LeviPresentation
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
