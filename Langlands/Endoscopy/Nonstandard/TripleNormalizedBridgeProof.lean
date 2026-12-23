import Langlands.Endoscopy.Nonstandard.TripleNormalizedBridge
import Langlands.Endoscopy.Nonstandard.TripleIdentificationProof
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # From normalized transfer for compatible kernels to stable sum transfer: proof -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie NNReal
  ENNReal

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field K] [Algebra F K]

section Cartan
open scoped LieKernel.Instances

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- A linear isomorphism between rational Lie centralizers is measurable: it extends
to a linear map of the ambient Lie algebras, which is continuous for the module
topologies. -/
theorem cartanEquiv_measurable {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {x : RationalLie.Space G}
    {y : RationalLie.Space H} (e : LieKernel.Cartan G x ≃ₗ[F] LieKernel.Cartan H y) :
    Measurable e := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((LieKernel.Cartan H y).subtype ∘ₗ e.toLinearMap)
  have : IsModuleTopology F (RationalLie.Space G) := ⟨rfl⟩
  have : IsModuleTopology F (RationalLie.Space H) := ⟨rfl⟩
  have hgc : Continuous g := IsModuleTopology.continuous_of_linearMap g
  have hfun : (fun v : LieKernel.Cartan G x => ((e v : LieKernel.Cartan H y) : RationalLie.Space H)) =
      g ∘ Subtype.val := funext fun v => (LinearMap.congr_fun hg v).symm
  have hm : Measurable fun v : LieKernel.Cartan G x =>
      ((e v : LieKernel.Cartan H y) : RationalLie.Space H) := by
    rw [hfun]
    exact hgc.measurable.comp measurable_subtype_coe
  exact hm.subtype_mk

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- Translations of a rational Lie centralizer are measurable. -/
theorem cartan_measurableConstVAdd (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] (x : RationalLie.Space G) :
    MeasurableConstVAdd (LieKernel.Cartan G x) (LieKernel.Cartan G x) :=
  ⟨fun c => by
    have h0 : Continuous fun z : RationalLie.Space G => c.val + z :=
      continuous_const.add continuous_id
    have h : Measurable fun v : LieKernel.Cartan G x => c.val + v.val :=
      h0.measurable.comp measurable_subtype_coe
    exact h.subtype_mk⟩

end Cartan

attribute [local instance] lieTopology pointTopology pointMeasurable pointBorel lieMeasurable
  quotientMeasurable quotientBorel pointTopGroup

/-- The stable sum is linear in a scalar multiple of the test. -/
theorem StableFamily.sum_smul {A : DiagramPinned F K} {dg : AmbientHaar A}
    {X : ToralPoint A.datum K} (D : StableFamily dg X) (c : ℂ) (f g : LieTest A)
    (hg : g.val = c • f.val) : D.sum g = c * D.sum f := by
  unfold StableFamily.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ActionOrbital.orbitalIntegral
  rw [← integral_const_mul]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h g' =>
    change g.val _ = c * f.val _
    rw [hg]
    rfl

/-- A rational Lie centralizer is locally compact. -/
theorem centralizerLie_locallyCompactSpace (A : DiagramPinned F K) (Y : A.lie) :
    LocallyCompactSpace (centralizerLie A Y) := by
  have : IsAffine A.group.X.left := isAffine_of_isAffineHom A.group.X.hom
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F A.lie := ⟨rfl⟩
  have : ContinuousAdd A.lie := IsModuleTopology.toContinuousAdd F _
  let c := Lie.coordinateEquiv (Lie.finiteCoordinates A.group) F
  let e : A.lie ≃ₜ (Fin _ → F) :=
    { c.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap c.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap c.symm.toLinearMap }
  have : T2Space A.lie := e.isEmbedding.t2Space
  have : T1Space A.lie := T2Space.t1Space
  have : LocallyCompactSpace A.lie := e.isOpenEmbedding.locallyCompactSpace
  let L := LieModule.toEnd F A.lie A.lie Y
  have hL : Continuous L := IsModuleTopology.continuous_of_linearMap L
  have hC : IsClosed (centralizerLie A Y : Set A.lie) := by
    have h : (centralizerLie A Y : Set A.lie) = L ⁻¹' {0} := Set.ext fun _ => LinearMap.mem_ker
    rw [h]
    exact isClosed_singleton.preimage hL
  exact hC.isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- Two multiples of one measure that agree with an additive Haar measure on a
locally compact group have the same scalar. -/
theorem nnreal_eq_of_smul_eq {V : Type*} [AddGroup V] [TopologicalSpace V]
    [LocallyCompactSpace V] [MeasurableSpace V] (m n : Measure V) [m.IsAddHaarMeasure]
    {b c : ℝ≥0} (hc : c ≠ 0) (hb : m = b • n) (hc' : m = c • n) : b = c := by
  obtain ⟨S, hS, hS0⟩ := exists_compact_mem_nhds (0 : V)
  have hpos : 0 < m S := Measure.measure_pos_of_mem_nhds m hS0
  have htop : m S < ∞ := hS.measure_lt_top
  have hbS : m S = (b : ℝ≥0∞) * n S := by rw [hb]; rfl
  have hcS : m S = (c : ℝ≥0∞) * n S := by rw [hc']; rfl
  have hn0 : n S ≠ 0 := fun h => by rw [hbS, h, mul_zero] at hpos; exact lt_irrefl _ hpos
  have hnt : n S ≠ ∞ := fun h => by
    rw [hcS, h, ENNReal.mul_top (by exact_mod_cast hc)] at htop
    exact lt_irrefl _ htop
  have h := hbS.symm.trans hcS
  exact_mod_cast (ENNReal.mul_left_inj hn0 hnt).mp h

/-- If a positive multiple of `dV` pushes forward to an additive Haar measure, then
so does `dV`. -/
theorem isAddHaarMeasure_map_of_smul {V W : Type*} [MeasurableSpace V] [AddGroup W]
    [TopologicalSpace W] [MeasurableSpace W] [MeasurableConstVAdd W W] {e : V → W}
    {m₁ dV : Measure V} {m₂ : Measure W} (he : AEMeasurable e dV) (hm₂ : m₂.IsAddHaarMeasure)
    {b : ℝ≥0} (hb : b ≠ 0) (h1 : m₁ = b • dV) (hmap : m₁.map e = m₂) :
    (dV.map e).IsAddHaarMeasure := by
  have h : dV.map e = b⁻¹ • m₂ := by
    rw [← hmap, h1, Measure.map_smul b he, smul_smul, inv_mul_cancel₀ hb, one_smul]
  rw [h]
  exact Measure.IsAddHaarMeasure.nnreal_smul m₂ (inv_ne_zero hb)

/-- Two scalings related by a measurable map of an additive Haar measure have the
same scalar. -/
theorem nnreal_eq_of_map_smul {V W : Type*} [MeasurableSpace V] [AddGroup W]
    [TopologicalSpace W] (hW : LocallyCompactSpace W) [MeasurableSpace W] {e : V → W}
    {m₁ dV : Measure V} {m₂ : Measure W} (he : AEMeasurable e dV) (hm₂ : m₂.IsAddHaarMeasure)
    {b c : ℝ≥0} (hc : c ≠ 0) (h1 : m₁ = b • dV) (hmap : m₁.map e = m₂)
    (h2 : m₂ = c • dV.map e) : b = c := by
  have := hW
  have h3 : m₂ = b • dV.map e := by rw [← hmap, h1, Measure.map_smul b he]
  exact nnreal_eq_of_smul_eq m₂ (dV.map e) hc h3 h2

section Orbit
variable {A : DiagramPinned F K} {ψ : UnitaryAdditiveCharacter F}

/-- The torus measure of an orbit is a positive multiple of the torus measure
chosen by a kernel with the same ambient measure, and the quotient measures
scale inversely. -/
theorem orbitMeasures_scalar (P : LieKernel.Kernel A.group ψ) {dg : AmbientHaar A}
    (hdg : P.dg.val = dg.val) {x : A.lie} (hx : LieKernel.Regular A.group x)
    (m : OrbitMeasures dg x) :
    ∃ b : ℝ≥0, b ≠ 0 ∧ m.dt = b • (P.measures x hx).dh ∧
      b • m.dq = (P.measures x hx).ν := by
  have : IsAffine A.group.X.left := isAffine_of_isAffineHom A.group.X.hom
  have : LocallyCompactSpace (rationalPoints A.group) :=
    rationalPoint_locallyCompactSpace F A.group
  have : SecondCountableTopology (rationalPoints A.group) :=
    rationalPoint_secondCountableTopology F A.group
  have hH : IsClosed (stabilizer (rationalPoints A.group) x : Set (rationalPoints A.group)) :=
    (P.measures x hx).closed
  have : LocallyCompactSpace (stabilizer (rationalPoints A.group) x) :=
    hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (stabilizer (rationalPoints A.group) x) :=
    TopologicalSpace.secondCountableTopology_induced _ _ Subtype.val
  have := m.haar
  have := m.right
  obtain ⟨b, hb, hbm⟩ := exists_eq_smul_of_isMulRightInvariant (P.measures x hx).dh m.dt
  refine ⟨b, hb, hbm, ?_⟩
  have h := IsCompatible.smul_eq_smul hH (P.measures x hx).compat m.quotient (a := 1) (b := b)
    (by rw [one_smul, hdg]) hbm
  rwa [one_smul] at h

/-- The centralizer Lie measure of an orbit is the same multiple of any Haar
measure in exponential correspondence with the torus measure of the kernel. -/
theorem orbitMeasures_lie [CharZero F] (hExp : LieKernel.CartanExponentialExistsStatement.{0})
    {dg : AmbientHaar A} {x : A.lie} (hx : LieKernel.Regular A.group x) (m : OrbitMeasures dg x)
    {dt : Measure (stabilizer (rationalPoints A.group) x)} {b : ℝ≥0} (hb : b ≠ 0)
    (hbm : m.dt = b • dt) {dV : Measure (LieKernel.Cartan A.group x)} (hV : dV.IsAddHaarMeasure)
    (hE : LieKernel.CartanExponential A.group x dV dt) : m.dV = b • dV := by
  have := cartan_measurableConstVAdd A.group x
  have h1 : (b • dV).IsAddHaarMeasure := Measure.IsAddHaarMeasure.nnreal_smul dV hb
  have h2 : LieKernel.CartanExponential A.group x (b • dV) m.dt := by
    rw [hbm]
    exact (hExp A.group x hx).2.2 dV dt hE b
  exact ((hExp A.group x hx).1 m.dt m.haar).unique (y₁ := m.dV) (y₂ := b • dV)
    ⟨m.additive, m.exponential⟩ ⟨h1, h2⟩

end Orbit

section Sums
variable [CharZero F] [CharZero K] [IsAlgClosure F K] {A B : DiagramPinned F K}
  {ψ : UnitaryAdditiveCharacter F}

omit [IsAlgClosure F K] in
/-- At a corresponding regular pair, the plain stable sums of matched measure
families are the normalized sums of compatible kernels up to one common factor,
and the discriminant ratio `r` relates the factors of the two sides. -/
theorem sum_eq_of_normalized (hExp : LieKernel.CartanExponentialExistsStatement.{0})
    {T : LeviTriple A B} {P : LieKernel.Kernel A.group ψ} {Q : LieKernel.Kernel B.group ψ}
    {dg : AmbientHaar A} {dh : AmbientHaar B} (hP : P.dg.val = dg.val)
    (hQ : Q.dg.val = dh.val) (hc : LieKernel.NonstandardCompatible T P Q)
    {X : ToralPoint A.datum K} (hX : ToralRegular X) {r : ℝ} (hr : 0 < r)
    (hδ : ∀ x ∈ stableToralClass A.pin X, ∀ y ∈ stableToralClass B.pin (T.lieMap X),
      0 < lieDiscriminantFactor F x ∧ lieDiscriminantFactor F y = r * lieDiscriminantFactor F x)
    (D : StableFamily dg X) (E : StableFamily dh (T.lieMap X)) (hDE : T.MatchedMeasures D E)
    (hn : 0 < D.n) (hm : 0 < E.n) (f : LieTest A) (h : LieTest B)
    (hfh : ∑ i, P.J (D.point i) ⟨f.val, f.prop⟩ = ∑ j, Q.J (E.point j) ⟨h.val, h.prop⟩) :
    D.sum f = (r : ℂ) * E.sum h := by
  have hreg : ∀ i j, LieKernel.Regular A.group (D.point i) ∧
      LieKernel.Regular B.group (E.point j) := by
    intro i j
    obtain ⟨e, -, -, hx, hy, -⟩ := hc.2.2 X hX _ (D.reps.mem i) _ (E.reps.mem j)
    exact ⟨hx, hy⟩
  let i₀ : Fin D.n := ⟨0, hn⟩
  let j₀ : Fin E.n := ⟨0, hm⟩
  have hxr : ∀ i, LieKernel.Regular A.group (D.point i) := fun i => (hreg i j₀).1
  have hyr : ∀ j, LieKernel.Regular B.group (E.point j) := fun j => (hreg i₀ j).2
  choose b hb hbt hbq using fun i => orbitMeasures_scalar P hP (hxr i) (D.measures i)
  choose b' hb' hbt' hbq' using fun j => orbitMeasures_scalar Q hQ (hyr j) (E.measures j)
  have hbb : ∀ i j, b i = b' j := by
    intro i j
    obtain ⟨e, hid, hdV⟩ := hDE i j
    obtain ⟨e', hid', -, hx, hy, dV, hV, hE1, hE2⟩ :=
      hc.2.2 X hX _ (D.reps.mem i) _ (E.reps.mem j)
    obtain rfl : e = e' := identifiesCentralizersUnique T X hX _ _ e e' hid hid'
    have h1 : (D.measures i).dV = b i • dV :=
      orbitMeasures_lie hExp (hxr i) (D.measures i) (hb i) (hbt i) hV hE1
    have := cartan_measurableConstVAdd B.group (E.point j)
    have he : AEMeasurable e dV := (cartanEquiv_measurable e).aemeasurable
    have hmV := isAddHaarMeasure_map_of_smul (V := LieKernel.Cartan A.group (D.point i))
      (W := LieKernel.Cartan B.group (E.point j)) he (E.measures j).additive (hb i) h1 hdV
    have h2 : (E.measures j).dV = b' j • dV.map e :=
      orbitMeasures_lie hExp hy (E.measures j) (hb' j) (hbt' j) hmV hE2
    exact nnreal_eq_of_map_smul (V := LieKernel.Cartan A.group (D.point i))
      (W := LieKernel.Cartan B.group (E.point j)) (centralizerLie_locallyCompactSpace B _) he
      (E.measures j).additive (hb' j) h1 hdV h2
  have hbi : ∀ i, b i = b i₀ := fun i => (hbb i j₀).trans (hbb i₀ j₀).symm
  have hbj : ∀ j, b' j = b i₀ := fun j => (hbb i₀ j).symm
  have ha : 0 < lieDiscriminantFactor F (D.point i₀) :=
    (hδ _ (D.reps.mem i₀) _ (E.reps.mem j₀)).1
  have hδx : ∀ i, lieDiscriminantFactor F (D.point i) = lieDiscriminantFactor F (D.point i₀) := by
    intro i
    have h1 := (hδ _ (D.reps.mem i) _ (E.reps.mem j₀)).2
    have h2 := (hδ _ (D.reps.mem i₀) _ (E.reps.mem j₀)).2
    exact mul_left_cancel₀ hr.ne' (h1.symm.trans h2)
  have hδy : ∀ j, lieDiscriminantFactor F (E.point j) =
      r * lieDiscriminantFactor F (D.point i₀) :=
    fun j => (hδ _ (D.reps.mem i₀) _ (E.reps.mem j)).2
  set a := lieDiscriminantFactor F (D.point i₀)
  set β := b i₀
  have hJP : ∀ i, P.J (D.point i) ⟨f.val, f.prop⟩ = ((a * β : ℝ) : ℂ) *
      ActionOrbital.orbitalIntegral (rationalPoints A.group) (D.point i) (D.measures i).dq
        f.val := by
    intro i
    rw [LieKernel.Kernel.J, dite_eq_left (hxr i), ← hbq i, hδx i, hbi i]
    simp only [ActionOrbital.orbitalIntegral, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul]
    push_cast
    ring
  have hJQ : ∀ j, Q.J (E.point j) ⟨h.val, h.prop⟩ = ((r * a * β : ℝ) : ℂ) *
      ActionOrbital.orbitalIntegral (rationalPoints B.group) (E.point j) (E.measures j).dq
        h.val := by
    intro j
    rw [LieKernel.Kernel.J, dite_eq_left (hyr j), ← hbq' j, hδy j, hbj j]
    simp only [ActionOrbital.orbitalIntegral, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun i _ => hJP i, Finset.sum_congr rfl fun j _ => hJQ j,
    ← Finset.mul_sum, ← Finset.mul_sum] at hfh
  have hβ : (0 : ℝ) < β := lt_of_le_of_ne β.2 (by exact_mod_cast (hb i₀).symm)
  have hne : ((a * β : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos ha hβ).ne'
  apply mul_left_cancel₀ hne
  unfold StableFamily.sum
  rw [hfh]
  push_cast
  ring

/-- The discriminant ratio of a nonstandard triple, as a named positive constant. -/
theorem exists_discriminant_ratio (hRatio : LieKernel.DiscriminantRatioStatement)
    (T : LeviTriple A B) : ∃ r : ℝ, 0 < r ∧ ∀ X, ToralRegular X →
      ∀ x ∈ stableToralClass A.pin X, ∀ y ∈ stableToralClass B.pin (T.lieMap X),
        0 < lieDiscriminantFactor F x ∧
          lieDiscriminantFactor F y = r * lieDiscriminantFactor F x := by
  obtain ⟨hr, hδ⟩ := hRatio T
  exact ⟨_, hr, fun X hX x hx y hy => (hδ X hX x hx y hy).2⟩

end Sums

/-- Normalized transfer for compatible kernels gives stable sum transfer. -/
theorem tripleNormalizedBridge : TripleNormalizedBridgeStatement := by
  intro hRatio hExp hKer F K _ _ _ _ _ _ _ _ _ A B T dg dh
  obtain ⟨ψ, P, Q, hP, hQ, hc, hT⟩ := hKer T dg dh
  obtain ⟨r, hr, hδ⟩ := exists_discriminant_ratio hRatio T.toLeviTriple
  have key : ∀ (f : LieTest A) (h : LieTest B),
      LieTrace.NormalizedMatches T.toLeviTriple P Q ⟨f.val, f.prop⟩ ⟨h.val, h.prop⟩ →
      ∀ X, ToralRegular X → (stableToralClass A.pin X).Nonempty →
      (stableToralClass B.pin (T.toLeviTriple.lieMap X)).Nonempty →
      ∀ (D : StableFamily dg X) (E : StableFamily dh (T.toLeviTriple.lieMap X)),
        T.toLeviTriple.MatchedMeasures D E → D.sum f = (r : ℂ) * E.sum h := by
    intro f h hfh X hX hA hB D E hDE
    obtain ⟨-, -, hsum⟩ := hfh X hX hA hB
    have hn : 0 < D.n := by
      obtain ⟨x, hx⟩ := hA
      obtain ⟨i, -⟩ := D.reps.covers x hx
      exact i.pos
    have hm : 0 < E.n := by
      obtain ⟨y, hy⟩ := hB
      obtain ⟨j, -⟩ := E.reps.covers y hy
      exact j.pos
    exact sum_eq_of_normalized hExp hP hQ hc hX hr (hδ X hX) D E hDE hn hm f h
      (hsum (LieKernel.ofFamily D) (LieKernel.ofFamily E))
  refine ⟨fun f => ?_, fun h => ?_⟩
  · obtain ⟨h', hh'⟩ := hT.1 ⟨f.val, f.prop⟩
    let hs : SchwartzBruhat B.lie := (r : ℂ) • h'
    refine ⟨⟨hs.val, hs.prop⟩, fun X hX hA hB D E hDE => ?_⟩
    rw [key f ⟨h'.val, h'.prop⟩ hh' X hX hA hB D E hDE]
    exact (E.sum_smul (r : ℂ) ⟨h'.val, h'.prop⟩ ⟨hs.val, hs.prop⟩ rfl).symm
  · obtain ⟨f', hf'⟩ := hT.2 ⟨h.val, h.prop⟩
    let fs : SchwartzBruhat A.lie := (r : ℂ)⁻¹ • f'
    refine ⟨⟨fs.val, fs.prop⟩, fun X hX hA hB D E hDE => ?_⟩
    rw [D.sum_smul (r : ℂ)⁻¹ ⟨f'.val, f'.prop⟩ ⟨fs.val, fs.prop⟩ rfl,
      key ⟨f'.val, f'.prop⟩ h hf' X hX hA hB D E hDE]
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp

end Langlands.Endoscopy.Nonstandard
