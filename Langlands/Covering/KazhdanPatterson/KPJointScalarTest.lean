import Langlands.Covering.KazhdanPatterson.KPJointFiniteTest
import Langlands.Covering.KazhdanPatterson.KPRankTwoScalarProduct

/-! # The scalar identity for joint adelic tests -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Global KTheory BaseChange KPArchRadial GeneralLinear HarmonicAnalysis
open NumberField hiding FinitePlace InfinitePlace
open GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NormalizedTwoCocycle.Extension (projection)
open private finite_scale from Langlands.Covering.KazhdanPatterson.KPRankTwoScalarProduct
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "X" => GeneralLinear 2 K
local notation "Fv" => fun v : FinitePlace K => (HeightOneSpectrum.adicAbv K v).Completion
local notation "L" => fun v : FinitePlace K => GeneralLinear 2 ((Fv) v)
local notation "j" => fun v => WeilHilbertSymbol.kpTraceTwistedEquiv hζ 0 C.hc C.ρ C.hJ C.s C.hs v
local notation "σ" => fun v : FinitePlace K => kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift C.datum)
local notation "R" => kpTraceNormOneEmbedding K 2
local notation "B" => fun v : FinitePlace K => baseChange K ((Fv) v) 2
local notation "scale" => fun v : FinitePlace K =>
  (LocalField.residueNormalizedAbsoluteValue ((Fv) v) (n : (Fv) v) : ℂ)

/-- Smoothness and compact support at each individual finite place in adelic coordinates. -/
def kpJointFiniteSchwartz (C : KPTraceCoverData hζ 2 0)
    (f : ∀ v : FinitePlace K, (L) v → ℂ)
    (u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ) : Prop :=
  letI := C.topology
  ∀ v, (IsLocallyConstant (f v) ∧ HasCompactSupport (f v)) ∧
    IsLocallyConstant (u v) ∧ HasCompactSupport (u v)

theorem kpJointFiniteSchwartz_of_selected (C : KPTraceCoverData hζ 2 0)
    (V : Finset (FinitePlace K))
    (hv : ∀ v : {v // v ∉ V}, (Sum.inl v.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ)))
    (f : ∀ v : V, SchwartzBruhat ((L) v.val)) :
    letI : ∀ v : V, TopologicalSpace (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension :=
      fun v => (D v).topology
    ∀ u : ∀ v : V, SchwartzBruhat (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension,
      kpJointFiniteSchwartz C (kpJointFiniteLinear V (fun v => f v))
        (kpJointFiniteCover C V (fun v => u v)) := by
  let : ∀ v : V, TopologicalSpace (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension :=
    fun v => (D v).topology
  let := C.topology
  intro u v
  by_cases h : v ∈ V
  · rw [kpJointFiniteLinear, dite_eq_left h, kpJointFiniteCover, dite_eq_left h]
    let : TopologicalSpace (kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ).Extension := (D ⟨v,h⟩).topology
    let e := C.traceLocalHomeomorph v (D ⟨v,h⟩)
    exact ⟨⟨(f ⟨v,h⟩).locallyConstant, (f ⟨v,h⟩).hasCompactSupport⟩,
      (u ⟨v,h⟩).locallyConstant.comp_continuous e.continuous,
      (u ⟨v,h⟩).hasCompactSupport.comp_homeomorph e.toHomeomorph⟩
  · rw [kpJointFiniteLinear, dite_eq_right h, kpJointFiniteCover, dite_eq_right h]
    exact ⟨kpTraceLinearTailUnit_test v, C.tameUnit_test v (hv ⟨v,h⟩)⟩

variable {f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ}
  {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}

set_option maxRecDepth 4000 in
theorem kpJointFiniteData.scalarLocal (h : kpJointFiniteData C f u) (hs : kpJointFiniteSchwartz C f u)
    (he : Even n) (a : Kˣ) (v : FinitePlace K) :
    f v ((B) v (scalar a)) = (scale) v * u v (kpRankTwoScalarCoordinate C he a (.inl v)) := by
  let := C.topology
  obtain ⟨D⟩ := C.exists_twistedSplitting v
  let := D.topology
  have : CharZero ((Fv) v) := charZero_of_injective_algebraMap (algebraMap K ((Fv) v)).injective
  let e := C.traceLocalHomeomorph v D
  let b := kpRankTwoScalarCoordinate C he a (.inl v)
  let l : SchwartzBruhat ((L) v) := ⟨f v, (hs v).1.1, (hs v).1.2⟩
  let t : SchwartzBruhat ((σ) v).Extension := ⟨u v ∘ ((j) v).symm,
    (hs v).2.1.comp_continuous e.symm.continuous, (hs v).2.2.comp_homeomorph e.symm.toHomeomorph⟩
  have hval : t (kpFiniteScalarLift ((σ) v) he (Units.map (algebraMap K ((Fv) v)).toMonoidHom a)) = u v b := by
    rw [← kpRankTwoScalarCoordinate_finite C he a v]
    change u v (e.symm (e b)) = _
    rw [e.symm_apply_apply]
  change f v (baseChange K ((Fv) v) 2 (scalar a)) = _
  rw [← show t _ = u v (kpRankTwoScalarCoordinate C he a (.inl v)) from hval,
    baseChange, Matrix.GeneralLinearGroup.map_scalar]
  exact kpFiniteScalarTransfer (kpFinitePlace_natCast_ne_zero v)
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) he D l t (h.1 v)
    (Units.map (algebraMap K ((Fv) v)).toMonoidHom a)

private theorem scalarProduct (V : Finset (FinitePlace K))
    (hv : ∀ v : {v // v ∉ V}, (Sum.inl v.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    {b d : FinitePlace K → ℂ} (hd : Function.HasFiniteMulSupport d)
    (h : ∀ v, b v = (scale) v * d v) :
    (∏ᶠ v, b v) = ((n : ℂ) ^ Module.finrank ℚ K)⁻¹ * ∏ᶠ v, d v := by
  have hm : Function.mulSupport (scale) ⊆ V := by
    intro v hmem
    by_contra hn
    exact hmem (by simp only [kpFinitePlace_residueNormalizedAbsoluteValue_natCast v (hv ⟨v,hn⟩), Complex.ofReal_one])
  rw [finprod_congr h, finprod_mul_distrib (f := (scale)) (V.finite_toSet.subset hm) hd,
    finprod_eq_prod_of_mulSupport_subset _ hm, ← finite_scale V hv, ← Finset.prod_attach V,
    show V.attach = (Finset.univ : Finset V) by ext; simp]

/-- Scalar equality on the quotient tests themselves. -/
theorem kpJointFiniteData.scalar_value (h : kpJointFiniteData C f u) (hs : kpJointFiniteSchwartz C f u)
    (V : Finset (FinitePlace K))
    (hv : ∀ v : {v // v ∉ V}, (Sum.inl v.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (T : ∀ v : I, MatchingOperator v C he) (hc : ∀ v, MatchesCenter (T v))
    {g : (∀ v : I, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ} (hg : IsJointSphericalTest g)
    (a : Kˣ) :
    kpJointCoverTest T g u (q (C.rationalLift ((scalar a : X) ^ n))) =
      kpJointLinearTest g f (R (scalar a)) := by
  obtain ⟨z, hz, heq⟩ := kpRankTwoScalarCoordinate_product C he a
  have hp : kpNumberFieldAdelicProjection C.datum (C.datum.coverMap z) ∈ AdelicGL.determinantNormOne K 2 := by
    rw [hz]
    exact (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ C.s C.hs
      C.hcoeff C.hTor _).symm ▸ (R ((scalar a : X) ^ n)).property
  have hprod : (∏ᶠ v, f v ((B) v (scalar a))) = ((n : ℂ) ^ Module.finrank ℚ K)⁻¹ *
      ∏ᶠ v : FinitePlace K, u v (z (.inl v)) := by
    apply scalarProduct V hv
    · exact ((h.weights T).hasFiniteMulSupport z).fun_comp_of_injective Sum.inl_injective
    · intro v
      rw [heq]
      exact h.scalarLocal hs he a v
  have ha : kpArchAssembly C.datum (fun v => z (.inr v)) = jointStarScalar C he a := by
    apply congrArg (kpArchAssembly C.datum)
    exact funext fun v => heq (.inr v)
  rw [← hz, (h.pair T g).2.1 z hp, Function.comp_apply, ha, jointTransfer_scalar T hc hg,
    kpJointLinearTest]
  change _ = g (fun v => kpAdelicGLEval 2 (.inr v) (AdelicGL.rational K 2 (scalar a))) *
    ∏ᶠ v, f v (kpAdelicGLEval 2 (.inl v) (AdelicGL.rational K 2 (scalar a)))
  simp only [kpAdelicGLEval_rational]
  change _ = g (fun v => baseChange K (placeCompletion K (.inr v)) 2 (scalar a)) *
    ∏ᶠ v, f v ((B) v (scalar a))
  rw [hprod]
  ring

end Langlands.KazhdanPatterson
