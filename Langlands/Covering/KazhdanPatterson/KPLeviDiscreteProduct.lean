import Langlands.Covering.KazhdanPatterson.KPLeviTameBlock
import Langlands.Covering.KazhdanPatterson.KPLeviWordComparison

/-! # Genuine discrete blocks in a proper Levi term -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (IsUniformizingElement)
open NormalizedTwoCocycle.Extension (inl)
open CompletionPadic PadicField.TopologicalData Filter
open private of_padic_data from Langlands.Covering.KazhdanPatterson.KPStandardCosetGeneration
open private tameDiagonal from Langlands.Covering.KazhdanPatterson.KPTameSeriesPair

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]

/-- A discrete block with its own cover and quotient measure. -/
structure KPDiscreteLeviBlock (hζ : (primitiveRoots n K).Nonempty) (c : ℤ) (s : ℕ) where
  cover : KPTraceCoverData hζ (s+1) c
  ν : letI := cover.topology; Measure (KPAutomorphicQuotient cover.datum cover.rationalLift)
  hν : letI := cover.topology; IsKPQuotientRightInvariant cover.datum cover.rationalLift ν
  hfin : letI := cover.topology; IsFiniteMeasure ν
  hne : letI := cover.topology; ν ≠ 0
  X : letI := cover.topology; Submodule ℂ (Lp ℂ 2 ν)
  hX : letI := cover.topology; IsKPDiscreteAutomorphicRepresentation ν hν cover.ε.val X

variable {hζ : (primitiveRoots n K).Nonempty} {r s : ℕ} {c : ℤ}
  (v : Global.FinitePlace K)
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

/-- A single uniformizer suffices for the standard generators in every rank. -/
theorem exists_kpLeviUniformizer (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] :
    ∃ ϖ : Fˣ, IsUniformizingElement (ValuativeRel.valuation F) ϖ ∧ ∀ s, HasKPStandardGenerators F s ϖ := by
  have h := fun s => of_padic_data (CharZeroLocalField.padicField F) (CharZeroLocalField.topologicalData F) s
  exact ⟨_,(h 0).1, fun s => (h s).2⟩

namespace KPDiscreteLeviBlock
variable (B : KPDiscreteLeviBlock hζ c s)
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c B.cover.hc B.cover.ρ).Extension
local notation "D" => B.cover.tameSplit v hv

/-- The local model realizes the given discrete summand. -/
def IsLine (A : B.cover.TameLeviLine v hv) : Prop :=
  letI := B.cover.topology
  B.cover.IsTameLeviLine v hv B.hν B.X A

/-- The block parameter with the same Haar measure as the global tame system. -/
def parameter (ϖ : Fvˣ) : Eigenvalues (s+1) := by
  let := B.cover.topology
  have := B.hfin
  let := (D).topology
  have := (D).isTopologicalGroup
  have := (D).t2Space
  have := (D).locallyCompactSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  exact B.cover.tameParameter v hv B.hν Measure.haar ϖ B.X

theorem eventually_line : ∀ᶠ v : Global.FinitePlace K in cofinite,
    ∃ (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
      (A : B.cover.TameLeviLine v hv), B.IsLine v hv A := by
  let := B.cover.topology
  have := B.hfin
  exact B.cover.eventually_tameLeviLine B.hν B.hX

theorem coefficient (e : FiniteCompletion K v ≃+* Fv) (he : Continuous e ∧ Continuous e.symm)
    {ϖ : Fvˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ)
    (hgen : HasKPStandardGenerators Fv s ϖ) (A : B.cover.TameLeviLine v hv) (hA : B.IsLine v hv A)
    (L : Module.Dual ℂ A.space) (hx : L A.x = 1) :
    (A.model hϖ).HasKPLeviBlockCoefficient (A.coefficient L) (B.parameter v hv ϖ) := by
  let := B.cover.topology
  have := B.hfin
  let := (D).topology
  have := (D).isTopologicalGroup
  have := (D).t2Space
  have := (D).locallyCompactSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  exact A.hasKPLeviBlockCoefficient e he hϖ hgen L hx B.hν Measure.haar hA

theorem genuine (h1 : KPMezoAssumptionOne n (s+1) c) (W : Finset (Global.FinitePlace K))
    (ht : ∀ w : {v // v ∉ W}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n)
    (ϖ : ∀ w : {v // v ∉ W}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ)
    (hϖ : ∀ w : {v // v ∉ W}, IsUniformizingElement (ValuativeRel.valuation
      (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w)) :
    KPGenuineBlockSystem hζ c s W (fun w => B.parameter w.val (ht w) (ϖ w)) := by
  let := B.cover.topology
  refine ⟨h1,B.cover,B.ν,B.hν,B.hfin,B.X,B.hne,B.hX,W,ht,ϖ,hϖ,?_⟩
  exact Eventually.of_forall fun _ _ _ => rfl

end KPDiscreteLeviBlock

variable {k : ℕ} {m : Fin k → ℕ} (B : ∀ i, KPDiscreteLeviBlock hζ c (m i))
  (C : KPTraceCoverData hζ (r+1) c) (d : (Σ i, Fin (m i+1)) ≃ Fin (r+1))
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "D" => C.tameSplit v hv
local notation "E" => CompletionPadic.padicField v
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property

namespace KPTraceCoverData

/-- The ambient parameter is read on a spherical line with an evaluation
factoring through the given block lines. The ambient representation may
be reducible. -/
def HasLeviEvaluation {ϖ : Fvˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ)
    (A : ∀ i, (B i).cover.TameLeviLine v hv) (u : Eigenvalues (r+1)) : Prop :=
  letI := (D).topology
  letI : MeasurableSpace G := borel _
  ∃ (μ : Measure G) (_ : μ.IsHaarMeasure) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (τ : Representation ℂ G V) (ha : IsAdmissible τ)
    (hd : Module.finrank ℂ (fixedVectors τ (D).lift.range) = 1)
    (x : fixedVectors τ (D).lift.range) (P : Module.Dual ℂ V) (χ : Subgroup.center G →* ℂˣ)
    (hε : ∀ a, χ ⟨inl σ a, (σ).inl_mem_center a⟩ = (εv).val a)
    (hu : ∀ a : Subgroup.center G, a.val ∈ (D).lift.range → χ a = 1)
    (L : ∀ i, Module.Dual ℂ (A i).space),
    let M := kpCoverSphericalModel (C.tameSplit_normalized v hv)
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
      (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
      Hv c (Or.inr rfl) (tameDiagonal C v) hϖ εv χ hε hu
    (∀ a : Subgroup.center G, ∀ y, τ a.val y = (χ a : ℂ) • y) ∧
    P x = 1 ∧ (∀ i, L i (A i).x = 1) ∧
    u = C.tameModelParameter v hv μ ϖ τ ha hd ∧
    M.HasKPLeviProduct (fun i => (A i).model hϖ) d (fun g => P (τ g x))
      (fun i => (A i).coefficient (L i))

variable {v hv B C d}

/-- The global block parameters give the local Euler factors at a place
where the induced line has a product evaluation. -/
theorem HasLeviEvaluation.eulerPolynomial (e : FiniteCompletion K v ≃+* Fv)
    (he : Continuous e ∧ Continuous e.symm)
    {ϖ : Fvˣ} {hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ}
    (hgen : ∀ i, HasKPStandardGenerators Fv (m i) ϖ)
    {A : ∀ i, (B i).cover.TameLeviLine v hv} (hA : ∀ i, (B i).IsLine v hv (A i))
    {u : Eigenvalues (r+1)} (h : C.HasLeviEvaluation v hv B d hϖ A u) :
    u.eulerPolynomial = ∏ i, ((B i).parameter v hv ϖ).eulerPolynomial := by
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨μ,_,V,_,_,τ,ha,hd,x,P,χ,hε,hu,L,hχ,hx,hL,rfl,hprod⟩ := h
  have he₁ : @Continuous _ _ (E).canonicalTopologicalData.topology
      (inferInstanceAs (TopologicalSpace Fv)) e := by
    rw [← completion_topology_eq v]
    exact he.1
  have he₂ : @Continuous _ _ (inferInstanceAs (TopologicalSpace Fv))
      (E).canonicalTopologicalData.topology e.symm := by
    rw [← completion_topology_eq v]
    exact he.2
  exact kpCoverStandardParameter_levi_eulerPolynomial hϖ (C.tameSplit_normalized v hv)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
    Hv c (Or.inr rfl) (tameDiagonal C v) E e he₁ he₂ χ hε hu τ hχ x P hx hprod
    (fun i => (B i).coefficient v hv e he hϖ (hgen i) (A i) (hA i) (L i) (hL i)) μ ha hd

end KPTraceCoverData

variable {V : Finset (Global.FinitePlace K)} {C B d} {u : {v // v ∉ V} → Eigenvalues (r+1)}

/-- If the evaluation rule holds for arbitrary local lines of the fixed
discrete blocks, they can be chosen simultaneously at almost all places. -/
theorem KPTraceCoverData.eventually_leviEvaluation
    (h : ∀ᶠ v : Global.FinitePlace K in cofinite, ∀ h : v ∉ V,
      ∀ (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
        {ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ}
        (hϖ : IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K v).Completion) ϖ)
        (A : ∀ i, (B i).cover.TameLeviLine v hv), (∀ i, (B i).IsLine v hv (A i)) →
          C.HasLeviEvaluation v hv B d hϖ A (u ⟨v,h⟩)) :
    ∀ᶠ v : Global.FinitePlace K in cofinite, ∀ h : v ∉ V,
      ∃ (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
        (ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ)
        (hϖ : IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K v).Completion) ϖ)
        (A : ∀ i, (B i).cover.TameLeviLine v hv), (∀ i, (B i).IsLine v hv (A i)) ∧
          (∀ i, HasKPStandardGenerators (HeightOneSpectrum.adicAbv K v).Completion (m i) ϖ) ∧
          C.HasLeviEvaluation v hv B d hϖ A (u ⟨v,h⟩) := by
  have hne : Nonempty (Fin k) := by
    obtain ⟨⟨i,_⟩,_⟩ := d.surjective 0
    exact ⟨i⟩
  have ha := eventually_all.mpr fun i => (B i).eventually_line
  filter_upwards [h,ha] with v h hv hvV
  obtain ⟨ht,_,_⟩ := hv (Classical.choice hne)
  have hl : ∀ i, ∃ A, (B i).IsLine v ht A := by
    intro i
    obtain ⟨_,A,hA⟩ := hv i
    exact ⟨A,hA⟩
  choose A hA using hl
  have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨ϖ,hϖ,hg⟩ := exists_kpLeviUniformizer (HeightOneSpectrum.adicAbv K v).Completion
  exact ⟨ht,ϖ,hϖ,A,hA,fun i => hg (m i),h hvV ht hϖ A hA⟩

/-- A proper product of genuine discrete blocks gives a permitted Levi
parameter. The same finite exceptional set and uniformizers work in all
blocks, even though the cover data and measures need not agree. -/
theorem KPLeviParameter.of_discreteBlocks [CompactSpace (AdeleQuotient K)]
    (h1 : KPMezoAssumptionOne n (r+1) c) (hk : 1 < k)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (h : ∀ᶠ v : Global.FinitePlace K in cofinite, ∀ h : v ∉ V,
      ∃ (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
        (ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ)
        (hϖ : IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K v).Completion) ϖ)
        (A : ∀ i, (B i).cover.TameLeviLine v hv), (∀ i, (B i).IsLine v hv (A i)) ∧
          (∀ i, HasKPStandardGenerators (HeightOneSpectrum.adicAbv K v).Completion (m i) ϖ) ∧
          C.HasLeviEvaluation v hv B d hϖ A (u ⟨v,h⟩)) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) u := by
  classical
  have hf := eventually_cofinite.mp (V.eventually_cofinite_notMem.and h)
  let W := hf.toFinset
  have hloc (w : {v // v ∉ W}) :
      ∃ (ht : (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
        (ϖ : (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
        IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) ϖ ∧
        ∀ h : w.val ∉ V, (u ⟨w.val,h⟩).eulerPolynomial =
          ∏ i, ((B i).parameter w.val ht ϖ).eulerPolynomial := by
    have hp := not_not.mp (fun hn => w.property (hf.mem_toFinset.mpr hn))
    obtain ⟨ht,ϖ,hϖ,A,hA,hg,hp'⟩ := hp.2 hp.1
    exact ⟨ht,ϖ,hϖ,fun _ => hp'.eulerPolynomial (e w.val) (he w.val) hg hA⟩
  choose ht ϖ hϖ hprod using hloc
  refine Or.inr ⟨k,m,fun _ => W,fun i w => (B i).parameter w.val (ht w) (ϖ w),?_,hk,?_⟩
  · intro i
    refine (B i).genuine ?_ W ht ϖ hϖ
    have hle : m i + 1 ≤ r + 1 := by
      simpa using Fintype.card_le_of_injective (fun j : Fin (m i+1) => d ⟨i,j⟩)
        (fun _ _ h => Sigma.mk.inj_iff.mp (d.injective h) |>.2 |> eq_of_heq)
    exact fun j hj hj' => h1 j hj (hj'.trans hle)
  · filter_upwards [W.eventually_cofinite_notMem] with v hw hvV _
    exact hprod ⟨v,hw⟩ hvV

end Langlands.KazhdanPatterson
