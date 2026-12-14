import Langlands.Covering.KazhdanPatterson.KPFiniteCharacterDiscrete
import Langlands.Covering.KazhdanPatterson.KPFiniteTraceNorm
import Langlands.Covering.KazhdanPatterson.KPTraceClasses

/-! # A lift from a finite sum of normalized traces -/

namespace Langlands.KazhdanPatterson

open MeasureTheory JacquetLanglands HarmonicAnalysis
open NormalizedTwoCocycle.Extension (projection inl)
open GeneralLinear.Iwasawa (diagonalUnits)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

private theorem unique_integral_weight {I : Type} [Fintype I] (m : I → ℂ)
    (hm : ∀ i, ∃ k : ℕ, m i = k ∧ k ≠ 0) (hn : ∑ i, ‖m i‖ ^ 2 = 1) :
    ∃ i, ∀ a : I → ℂ, ∑ j, m j * a j = a i := by
  classical
  have hl (i : I) : 1 ≤ ‖m i‖ ^ 2 := by
    obtain ⟨k,hk,hk'⟩ := hm i
    rw [hk, Complex.norm_natCast]
    exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk')
  have hcard : Fintype.card I ≤ 1 := by
    have h := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)).trans_eq hn
    simpa using h
  have : Nonempty I := by
    by_contra! h
    simp at hn
  obtain ⟨i⟩ := this
  have := Fintype.card_le_one_iff_subsingleton.mp hcard
  rw [Fintype.sum_subsingleton _ i] at hn
  obtain ⟨k,hk,_⟩ := hm i
  rw [hk, Complex.norm_natCast] at hn
  have hone : (k : ℝ) = 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hk1 : k = 1 := by exact_mod_cast hone
  exact ⟨i, fun a => by rw [Fintype.sum_subsingleton _ i, hk, hk1, Nat.cast_one, one_mul]⟩

/-- For suitably normalized measures a finite unweighted trace comparison
in a common unitary central character produces a square-integrable lift. -/
def KPFiniteTraceLiftStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let Ks : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let Gs : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (Ks s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (Gs s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (r : ℕ), 0 < r →
    let K := Ks r
    let G := Gs r
    letI := (D r).topology
    haveI := (D r).isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := (D r).t2Space
    haveI := (D r).locallyCompactSpace
    haveI := (D r).totallyDisconnectedSpace
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear r F) := borel _
    letI : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
    letI : MeasurableSpace G.Extension := borel _
    letI : BorelSpace G.Extension := ⟨rfl⟩
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center G.Extension)]
      [BorelSpace (Subgroup.center G.Extension)] (μ₀ : Measure Fˣ) [μ₀.IsHaarMeasure]
      (ν : Measure G.Extension) [ν.IsHaarMeasure],
    ∃ (μ : Measure (GeneralLinear r F)) (νZ : Measure (Subgroup.center G.Extension))
      (_ : μ.IsHaarMeasure), νZ.IsHaarMeasure ∧
    ∀ (μZ : Measure Q) [μZ.IsHaarMeasure] {W : Type} [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear r F) W) (hπ : IsSquareIntegrable π), π.IsIrreducible →
    ∀ ω : Fˣ →* ℂˣ, IsOpen (ω.ker : Set Fˣ) → HasScalarCharacter π GeneralLinear.scalar ω →
      (∀ z : rootsOfUnity n F, ω z.val = 1) →
    ∀ {ι : Type} [Fintype ι] (L : ι → KPGenuineSmoothRep.{0,0} G (D r).topology ε)
      (ha : ∀ i, IsAdmissible (L i).obj.representation), (∀ i, (L i).obj.IsIrreducible) →
    ∀ χ : ∀ i, UnitaryCentralCharacter (L i).obj.representation,
    (∀ i j, (χ i).character = (χ j).character) →
    (∀ (f : SchwartzBruhat (GeneralLinear r F)) (ft : SchwartzBruhat G.Extension),
      (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage G n ∧ IsRegularSemisimple (projection G y)) →
      AreKPCentralAverageMatching hn K H c ε μ₀ νZ ω f ft →
      ∑ i, Character.distribution ν (L i).obj.representation (ha i) ft =
        ((LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
          ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)) * Character.distribution μ π hπ.isAdmissible f) →
    ∃ i, (∀ (η : Measure Q) [η.IsHaarMeasure], (L i).obj.IsSquareIntegrableModuloCenter η) ∧
      IsKPCharacterLift hn K H c (D r) ε (L i).obj.representation π

set_option maxHeartbeats 3200000 in
theorem kpFiniteTraceLift : KPFiniteTraceLiftStatement := by
  classical
  intro F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ Ks Gs D ε r hr K G
  let := (D r).topology
  have := (D r).isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := (D r).t2Space
  have := (D r).locallyCompactSpace
  have := (D r).totallyDisconnectedSpace
  intro Q
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  let : MeasurableSpace G.Extension := borel _
  have : BorelSpace G.Extension := ⟨rfl⟩
  intro _ _ _ _ μ₀ _ ν _
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply, hilbertParameter_skew hζ hH x y, inv_inv, inv_mul_cancel]
  have hK (t u : Fin r → Fˣ) : K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u :=
    steinbergKPCocycle_diagonal (hc r) (ψ r) n hn hA H 0 (fun _ => hψ r _) hskew t u
  have hG (t u : Fin r → Fˣ) : G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
    dsimp only [G, Gs, Ks]
    rw [CentralTwoCocycle.pointwiseMul_apply, hK, determinantTwist_apply,
      determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
      zpow_zero, mul_one, torusPairing_apply]
    rfl
  let := Fintype.ofFinite (rootsOfUnity n F)
  obtain ⟨μ, νZ, hμ, hνZ, hall⟩ := kpFiniteTraceCharacter.{0,0} hr hn hζ K H c hH hG (D r) μ₀ ν
  refine ⟨μ, νZ, hμ, hνZ, ?_⟩
  intro μZ _ W _ _ π hπ hi ω ho hact hω ι _ L ha hir χ he hcomp
  let ρ := fun i => (L i).obj.representation
  let d := (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r
  let C := (kpCharacterLiftConstant F r n c : ℂ)⁻¹
  have hd : d ≠ 0 := pow_ne_zero r (Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ hn).ne')
  have hvals := hall ε ω ho π hπ.isAdmissible hi ρ ha Finset.univ (fun _ => 1) (d * C)
    (fun i _ => hir i) (fun f ft hr' hm => by
      simpa only [one_mul] using hcomp f ft hr' hm)
  have hsq : ∀ (η : Measure Q) [η.IsHaarMeasure], ∀ i, (L i).obj.IsSquareIntegrableModuloCenter η := by
    intro η _ i
    refine kpFiniteCharacterDiscrete F n hζ hn hA H hH c hc ψ hψ D ε r hr
      (SmoothRep.of π hπ.isAdmissible.1) hπ.isAdmissible hi hπ ι L ha C hir ?_ η i ⟨χ i⟩
    intro x hx
    obtain ⟨a,b,hv,hb,eq⟩ := hvals x hx
    refine ⟨a,b,fun k => hv k (Finset.mem_univ _),hb,?_⟩
    simp only [one_mul] at eq
    rw [mul_comm _ d, mul_assoc d, mul_assoc d C] at eq
    exact mul_left_cancel₀ hd eq
  obtain ⟨B,q,s,rep,m,_,hm,hne,hfin,hgroup⟩ := kpTraceClasses ρ ha (fun _ => 1)
  have := hfin ⟨Finset.univ, fun i _ => ⟨i, Finset.mem_univ _, ⟨Representation.Equiv.refl _⟩⟩⟩
  let := Fintype.ofFinite s
  have hvalues := hall ε ω ho π hπ.isAdmissible hi (fun b => ρ (rep b)) (fun b => ha (rep b))
    Finset.univ m (d * C) (fun b _ => hir (rep b)) (by
      intro f ft hreg hmatch
      apply HasSum.unique (hasSum_fintype _)
      apply hgroup
      simpa only [one_mul, hcomp f ft hreg hmatch] using
        (hasSum_fintype fun i => Character.distribution ν (L i).obj.representation (ha i) ft))
  have hnorm : ∑ b, ‖m b‖ ^ 2 = 1 := by
    apply kpEllipticComparisonNorm F n hζ hn hA H hH r hr c (hc r) (ψ r) (hψ r) (D r) ε
      μZ π hπ hi ω hact hω (fun b => ρ (rep b)) (fun b => ⟨ha (rep b), hsq μZ (rep b)⟩)
      (fun b => hir (rep b)) (fun b => (L (rep b)).property) hne
      (fun b => χ (rep b)) (fun b c => he (rep b) (rep c)) m
    intro x hx
    obtain ⟨a,b,hv,hb,eq⟩ := hvalues x hx.1
    exact ⟨a,b,fun k => hv k (Finset.mem_univ _),hb,eq⟩
  have hnat (b : s) : ∃ k : ℕ, m b = k ∧ k ≠ 0 := by
    have hv := (hm b).2.2.2.tsum_eq.symm
    rw [tsum_fintype] at hv
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hv
    exact ⟨_,hv,fun hz => (hm b).2.2.1 (by rw [hv,hz,Nat.cast_zero])⟩
  obtain ⟨i,hsingle⟩ := unique_integral_weight m hnat hnorm
  refine ⟨rep i, fun η _ => hsq η (rep i), hir _, (L _).property, hi, ha _, hπ.isAdmissible, ?_⟩
  intro x hx
  obtain ⟨a,b,hv,hb,eq⟩ := hvalues x hx
  refine ⟨a i,b,hv i (Finset.mem_univ _),hb,?_⟩
  rw [hsingle a, mul_comm _ d, mul_assoc d, mul_assoc d C] at eq
  exact mul_left_cancel₀ hd eq

end Langlands.KazhdanPatterson
