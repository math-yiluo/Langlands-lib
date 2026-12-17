import Langlands.Covering.KazhdanPatterson.KPTameLeviTwist
import Langlands.Covering.KazhdanPatterson.KPGeneratedHeckeAction
import Langlands.Representation.Unramified.SpectralSystem

/-! # Imaginary determinant twists of a covering Levi -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (IsUniformizingElement)
open NormalizedTwoCocycle.Extension (inl)
open CompletionPadic GeneralLinearResidual Langlands.BaseChange Filter
open scoped _root_.InnerProductSpace

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
  (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "D" => C.tameSplit v hv
local notation "U" => kpLiftOpenSubgroup σ (C.tameSplit v hv)
local notation "hU" => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
local notation "Pv" => CompletionPadic.padicField v
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property

variable {ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ}
  (hϖ : IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K v).Completion) ϖ)
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local lines in a proper Levi and nonconstant imaginary determinant
twists at fixed weighted sum. The lines need only be given locally. -/
structure CoverBlockTwist (ϖ : Fvˣ) where
  k : ℕ
  hk : 1 < k
  l : Fin k → ℕ
  size : ∑ i, (l i + 1) = r+1
  B : ∀ i, KPDiscreteLeviBlock hζ c (l i)
  hε : ∀ i, (B i).cover.ε = C.ε
  A : ∀ i, (B i).cover.TameLeviLine v hv
  gen : ∀ i, HasKPStandardGenerators Fv (l i) ϖ
  q : ℝ
  hq : 1 < q
  L : E →ₗ[ℝ] IntervalCentreSpace (fun _ : Fin k => 1) (fun i => l i + 1)
  hL : L ≠ 0

namespace CoverBlockTwist

variable {C v hv E} (T : C.CoverBlockTwist v hv E ϖ)

def phases (t : E) : Fin T.k → ℂˣ := intervalPhase _ _ T.q (T.L t)

def blocks (t : E) (i : Fin T.k) : Eigenvalues (T.l i + 1) :=
  Eigenvalues.scale (T.phases t i ^ n) ((T.A i).parameter ϖ)

/-- The union with multiplicity, scaled by the covering power in each block. -/
def spectrum (t : E) : Eigenvalues (r+1) :=
  ⟨(Eigenvalues.finiteSum (T.blocks t)).val, by simp [T.size]⟩

theorem eulerPolynomial (t : E) :
    (T.spectrum t).eulerPolynomial = ∏ i, (T.blocks t i).eulerPolynomial :=
  Eigenvalues.eulerPolynomial_finiteSum (T.blocks t)

theorem interval : IsKPIntervalTwist T.spectrum := by
  let b : ∀ i : Fin T.k, Eigenvalues (1 * (T.l i + 1)) :=
    fun i => ⟨((T.A i).parameter ϖ).val, by simp⟩
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  apply IsKPIntervalTwist.of_blocks (m := fun _ => 1) (d := fun i => T.l i + 1)
    (fun _ => Nat.one_pos) (fun _ => Nat.succ_pos _) (by simpa using T.size) b T.hq
    (smul_ne_zero hn T.hL)
  intro t
  change ∑ i, (T.blocks t i : Multiset ℂˣ) = _
  apply Finset.sum_congr rfl
  intro i _
  have hp : T.phases t i ^ n = intervalPhase _ _ T.q (((n : ℝ) • T.L) t) i := by
    apply Units.ext
    rw [phases, Units.val_pow_eq_pow_val, coe_intervalPhase, coe_intervalPhase, ← Complex.exp_nat_mul]
    change Complex.exp _ = Complex.exp (((-Real.log T.q * ((n : ℝ) * (T.L t).val i) : ℝ) : ℂ) * Complex.I)
    push_cast
    ring_nf
  rw [blocks,hp]
  rfl

local notation "L" => kpLeviShape T.l T.size
local notation "κ" => (fun i : Fin T.k => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0
  (T.B i).cover.hc (T.B i).cover.ρ)
local notation "d" => (fun i : Fin T.k => (T.B i).cover.tameSplit v hv)
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v
local notation "hA" => kpFinitePlace_rootsOfUnity_pow (n := n) v

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A smooth model generates the Hilbert action, and its spherical line
survives in normalized induction of the specified twisted blocks. -/
def Generates (t : E) (π : Representation ℂ G H) : Prop :=
  letI : LocallyCompactSpace (GeneralLinear (r+1) Fv) := LocalFieldTopology.generalLinear_locallyCompactSpace Fv _
  letI : NonarchimedeanGroup (GeneralLinear (r+1) Fv) := LocalFieldTopology.generalLinear_nonarchimedean Fv _
  letI := (D).topology
  letI : LocallyCompactSpace G := (D).locallyCompactSpace
  letI : NonarchimedeanGroup G := (D).nonarchimedeanGroup
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (τ : Representation ℂ G V) (_ : IsAdmissible τ)
    (_ : Module.finrank ℂ (fixedVectors τ (D).lift.range) = 1)
    (x : fixedVectors τ (D).lift.range) (χ : Subgroup.center G →* ℂˣ)
    (_ : ∀ a, χ ⟨inl σ a, (σ).inl_mem_center a⟩ = (εv).val a)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle L κ Hv c) σ (MonoidHom.id _)
      ((L).leviEmbedding Fv)) (ω : Subgroup.center G →* ℂˣ)
    (Y : GenuineSmoothRep.{0,0,0} (leviPreimageCoefficientInclusion L σ) εv)
    (j : τ.IntertwiningMap (((kpNormalizedInduction σ D hn εv L).obj Y).obj.representation)),
    j x.val ≠ 0 ∧ (∀ a : Subgroup.center G, ∀ y, τ a.val y = (χ a : ℂ) • y) ∧
    IsKPGeneratedBy π τ ∧
    IsGenuineMetaplecticTensorProduct L n σ hn D εv κ Hv c m hA d (lt_trans Nat.zero_lt_one T.hk)
      (fun i => ((T.A i).twist hϖ (T.phases t i)).asGenuine (T.hε i)) ω Y

variable {T hϖ}

/-- On a generated unitary model the actual standard test acts on all
fixed vectors by the scalar of the twisted union. -/
theorem Generates.scalar [CompleteSpace H] (h1 : KPMezoAssumptionOne n (r+1) c)
    (e : FiniteCompletion K v ≃+* Fv) (he : Continuous e ∧ Continuous e.symm)
    {t : E} {π : Representation ℂ G H} (h : T.Generates hϖ t π)
    (hπ : ∀ g y z, ⟪π g y, π g z⟫_ℂ = ⟪y,z⟫_ℂ) :
    letI := (D).topology
    letI := (D).isTopologicalGroup
    letI := (D).t2Space
    letI : MeasurableSpace G := borel _
    letI : BorelSpace G := ⟨rfl⟩
    ∀ (μ : Measure G) [μ.IsHaarMeasure], (∀ y, Continuous fun g => π g y) →
      ∀ j : Fin (r+2), HasKPCornerScalar π (kpCoverStandardTest σ μ U hU ϖ j)
        (standardHeckeScalar Pv (T.spectrum t) j) := by
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro μ hμ hc j
  obtain ⟨V,add,modV,τ,ha,hd,x,χ,hε,m,ω,Y,J,hJ,hχ,hg,hm⟩ := h
  have hi : C.HasInducedLeviLine v hv T.B T.size T.hk T.hε ϖ
      (fun i => (T.A i).twist hϖ (T.phases t i)) (C.tameModelParameter v hv μ ϖ τ ha hd) :=
    ⟨μ,hμ,V,add,modV,τ,ha,hd,x,χ,hε,m,ω,Y,J,hJ,hχ,rfl,hm⟩
  have hp : T.spectrum t = kpCoverStandardParameter σ μ U hU ϖ τ ha hd Pv := by
    apply Eigenvalues.eulerPolynomial_injective
    rw [T.eulerPolynomial]
    exact (hi.twisted_eulerPolynomial hϖ h1 e he T.gen T.A (T.phases t)).symm
  apply hg.scalar hπ hc ha.1
  intro y
  have hz := kpCoverStandardParameter_spec σ μ U hU ϖ τ ha hd Pv j
  rw [hp, hz]
  exact cornerAction_eq_distribution_smul μ τ ha U hU hd _ y

end CoverBlockTwist
end Langlands.KazhdanPatterson.KPTraceCoverData
