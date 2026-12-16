import Langlands.Covering.KazhdanPatterson.KPLeviDiscreteProduct
import Langlands.Covering.KazhdanPatterson.KPLeviTensorEvaluation
import Langlands.Representation.Compact.CharZeroAverage

/-! # Spherical Levi evaluation at a tame place -/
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
open private tameDiagonal from Langlands.Covering.KazhdanPatterson.KPTameSeriesPair

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
variable {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (v : Global.FinitePlace K)
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
variable (C : KPTraceCoverData hζ (r+1) c)
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "D" => C.tameSplit v hv
local notation "E" => CompletionPadic.padicField v
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property

namespace KPTraceCoverData

section Block

variable {v hv C}

theorem TameLeviLine.level (A : C.TameLeviLine v hv)
    {ϖ : Fvˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ) :
    (A.model hϖ).κ.range = (D).lift.range :=
  range_kpSphericalIntegralLift (C.tameSplit_normalized v hv)

/-- Every functional on the block gives a right level invariant
coefficient with the required central character. -/
theorem TameLeviLine.isKPBlockFunction (A : C.TameLeviLine v hv)
    {ϖ : Fvˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ) (L : Module.Dual ℂ A.space) :
    (A.model hϖ).IsKPBlockFunction (A.coefficient L) := by
  unfold CoverSphericalModel.IsKPBlockFunction
  refine ⟨?_,?_⟩
  · rintro g ⟨u,hu⟩
    rw [TameLeviLine.level A hϖ] at hu
    unfold coefficient
    rw [map_mul,Module.End.mul_apply,show A.τ u A.x = A.x from A.x.property ⟨_,hu⟩]
  · intro z g
    change L (A.τ (z.val * g) A.x) = (A.χ z : ℂ) * L (A.τ g A.x)
    rw [map_mul,Module.End.mul_apply,A.hχ,map_smul,smul_eq_mul]

/-- The normalized invariant functional, obtained by averaging and
using the one-dimensionality of the fixed space. -/
theorem TameLeviLine.exists_levelDual (A : C.TameLeviLine v hv)
    {ϖ : Fvˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ) :
    ∃ L : Module.Dual ℂ A.space, L A.x = 1 ∧
      (∀ w, w ∈ fixedVectors A.τ (A.model hϖ).κ.range → L w • A.x.val = w) ∧
      ∀ (u : (A.model hϖ).κ.range) w, L (A.τ u.val w) = L w := by
  let := (D).topology
  have := (D).isTopologicalGroup
  rw [TameLeviLine.level A hϖ]
  let U := kpLiftOpenSubgroup σ D
  have hU : IsCompact (U : Set G) := isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
  let R := Compact.CharZero.averageMap A.τ A.ha.1 U hU
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ A.hne
  have hid (w) (hw : w ∈ fixedVectors A.τ (D).lift.range) : R w = w :=
    Compact.CharZero.averageMap_id A.τ A.ha.1 U hU w hw
  refine ⟨l.comp R,by rw [LinearMap.comp_apply,hid _ A.x.property,hl],?_,?_⟩
  · intro w hw
    have hx : A.x ≠ 0 := fun h => A.hne (congrArg Subtype.val h)
    obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' A.x hx).mp A.hd ⟨w,hw⟩
    have he : a • A.x.val = w := congrArg Subtype.val ha
    rw [LinearMap.comp_apply,hid _ hw,← he,map_smul,hl,smul_eq_mul,mul_one]
  · intro u w
    exact congrArg l (Compact.CharZero.averageMap_apply_rho A.τ A.ha.1 U hU u w)

end Block

variable {k : ℕ} {m : Fin k → ℕ} (B : ∀ i, KPDiscreteLeviBlock hζ c (m i))
  (d : (Σ i, Fin (m i+1)) ≃ Fin (r+1))

/-- The ambient parameter comes from an admissible spherical line with
a weighted tensor intertwiner to the blocks. -/
def HasLeviTensor {ϖ : Fvˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ)
    (A : ∀ i, (B i).cover.TameLeviLine v hv) (u : Eigenvalues (r+1)) : Prop :=
  letI := (D).topology
  letI : MeasurableSpace G := borel _
  ∃ (μ : Measure G) (_ : μ.IsHaarMeasure) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (τ : Representation ℂ G V) (ha : IsAdmissible τ)
    (hd : Module.finrank ℂ (fixedVectors τ (D).lift.range) = 1)
    (x : fixedVectors τ (D).lift.range) (χ : Subgroup.center G →* ℂˣ)
    (hε : ∀ a, χ ⟨inl σ a, (σ).inl_mem_center a⟩ = (εv).val a)
    (hu : ∀ a : Subgroup.center G, a.val ∈ (D).lift.range → χ a = 1)
    (P : Type) (_ : Group P) (J : KPLeviPresentation G (fun i =>
      (kpFinitePlaceTwistedCocycle hζ v c (B i).cover.hc (B i).cover.ρ).Extension) P),
    let M := kpCoverSphericalModel (C.tameSplit_normalized v hv)
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
      (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
      Hv c (Or.inr rfl) (tameDiagonal C v) hϖ εv χ hε hu
    (∀ a : Subgroup.center G, ∀ y, τ a.val y = (χ a : ℂ) • y) ∧
    u = C.tameModelParameter v hv μ ϖ τ ha hd ∧
    J.Compatible M (fun i => (A i).model hϖ) d ∧
    J.DetectsOutside M (fun i => (A i).model hϖ) ∧
    J.HasTensorMap τ (fun i => (A i).τ) x.val

variable {v hv B C d}

/-- Contract the tensor using the normalized compact averages in the blocks. -/
theorem HasLeviTensor.evaluation
    {ϖ : Fvˣ} {hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ}
    {A : ∀ i, (B i).cover.TameLeviLine v hv} {u : Eigenvalues (r+1)}
    (h : C.HasLeviTensor v hv B d hϖ A u) : C.HasLeviEvaluation v hv B d hϖ A u := by
  let := (D).topology
  let : MeasurableSpace G := borel _
  obtain ⟨μ,hμ,V,add,modV,τ,ha,hd,x,χ,hε,hu,P,gp,J,hχ,hpar,hc,hout,ht⟩ := h
  let M := kpCoverSphericalModel (C.tameSplit_normalized v hv)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
    Hv c (Or.inr rfl) (tameDiagonal C v) hϖ εv χ hε hu
  have he : M.κ.range = (D).lift.range := range_kpSphericalIntegralLift (C.tameSplit_normalized v hv)
  have hx : x.val ∈ fixedVectors τ M.κ.range := by rw [he]; exact x.property
  choose L hL hy hl using fun i => TameLeviLine.exists_levelDual (A i) hϖ
  obtain ⟨Q,hQ,hprod⟩ := ht.isProduct hc hout hχ x.val hx (fun i => (A i).x.val) L hy hl
  exact ⟨μ,hμ,V,add,modV,τ,ha,hd,x,Q,χ,hε,hu,L,hχ,hQ,hL,hpar,
    hc.hasKPLeviProduct hprod (fun i => (A i).isKPBlockFunction hϖ (L i))⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
