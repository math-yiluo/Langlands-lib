import Langlands.Endoscopy.CoTempered.MixedBlockProjection
import Langlands.Correspondence.AssemblyDeterminant
import Langlands.Representation.Classification.SegmentCenterExponent

/-! # Centering the labels of tempered Artin parameters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open Langlands.Correspondence AssemblyDeterminant AssemblyWellDefined
open Langlands.Classification.SegmentCenter PadicField.TopologicalData
universe u t l
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime]

section Local
variable (K : PadicField.{u} p)
local instance centerFieldTopology : TopologicalSpace K.Carrier := K.canonicalTopologicalData.topology
local instance centerMatrixTopology (n : ℕ) : TopologicalSpace (GeneralLinear n K.Carrier) :=
  K.canonicalGeneralLinearTopology n

/-- Central character of a segment formed with its base's canonical scalar character. -/
def segmentScalar (Δ : K.canonicalTopologicalData.Segment.{max u l,u}) : K.Carrierˣ →* ℂˣ :=
  segmentCentralCharacter K Δ Δ.base.scalarCharacter

theorem center_of_scalar (Δ : K.canonicalTopologicalData.Segment.{max u l,u})
    (h : ∀ z, ‖(segmentScalar K Δ z : ℂ)‖ = 1) : HasCenter Δ 0 := by
  let T := K.canonicalTopologicalData
  let z := PadicAbelian.uniformizerUnit T
  let t := T.normalizedAbs z
  let a := ((Δ.length : ℝ) - 1) / 2
  have ht : 0 < t := T.normalizedAbs_pos (Units.ne_zero z)
  have hn := h z
  change ‖(Δ.base.scalarCharacter z : ℂ) ^ Δ.length *
      (T.determinantPowerCharacter Δ.degree a (GeneralLinear.scalar z) : ℂ)‖ = 1 at hn
  rw [norm_mul, norm_pow, T.norm_determinantPowerCharacter_scalar] at hn
  have htq : t = (T.residueCardinality : ℝ)⁻¹ := by
    change T.normalizedAbs T.uniformizer = _
    rw [T.normalizedAbs_uniformizer, zpow_neg_one]
  change (Δ.base.twist (a - 0)).scalarUniformizerNorm = 1
  rw [sub_zero, Δ.base.scalarUniformizerNorm_twist, neg_mul, Real.rpow_neg_eq_inv_rpow, ← htq]
  apply (pow_left_inj₀ (mul_nonneg Δ.base.scalarUniformizerNorm_pos.le (Real.rpow_nonneg ht.le _))
    zero_le_one Δ.length_pos.ne').mp
  rw [mul_pow, one_pow, ← Real.rpow_mul_natCast ht.le]
  rw [show (Δ.base.rank : ℝ) * a * Δ.length = ((Δ.length * Δ.rank : ℕ) : ℝ) * a by
    change _ = ((Δ.length * Δ.base.rank : ℕ) : ℝ) * a
    push_cast
    ring]
  exact hn

theorem center_of_block (c₀ : SupercuspidalMap.{u,t,max u l} K)
    (h₀ : IsSupercuspidalCorrespondence K c₀) (B : LocalWeilRepresentation.{u,t} K)
    (hB : B.IsContinuous ∧ B.IsIrreducible) (m : ℕ)
    (hd : ∀ w, ‖LinearMap.det ((WeilDeligneRepresentation.block (localNormCharacter K).toMonoidHom
      B (m+1)).representation w)‖ = 1) :
    HasCenter (segmentOf K c₀ (irreducibleClassOf K B hB) m) 0 := by
  obtain ⟨e,he,_,hdet,_,_⟩ := h₀.2.2
  let σ := irreducibleClassOf K B hB
  let Δ := segmentOf K c₀ σ m
  obtain ⟨ω,hω⟩ := exists_centralCharacter K c₀ e hdet σ
  have hχ : Δ.base.scalarCharacter = ω :=
    Δ.base.scalarCharacter_eq_of_isRepresentedBy Δ.base.representative
      Δ.base.isRepresentedBy_representative ω (hasScalarCharacter_of_isoClass K c₀ e hdet σ ω hω
      Δ.base.representative Δ.base.isRepresentedBy_representative)
  apply center_of_scalar K Δ
  intro z
  obtain ⟨w,rfl⟩ := AssemblyDeterminant.reciprocityHom_surjective K e z
  rw [segmentScalar,hχ,segmentCentralCharacter_reciprocityHom K c₀ e he σ m ω w,hω,
    irreducibleWeilDeterminant_eq K σ B rfl, FiniteRepresentation.determinantCharacter_apply]
  have hn := hd w
  rw [det_block_apply,rank_eq_of_classOf_eq K σ B rfl] at hn
  exact hn
end Local

variable {F : PadicField.{u} p} {E : Extension F}
    (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))
local notation "K" => E.asPadicField (p := p)

/-- The determinant norm on the common closure determines the center of the label. -/
theorem ArtinBlock.center (X : ArtinBlock.{u,t} F E) (h₀ : IsSupercuspidalCorrespondence K c₀)
    (h : ∀ w, ‖(X.rep.val (w,1)).val.det‖ = 1) : HasCenter (X.seg c₀) 0 := by
  apply center_of_block K c₀ h₀ X.weil X.regular X.m
  intro w
  let D := localWDClass.{u,t} K ⟨X.rank,X.pos⟩ (lClassOf X.model.rep)
  have hD : WeilDeligneRepresentation.classOf X.pair = parameterForget K D :=
    (WeilDeligneRepresentation.classOf_eq_iff _ _).mpr ⟨X.model.pair.symm⟩
  have he := parameterDeterminant_eq K D X.pair hD
  have he' := (localWDClass_determinant.{u,t} K ⟨X.rank,X.pos⟩ (lClassOf X.model.rep)).symm.trans he
  have hu := congrArg (fun f => (f w : ℂ)) he'
  change (X.model.rep.val (w,1)).val.det = LinearMap.det (X.pair.representation w) at hu
  let s := standaloneWeilEquiv F E
  have hh := h (s w⁻¹)
  change ‖((X.model.rep.val (s.symm (s w⁻¹),1))⁻¹).val.transpose.det‖ = 1 at hh
  rw [s.symm_apply_apply,← map_inv,Matrix.det_transpose,Prod.inv_mk,inv_inv,inv_one,hu] at hh
  exact hh

theorem rowLabel_center (h₀ : IsSupercuspidalCorrespondence K c₀) {n : ℕ}
    (A : ARep nonarchimedean (weilSubgroup F E) n) (hn : 0 < n) (hA : TemperedA A) :
    ∀ C ∈ rowLabel c₀ A, HasCenter C 0 := by
  obtain ⟨B⟩ := BlockDecomposition.exists_decomposition.{u,t} (associatedArtinRep A) hn
  have ht : TemperedL (associatedArtinRep A) := by
    have he : lWeil (associatedArtinRep A).val = aWeil A.val :=
      funext fun w => (tempered_eval hA w 1 1).symm
    unfold TemperedL
    rw [he]
    exact A.property.2
  rw [rowLabel,artinLabel_sum c₀ _ (fun i => (B.X i).rep) (fun i => (B.X i).pos) B.trace]
  refine Finset.sum_induction _ (fun M => ∀ C ∈ M, HasCenter C 0) ?_ ?_ ?_
  · intro A B hA hB C hC
    exact (Multiset.mem_add.mp hC).elim (hA C) (hB C)
  · simp
  · intro i _ C hC
    erw [(B.X i).label c₀, Multiset.mem_singleton] at hC
    exact hC.symm ▸ (B.X i).center c₀ h₀ (B.det_norm ht i)

end Langlands.Endoscopy.CoTempered.MixedOperators
