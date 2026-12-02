import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakXiBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularizationReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardOrbitDensitySymmetry
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CoefficientRapidDecay

/-! # The common-Levi domination estimate from the spherical and radial bounds -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

local instance dominationModelAffine {q : SemistandardSpectralIndex i}
    {K : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}
    (s : SemistandardLeviCompactTrace q K ν) : IsAffineHom s.model.scheme.X.hom :=
  s.model.reductive.isAffineHom

local instance dominationModelFiniteType {q : SemistandardSpectralIndex i}
    {K : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}
    (s : SemistandardLeviCompactTrace q K ν) : LocallyOfFiniteType s.model.scheme.X.hom := by
  let := s.model.reductive.smooth
  infer_instance

private theorem exists_rpow_bound_of_log_modulus {A B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) (e : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d x : ℝ}, 0 < d → 0 ≤ x → B * x ≤ A - Real.log d →
      d ^ ε ≤ C * (1 + x) ^ (-e) := by
  obtain ⟨C, hC, hCe⟩ := exists_exp_neg_le_rpow (mul_pos hε hB) e
  refine ⟨Real.exp (ε * A) * C, mul_nonneg (Real.exp_nonneg _) hC, ?_⟩
  intro d x hd hx hlog
  have h : Real.log d * ε ≤ ε * A + -(ε * B * x) := by
    have hb := mul_le_mul_of_nonneg_right hlog hε.le
    linarith
  calc
    d ^ ε = Real.exp (Real.log d * ε) := Real.rpow_def_of_pos hd _
    _ ≤ Real.exp (ε * A + -(ε * B * x)) := Real.exp_le_exp.mpr h
    _ = Real.exp (ε * A) * Real.exp (-(ε * B * x)) := Real.exp_add _ _
    _ ≤ Real.exp (ε * A) * (C * (1 + x) ^ (-e)) :=
      mul_le_mul_of_nonneg_left (hCe x hx) (Real.exp_nonneg _)
    _ = (Real.exp (ε * A) * C) * (1 + x) ^ (-e) := (mul_assoc _ _ _).symm

variable {hG : IsConnectedReductive G} {q : SemistandardSpectralIndex i}
  {K : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}

omit [LocallyOfFiniteType G.X.hom] in
private theorem literalXi_mul_right_of_mem (s : SemistandardLeviCompactTrace q K ν)
    (x k : levi q) (hk : (k : rationalPoints G) ∈ K) :
    s.model.literalXi s.isCompact s.iwasawa (x * k) = s.model.literalXi s.isCompact s.iwasawa x := by
  let e := s.model.pointHomeomorph
  have hk' : e.symm k ∈ s.compact := (s.trace _).mpr (show (e (e.symm k) : rationalPoints G) ∈ K by
    rw [e.apply_symm_apply]
    exact hk)
  change rationalXi s.isCompact s.iwasawa (e.symm (x * k)) =
    rationalXi s.isCompact s.iwasawa (e.symm x)
  rw [map_mul]
  simpa only [one_mul] using rationalXi_mul_mul s.compact.isOpen s.isCompact s.iwasawa
    s.compact.one_mem hk' (e.symm x)

section Iwasawa

variable (r : CocharacterPresentation hG q) (K)
  (hFactor : OppositeIwasawaFactorization r K)

local notation "χbar" => Dynamic.inverseCocharacter r.hom
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
private theorem sourceIwasawaParabolicFactor_inv_mul_mem (g : rationalPoints G) :
    (sourceIwasawaParabolicFactor K hFactor g : rationalPoints G)⁻¹ * g ∈ K := by
  let p : rationalPoints G := sourceIwasawaParabolicFactor K hFactor g
  change p⁻¹ * g ∈ K
  obtain ⟨k, hk⟩ := Classical.choose_spec (hFactor g)
  change g = p * (k : rationalPoints G) at hk
  have he : p⁻¹ * g = (k : rationalPoints G) :=
    (congrArg (fun x => p⁻¹ * x) hk).trans (inv_mul_cancel_left p k)
  exact he.symm ▸ k.2

private theorem isLocallyConstant_literalXi_oppositeIwasawaLevi
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (hKv : WeakExpansion.IsSpecialVertexCompact ν hi K)
    (s : SemistandardLeviCompactTrace q K ν) (m : levi q) :
    IsLocallyConstant fun g : rationalPoints G =>
      s.model.literalXi s.isCompact s.iwasawa (m * oppositeIwasawaLevi r K hFactor g) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hopen : IsOpen {y : rationalPoints G | g⁻¹ * y ∈ K} :=
    K.isOpen.preimage (continuous_const.mul continuous_id)
  have hg : g ∈ {y : rationalPoints G | g⁻¹ * y ∈ K} := by
    change g⁻¹ * g ∈ K
    rw [inv_mul_cancel]
    exact K.one_mem
  filter_upwards [hopen.mem_nhds hg] with y hy
  let p := sourceIwasawaParabolicFactor K hFactor
  let c := (p g)⁻¹ * p y
  have hc : (c : rationalPoints G) ∈ K := by
    change (p g : rationalPoints G)⁻¹ * (p y : rationalPoints G) ∈ K
    have he : (p g : rationalPoints G)⁻¹ * (p y : rationalPoints G) =
        ((p g : rationalPoints G)⁻¹ * g) * (g⁻¹ * y) * ((p y : rationalPoints G)⁻¹ * y)⁻¹ := by
      group
    rw [he]
    exact K.mul_mem
      (K.mul_mem (sourceIwasawaParabolicFactor_inv_mul_mem (r := r) (K := K) (hFactor := hFactor) g) hy)
      (K.inv_mem (sourceIwasawaParabolicFactor_inv_mul_mem (r := r) (K := K) (hFactor := hFactor) y))
  have hsplit (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
      (ξ : cocharacterLattice S) (hψ : CommGroupScheme.groupHom ξ ≫ i = ψ)
      (p' : (Dynamic.parabolic ψ).rationalPointSubgroup) (hp' : (p' : rationalPoints G) ∈ K) :
      ((dynamic_isSemidirectDecomposition ψ (Over.mk (𝟙 _))).projection p' : rationalPoints G) ∈ K := by
    subst ψ
    exact specialVertexCompact_parabolic_split hG hi hν hKv ξ p' hp'
  let dec := dynamic_isSemidirectDecomposition χbar (Over.mk (𝟙 (Spec (CommRingCat.of F))))
  let k := Subgroup.inclusion (oppositeDynamicLevi_le_levi r) (dec.projection c)
  have hk : (k : rationalPoints G) ∈ K :=
    hsplit χbar (-r.cocharacter) (groupHom_neg_cocharacter_comp r) c hc
  have hpy : p y = p g * c := (mul_inv_cancel_left (p g) (p y)).symm
  have he : oppositeIwasawaLevi r K hFactor y = oppositeIwasawaLevi r K hFactor g * k := by
    let incl := Subgroup.inclusion (oppositeDynamicLevi_le_levi r)
    change incl (dec.projection (p y)) = incl (dec.projection (p g)) * incl (dec.projection c)
    rw [hpy, map_mul, map_mul]
  rw [he, ← mul_assoc, literalXi_mul_right_of_mem s _ k hk]

private theorem norm_dynamicHalfModulus_oppositeIwasawaLevi (g : rationalPoints G) :
    ‖Jacquet.dynamicHalfModulus χbar
        ⟨(oppositeIwasawaLevi r K hFactor g : rationalPoints G),
          levi_le_oppositeDynamicLevi r (oppositeIwasawaLevi r K hFactor g).2⟩‖ =
      oppositeIwasawaModulus r K hFactor g ^ ((1 : ℝ) / 2) := by
  let z : Jacquet.dynamicLeviPoints χbar :=
    ⟨(oppositeIwasawaLevi r K hFactor g : rationalPoints G),
      levi_le_oppositeDynamicLevi r (oppositeIwasawaLevi r K hFactor g).2⟩
  change ‖Jacquet.dynamicHalfModulus χbar z‖ = _
  have hz : z = (oppositeIwasawaCoordinates r K hFactor g).1 := Subtype.ext rfl
  rw [hz, dynamicHalfModulus_oppositeIwasawa, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]

end Iwasawa

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- The uniform spherical bound and the opposite Iwasawa weight estimate imply domination
of the weak terms, provided the logarithm of the opposite modulus controls the height of the
chosen Levi coordinate. This last comparison is the consequence of Waldspurger II.3.4 used
for the regularization in VI.4.1(ii). -/
theorem commonLeviWeakTermDomination_of_xiBound
    (hXi : CommonLeviWeakTermXiBoundStatement C hindex Q hK hPK ρ hi)
    (hB : OppositeIwasawaLeviWeightIntegrabilityStatement hG ν hK ρ hi)
    (hheight : IsGenericCocharacter i ν → IsClosedSubgroup ρ →
      WeakExpansion.IsSpecialVertexCompact ν hi K →
      ∀ (q : SemistandardSpectralIndex i) (r : CocharacterPresentation hG q)
        (hFactor : OppositeIwasawaFactorization r K),
        ∃ A B : ℝ, 0 < B ∧ ∀ u : radical q,
          B * rationalHeight (F := F) ρ
              (oppositeIwasawaLevi r K hFactor (u : rationalPoints G) : rationalPoints G) ≤
            A - Real.log (oppositeIwasawaModulus r K hFactor (u : rationalPoints G))) :
    CommonLeviWeakTermDominationStatement C hindex Q hK hPK ρ hi := by
  intro hν hρ hKv hsource hHaar hmem τ hτ t q hq hFactor
  let r := C.presentation q
  let s := semistandardLeviCompactTrace hi ν hG hν K hKv q
  let Ξ := s.model.literalXi s.isCompact s.iwasawa
  have hXi0 (x : levi q) : 0 ≤ Ξ x :=
    (rationalXi_pos s.compact.isOpen s.isCompact s.iwasawa (s.model.pointHomeomorph.symm x)).le
  refine ⟨Ξ, hXi0, hXi hν hρ hKv hsource hHaar hmem τ hτ t q hq s, ?_⟩
  intro m ε hε
  obtain ⟨e, he⟩ := hB hν hρ hKv q r s
  obtain ⟨w, hw, hwb⟩ := he m
  obtain ⟨A, B, hB0, hAB⟩ := hheight hν hρ hKv q r hFactor
  let σ := rationalHeight (F := F) ρ
  obtain ⟨D, hD, hbound⟩ := exists_rpow_bound_of_log_modulus (A := A + B * σ m) hB0 hε e
  let z (g : rationalPoints G) : levi q := oppositeIwasawaLevi r K hFactor g
  let δ := oppositeIwasawaModulus r K hFactor
  have hδloc : IsLocallyConstant δ :=
    RationalDynamicSource.isLocallyConstant_iwasawaModulus (Dynamic.inverseCocharacter r.hom)
      K hK hFactor
  have hΞloc : IsLocallyConstant fun g : rationalPoints G => Ξ (m * z g) :=
    isLocallyConstant_literalXi_oppositeIwasawaLevi (r := r) (K := K) (hFactor := hFactor)
      hi hν hKv s m
  have hloc : IsLocallyConstant fun g : rationalPoints G => δ g ^ ((1 : ℝ) / 2 + ε) * Ξ (m * z g) :=
    hδloc.comp₂ hΞloc fun d X => d ^ ((1 : ℝ) / 2 + ε) * X
  refine (hw.const_mul D).mono' (hloc.continuous.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  let x : levi q := m * z u
  have hd : 0 < δ u := oppositeIwasawaModulus_pos r K hFactor u
  have hσ : B * σ x ≤ A + B * σ m - Real.log (δ u) := by
    have hmul := rationalHeight_mul_le ρ (m : rationalPoints G) (z u : rationalPoints G)
    have hp : B * σ x ≤ B * (σ m + σ (z u)) := mul_le_mul_of_nonneg_left hmul hB0.le
    linarith [hAB u]
  have hreg : δ u ^ ε ≤ D * (1 + σ x) ^ (-e) :=
    hbound hd (rationalHeight_nonneg ρ (x : rationalPoints G)) hσ
  let coords := oppositeIwasawaCoordinates r K hFactor (u : rationalPoints G)
  let k := oppositeIwasawaCompact r K hFactor (u : rationalPoints G)
  have hb : δ u ^ ((1 : ℝ) / 2) * Ξ x * (1 + σ x) ^ (-e) ≤ w u := by
    have hb' := hwb u (z u) (coords.2 : rationalPoints G) k coords.2.2
      (oppositeIwasawaCompact_mem r K hFactor u) (oppositeIwasawa_eq r K hFactor u).symm
    rw [norm_dynamicHalfModulus_oppositeIwasawaLevi (r := r) (K := K) (hFactor := hFactor)
      (u : rationalPoints G)] at hb'
    exact hb'
  change ‖δ u ^ ((1 : ℝ) / 2 + ε) * Ξ x‖ ≤ D * w u
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hd.le _) (hXi0 x)), Real.rpow_add hd]
  have hnonneg : 0 ≤ δ u ^ ((1 : ℝ) / 2) * Ξ x :=
    mul_nonneg (Real.rpow_nonneg hd.le _) (hXi0 x)
  calc
    δ u ^ ((1 : ℝ) / 2) * δ u ^ ε * Ξ x = δ u ^ ε * (δ u ^ ((1 : ℝ) / 2) * Ξ x) := by ring
    _ ≤ (D * (1 + σ x) ^ (-e)) * (δ u ^ ((1 : ℝ) / 2) * Ξ x) :=
      mul_le_mul_of_nonneg_right hreg hnonneg
    _ = D * (δ u ^ ((1 : ℝ) / 2) * Ξ x * (1 + σ x) ^ (-e)) := by ring
    _ ≤ D * w u := mul_le_mul_of_nonneg_left hb hD

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
