import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetClosure
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetSlice
import Langlands.Global.Factors.CuspidalPairEisensteinOneplaceLaw

/-! # The archimedean open-cell integrand of a combination of cut-off sections

An archimedean section with a finite expansion of its normalized Levi slices in products
of Whittaker functions lifts to a sum of adelic cut-off sections. At finite argument zero
the adelic open-cell integrand agrees pointwise with the archimedean Jacquet integrand.
See the paired Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

universe u

open scoped Classical Matrix.Norms.Operator CategoryTheory.MonObj

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet

open MeasureTheory NumberField AdelicBlockParabolic Automorphic FiniteAdelicGL
  AdelicBlockDeterminantCharacter PrimitiveAdelicHeight AdelicBlockScalarSections
open RankinSelbergGlobal.ArchimedeanWhittakerEvaluation (coefficient coefficient_apply)

local instance jacquetSchemeAffine (F : Type u) [Field F] (n : ℕ) :
    AlgebraicGeometry.IsAffine (RankinSelbergGlobal.Scheme F n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme _ _
local instance jacquetSchemeSmooth (F : Type u) [Field F] (n : ℕ) :
    AlgebraicGeometry.Smooth (RankinSelbergGlobal.Scheme F n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement _ _
local instance jacquetGLAffine (F : Type u) [Field F] (n : ℕ) :
    AlgebraicGeometry.IsAffine
      (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
local instance jacquetGLSmooth (F : Type u) [Field F] (n : ℕ) :
    AlgebraicGeometry.Smooth
      (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

variable {F : Type u} [Field F] [NumberField F]

private local instance (m : ℕ) : AddCommGroup (RationalInvariantFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (ContinuousRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (AutomorphicForms F m) := Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (StableAutomorphicFunctions F m) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

section Points

variable [CompactSpace (AdeleQuotient F)] {n : ℕ}

/-- At a point with finite component `1`, the archimedean Whittaker coefficient is the global
Whittaker function. -/
theorem coefficient_eq_cuspWhittaker (T : CuspidalOperatorRealization F n)
    (ψ : AddChar (Adeles F) ℂ) (hψ : RankinSelbergGlobal.IsStandardAdditiveCharacter F ψ)
    (x : T.Space) {g : AdelicGL F (n + 1)} (hg : AdelicGL.finite F (n + 1) g = 1) :
    (coefficient T ψ hψ 1 x).val (AdelicGL.infinite F (n + 1) g) =
      RankinSelbergGlobal.cuspWhittaker F T ψ x
        ((GeneralLinearGroupPoints.adelicEquiv F (n + 1)).symm g) := by
  rw [coefficient_apply]
  congr 1
  apply (GeneralLinearGroupPoints.adelicEquiv F (n + 1)).injective
  rw [RankinSelbergGlobal.ArchimedeanWhittakerRegularity.adelicEquiv_adelicPoint,
    ContinuousMulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply, ← hg]
  exact AdelicGL.pair_projections F _ g

end Points

section OpenCell

variable {r t : ℕ}

theorem finite_openCellUnipotent_archimedeanMatrix
    (X : Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)) :
    AdelicGL.finite F (r + t + 2) (openCellUnipotent F r t (archimedeanMatrix F r t X)) = 1 := by
  rw [show AdelicGL.finite F (r + t + 2) (openCellUnipotent F r t (archimedeanMatrix F r t X)) =
      GeneralLinear.reindex (Oneplace.blockEquiv r t)
        (Shahidi.intertwiningUnipotent (r + 1) (t + 1) (FiniteAdeles F)
          ((archimedeanMatrix F r t X).map
            (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeles F)))) from
    (Oneplace.map_reindex _ _ _).trans (congrArg _ (Oneplace.map_intertwiningUnipotent _ _ _ _))]
  have h0 : (archimedeanMatrix F r t X).map
      (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeles F)) = 0 := by
    funext i j
    rfl
  rw [h0, Shahidi.intertwiningUnipotent_zero, map_one]

/-- The finite component of `w u'(X, 0)` is `w_f`. -/
theorem finite_openCell (X : Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)) :
    AdelicGL.finite F (r + t + 2)
      (openCellWeyl F r t * openCellUnipotent F r t (archimedeanMatrix F r t X)) =
        cutoffWeyl F r t := by
  rw [map_mul, finite_openCellUnipotent_archimedeanMatrix, mul_one]
  rfl

/-- A matrix with finite component `w_f` is `p k` with `p` an archimedean parabolic element
and `k` compact with finite component `w_f`. -/
theorem exists_openCell_factor (g : AdelicGL F (r + t + 2))
    (hg : AdelicGL.finite F (r + t + 2) g = cutoffWeyl F r t) :
    ∃ (β : Infinite F (blockShape r t)) (k : standardCompact F (r + t + 2)),
      AdelicGL.finite F (r + t + 2) k.val = cutoffWeyl F r t ∧
      (AdelicBlockParabolic.ofInfinite F (blockShape r t) β).val * k.val = g := by
  obtain ⟨b, κ, hbκ, hb, hκ⟩ :=
    exists_infinite_iwasawa F (r + t + 2) (AdelicGL.infinite F (r + t + 2) g)
  let β : Infinite F (blockShape r t) :=
    ⟨b, (blockShape r t).mem_parabolic_of_isUpperTriangular b hb⟩
  have hk : AdelicGL.pair F (r + t + 2) κ (cutoffWeyl F r t) ∈ standardCompact F (r + t + 2) :=
    (mem_standardCompact_iff F (r + t + 2) _).mpr
      ⟨by rw [AdelicGL.infinite_pair]; exact hκ, by rw [AdelicGL.finite_pair]; exact cutoffWeyl_mem⟩
  refine ⟨β, ⟨_, hk⟩, AdelicGL.finite_pair F _ _ _, ?_⟩
  change AdelicGL.pair F (r + t + 2) b 1 * AdelicGL.pair F (r + t + 2) κ (cutoffWeyl F r t) = g
  rw [AdelicGL.pair_mul, one_mul, ← hbκ, ← hg]
  exact AdelicGL.pair_projections F _ g

theorem leviProjection_ofInfinite (β : Infinite F (blockShape r t)) :
    (blockShape r t).leviProjection (Adeles F) (AdelicBlockParabolic.ofInfinite F (blockShape r t) β) =
      AdelicBlockParabolic.leviPair F (blockShape r t)
        ((blockShape r t).leviProjection (InfiniteAdeleRing F) β) 1 := by
  change (blockShape r t).leviProjection (Adeles F) (AdelicBlockParabolic.pair F (blockShape r t) β 1) = _
  rw [leviProjection_pair, map_one]

omit [NumberField F] in
private theorem compactLeviEmbedding_mem (κ : compactLevi F r t) :
    compactLeviEmbedding κ ∈ standardInfiniteCompact F (r + t + 2) :=
  (infiniteLeviCompactInclusion (blockShape r t) F fun i => ⟨κ.val i, κ.property i⟩).property

private theorem leviHalfCharacter_compactLevi (κ : compactLevi F r t) :
    leviHalfCharacter F (blockShape r t)
      (AdelicBlockParabolic.leviPair F (blockShape r t) κ.val 1) = 1 := by
  let m := AdelicBlockParabolic.leviPair F (blockShape r t) κ.val 1
  let p := (blockShape r t).leviInParabolic (Adeles F) m
  have hp : p.val ∈ standardCompact F (r + t + 2) := by
    change (blockShape r t).leviEmbedding (Adeles F) m ∈ _
    rw [show (blockShape r t).leviEmbedding (Adeles F) m =
      AdelicGL.ofInfinite F (r + t + 2) (compactLeviEmbedding κ) from
        leviEmbedding_infiniteOnly (blockShape r t) F κ.val]
    rw [mem_standardCompact_iff, AdelicGL.infinite_ofInfinite, AdelicGL.finite_ofInfinite]
    exact ⟨compactLeviEmbedding_mem κ, (standardIntegral F _).one_mem⟩
  rw [← parabolicHalfCharacter_section F (blockShape r t) m]
  exact parabolicHalfCharacter_eq_one_of_mem_standardCompact (blockShape r t) F p hp

/-- Simultaneous translation of both arguments by inverse compact Levi elements leaves the
normalized slice unchanged. -/
theorem infiniteNormalizedSlice_compactLevi (f : InfiniteAdelicGL F (r + t + 2) → ℂ)
    (κ : compactLevi F r t) (k : InfiniteAdelicGL F (r + t + 2))
    (m : InfiniteLevi F (blockShape r t)) :
    infiniteNormalizedSlice f (compactLeviEmbedding κ * k) (m * κ.val⁻¹) =
      infiniteNormalizedSlice f k m := by
  have hm : AdelicBlockParabolic.leviPair F (blockShape r t) (m * κ.val⁻¹) 1 =
      AdelicBlockParabolic.leviPair F (blockShape r t) m 1 *
        AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1 := by
    funext i
    simp only [AdelicBlockParabolic.leviPair, Pi.mul_apply, Pi.one_apply, AdelicGL.pair_mul, mul_one]
  have hδ := leviHalfCharacter_compactLevi (κ⁻¹ : compactLevi F r t)
  change leviHalfCharacter F (blockShape r t)
    (AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1) = 1 at hδ
  unfold infiniteNormalizedSlice
  rw [hm, map_mul, hδ, mul_one]
  refine congrArg (_ * ·) (congrArg f ?_)
  let j := (blockShape r t).leviEmbedding (InfiniteAdeleRing F)
  change j (m * κ.val⁻¹) * (j κ.val * k) = j m * k
  rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]

/-- The scalar section on an archimedean parabolic–compact product is its normalized Levi
slice multiplied by the positive half modulus. -/
theorem induced_apply_mul {W : Submodule ℂ (InfiniteLevi F (blockShape r t) → ℂ)}
    {f : ArchimedeanGL.SmoothFunctions F (r + t + 2)} (hf : IsInducedSection W f)
    (β : Infinite F (blockShape r t)) (k : InfiniteAdelicGL F (r + t + 2)) :
    f.val (β.val * k) = (parabolicHalfCharacter F (blockShape r t)
        (AdelicBlockParabolic.ofInfinite F (blockShape r t) β) : ℂ) *
      infiniteNormalizedSlice f.val k ((blockShape r t).leviProjection (InfiniteAdeleRing F) β) := by
  let m := (blockShape r t).leviProjection (InfiniteAdeleRing F) β
  let v := (blockShape r t).unipotentPart (InfiniteAdeleRing F) β
  let j := (blockShape r t).leviEmbedding (InfiniteAdeleRing F)
  have hb : v.val.val * j m = β.val :=
    congrArg Subtype.val (((blockShape r t).decomposition (InfiniteAdeleRing F)).left_inv β)
  rw [← hb, mul_assoc, hf.1 v]
  unfold infiniteNormalizedSlice
  change _ = (leviHalfCharacter F (blockShape r t)
    ((blockShape r t).leviProjection (Adeles F)
      (AdelicBlockParabolic.ofInfinite F (blockShape r t) β)) : ℂ) * _
  rw [leviProjection_ofInfinite, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]

private theorem heightPower_ofFinite_compact (s : ℂ) (g : AdelicGL F (r + t + 2))
    (hg : AdelicGL.finite F (r + t + 2) g ∈ standardIntegral F (r + t + 2)) :
    heightPower F r t s g = heightPower F r t s
      (AdelicGL.ofInfinite F (r + t + 2) (AdelicGL.infinite F (r + t + 2) g)) := by
  let gInf := AdelicGL.infinite F (r + t + 2) g
  let gf := AdelicGL.finite F (r + t + 2) g
  have hk : AdelicGL.ofFinite F (r + t + 2) gf ∈ standardCompact F (r + t + 2) := by
    rw [mem_standardCompact_iff, AdelicGL.infinite_ofFinite, AdelicGL.finite_ofFinite]
    exact ⟨(standardInfiniteCompact F _).one_mem, hg⟩
  have h : AdelicGL.ofInfinite F (r + t + 2) gInf * AdelicGL.ofFinite F (r + t + 2) gf = g := by
    rw [AdelicGL.ofInfinite_eq_pair, AdelicGL.ofFinite_eq_pair, AdelicGL.pair_mul, mul_one, one_mul]
    exact AdelicGL.pair_projections F _ g
  exact (congrArg (heightPower F r t s) h.symm).trans (Oneplace.heightPower_mul_compact s _ _ hk)

end OpenCell

section Lift

variable [CompactSpace (AdeleQuotient F)] {r t : ℕ}
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {ψ : AddChar (Adeles F) ℂ}
  {hψ : RankinSelbergGlobal.IsStandardAdditiveCharacter F ψ}

private theorem cutoffDatum_at_weyl
    {J : OpenSubgroup (FiniteAdelicGL F (r + t + 2))}
    {a : InfiniteAdelicGL F (r + t + 2) → ℂ} {x : T.Space} {y : (dualRealization T').Space}
    (hJ : IsCutoffLevel J x y) (k : standardCompact F (r + t + 2))
    (hk : AdelicGL.finite F (r + t + 2) k.val = cutoffWeyl F r t) (m : FullLevi F (blockShape r t)) :
    cutoffDatum J a x y k m = compactDatum a (pairFunction T (dualRealization T') x y) k m := by
  have hrep : IsCutoffRep J (AdelicGL.finite F (r + t + 2) k.val) 1 := by
    refine ⟨(standardIntegral F _).one_mem, ?_⟩
    change (cutoffWeyl F r t)⁻¹ * (1 : FiniteAdelicGL F (r + t + 2))⁻¹ * _ ∈ J
    rw [hk, inv_one, mul_one, inv_mul_cancel]
    exact J.one_mem
  rw [cutoffDatum_eq_of_rep hJ hrep m, show finLeviPart (1 : Finite F (blockShape r t)) = 1
    from map_one _]
  have h₁ : finLevi₁ (1 : FiniteLevi F (blockShape r t)) = 1 := rfl
  have h₂ : finLevi₂ (1 : FiniteLevi F (blockShape r t)) = 1 := rfl
  simp only [h₁, h₂, map_one, Module.End.one_apply]

private theorem compactDatum_pairWhittaker_expand
    (a : InfiniteAdelicGL F (r + t + 2) → ℂ) (ha : Continuous a) {x : T.Space}
    {y : (dualRealization T').Space}
    (E₁ : CompactExpansion T.realization x) (E₂ : CompactExpansion (dualRealization T').realization y)
    (k : standardCompact F (r + t + 2)) (m : FullLevi F (blockShape r t)) :
    compactDatum a (pairWhittaker T (dualRealization T') ψ hψ x y) k m =
      ∑ i, ∑ j, compactCoefficient a E₁ E₂ i j k *
        pairWhittaker T (dualRealization T') ψ hψ (E₁.vec i) (E₂.vec j) m :=
  compactDatum_expand a ha E₁ E₂ _ _ (fun κ m' => pairWhittaker_mul_compact ψ hψ x y E₁ E₂ κ m') k m

private theorem pairWhittaker_eq_infinite (x : T.Space) (y : (dualRealization T').Space)
    (m : FullLevi F (blockShape r t)) :
    pairWhittaker T (dualRealization T') ψ hψ x y m =
      infinitePairWhittaker T T' ψ hψ x y (leviInfinite F (blockShape r t) m) :=
  rfl

private theorem sum_compactDatum_pairWhittaker {I : Type*} [Fintype I]
    {a : I → InfiniteAdelicGL F (r + t + 2) → ℂ} {x : I → T.Space}
    {y : I → (dualRealization T').Space} (ha : ∀ i, Continuous (a i))
    (f : InfiniteAdelicGL F (r + t + 2) → ℂ)
    (hslice : ∀ (k : standardInfiniteCompact F (r + t + 2)) (m : InfiniteLevi F (blockShape r t)),
      infiniteNormalizedSlice f k.val m = ∑ i, a i k.val * infinitePairWhittaker T T' ψ hψ (x i) (y i) m)
    (k : standardCompact F (r + t + 2)) (m : InfiniteLevi F (blockShape r t)) :
    ∑ i, compactDatum (a i) (pairWhittaker T (dualRealization T') ψ hψ (x i) (y i)) k
        (AdelicBlockParabolic.leviPair F (blockShape r t) m 1) =
      infiniteNormalizedSlice f (AdelicGL.infinite F (r + t + 2) k.val) m := by
  letI : MeasurableSpace (compactLevi F r t) := borel _
  let M := AdelicBlockParabolic.leviPair F (blockShape r t) m 1
  let K := AdelicGL.infinite F (r + t + 2) k.val
  let W := fun i => pairWhittaker T (dualRealization T') ψ hψ (x i) (y i)
  let w := fun i (κ : compactLevi F r t) =>
    a i (compactLeviEmbedding κ * K) *
      W i (M * AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1)
  change ∑ i, (∫ κ, w i κ ∂compactLeviHaar F r t) = infiniteNormalizedSlice f K m
  have hIntegrable (i : I) : Integrable (w i) (compactLeviHaar F r t) :=
    integrable_integrand_expand (a i) (ha i) (compactExpansion T.realization (x i))
      (compactExpansion (dualRealization T').realization (y i)) (W i) _
      (fun κ m' => pairWhittaker_mul_compact ψ hψ (x i) (y i) _ _ κ m') k M
  rw [← integral_finsetSum Finset.univ (fun i _ => hIntegrable i)]
  have h (κ : compactLevi F r t) : ∑ i, w i κ = infiniteNormalizedSlice f K m := by
    have hk : K ∈ standardInfiniteCompact F (r + t + 2) :=
      ((mem_standardCompact_iff F _ _).mp k.property).1
    let κk : standardInfiniteCompact F (r + t + 2) :=
      ⟨compactLeviEmbedding κ * K, (standardInfiniteCompact F _).mul_mem (compactLeviEmbedding_mem κ) hk⟩
    rw [← infiniteNormalizedSlice_compactLevi f κ K m]
    change ∑ i, w i κ = infiniteNormalizedSlice f κk.val (m * κ.val⁻¹)
    rw [hslice]
    refine Finset.sum_congr rfl fun i _ => ?_
    let N := M * AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1
    change a i κk.val * pairWhittaker T (dualRealization T') ψ hψ (x i) (y i) N =
      a i κk.val * infinitePairWhittaker T T' ψ hψ (x i) (y i) (m * κ.val⁻¹)
    have hM : leviInfinite F (blockShape r t)
        (M * AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1) = m * κ.val⁻¹ := by
      rw [map_mul, leviInfinite_pair, leviInfinite_pair]
    change leviInfinite F (blockShape r t) N = m * κ.val⁻¹ at hM
    rw [pairWhittaker_eq_infinite, hM]
  simp only [h, integral_const, measureReal_def, compactLeviHaar_univ, ENNReal.toReal_one, one_smul]

private theorem leviWhittaker_cutoff_sum_levi {I : Type*} [Fintype I]
    {J : OpenSubgroup (FiniteAdelicGL F (r + t + 2))}
    {a : I → InfiniteAdelicGL F (r + t + 2) → ℂ} {x : I → T.Space}
    {y : I → (dualRealization T').Space} (hJ : ∀ i, IsCutoffLevel J (x i) (y i))
    (ha : ∀ i, Continuous (a i)) (s : ℂ)
    (k : standardCompact F (r + t + 2))
    (hk : AdelicGL.finite F (r + t + 2) k.val = cutoffWeyl F r t)
    (m : InfiniteLevi F (blockShape r t)) :
    let N := AdelicBlockParabolic.leviPair F (blockShape r t) m 1
    let φ := fun g => ∑ i, (cutoffSection (hJ i) (ha i)).val g
    leviWhittaker F r t ψ (Oneplace.twisted φ s)
        ((blockShape r t).leviEmbedding (Adeles F) N * k.val) =
      Oneplace.levFactor s N *
        ∑ i, compactDatum (a i) (pairWhittaker T (dualRealization T') ψ hψ (x i) (y i)) k N := by
  intro N φ
  let E₁ := fun i => compactExpansion T.realization (x i)
  let E₂ := fun i => compactExpansion (dualRealization T').realization (y i)
  let D := (i : I) × (Fin (E₁ i).size × Fin (E₂ i).size)
  let c : D → ℂ := fun d => compactCoefficient (a d.1) (E₁ d.1) (E₂ d.1) d.2.1 d.2.2 k
  let ξ₁ : D → T.Space := fun d => (E₁ d.1).vec d.2.1
  let ξ₂ : D → (dualRealization T').Space := fun d => (E₂ d.1).vec d.2.2
  have hslice : Oneplace.IsSliceSum T T' φ k.val Finset.univ c ξ₁ ξ₂ := by
    intro M
    change (leviHalfCharacter F (blockShape r t) M : ℂ)⁻¹ *
        (∑ i, (cutoffSection (hJ i) (ha i)).val
          ((blockShape r t).leviEmbedding (Adeles F) M * k.val)) =
      ∑ d, c d * pairFunction T (dualRealization T') (ξ₁ d) (ξ₂ d) M
    rw [Finset.mul_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    change normalizedSlice F (blockShape r t) (cutoffSection (hJ i) (ha i)).val k M =
      ∑ j : Fin (E₁ i).size × Fin (E₂ i).size,
        c ⟨i, j⟩ * pairFunction T (dualRealization T') (ξ₁ ⟨i, j⟩) (ξ₂ ⟨i, j⟩) M
    rw [normalizedSlice_cutoffSection, cutoffDatum_at_weyl (hJ i) k hk,
      Fintype.sum_prod_type]
    exact compactDatum_expand (a i) (ha i) (E₁ i) (E₂ i) _ _
      (fun κ M' => pairFunction_mul_compact (x i) (y i) (E₁ i) (E₂ i) κ M') k M
  have h₁ : AdelicGL.finite F (r + 1) (Oneplace.leviFst N) = 1 :=
    AdelicGL.finite_pair F _ _ _
  have h₂ : AdelicGL.finite F (t + 1) (Oneplace.leviSnd N) = 1 :=
    AdelicGL.finite_pair F _ _ _
  rw [Oneplace.leviWhittaker_levi_mul ψ hψ s k.property hslice]
  refine congrArg (Oneplace.levFactor s N * ·) ?_
  have hw (d : D) : pairWhittaker T (dualRealization T') ψ hψ (ξ₁ d) (ξ₂ d) N =
      RankinSelbergGlobal.cuspWhittaker F T ψ (ξ₁ d)
          ((GeneralLinearGroupPoints.adelicEquiv F (r + 1)).symm (Oneplace.leviFst N)) *
        RankinSelbergGlobal.cuspWhittaker F (dualRealization T') ψ (ξ₂ d)
          ((GeneralLinearGroupPoints.adelicEquiv F (t + 1)).symm (Oneplace.leviSnd N)) :=
    congrArg₂ (· * ·) (coefficient_eq_cuspWhittaker T ψ hψ (ξ₁ d) h₁)
      (coefficient_eq_cuspWhittaker (dualRealization T') ψ hψ (ξ₂ d) h₂)
  simp only [← hw]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j : Fin (E₁ i).size × Fin (E₂ i).size,
        c ⟨i, j⟩ * pairWhittaker T (dualRealization T') ψ hψ (ξ₁ ⟨i, j⟩) (ξ₂ ⟨i, j⟩) N) =
    compactDatum (a i) (pairWhittaker T (dualRealization T') ψ hψ (x i) (y i)) k N
  rw [Fintype.sum_prod_type]
  exact (compactDatum_pairWhittaker_expand (a i) (ha i) (E₁ i) (E₂ i) k N).symm

/-- An adelic sum of cut-off sections has the same open-cell integrand at finite argument
zero as the archimedean section whose normalized slices it lifts. -/
theorem archimedeanOpenCellIntegrand_cutoff_sum {I : Type*} [Fintype I]
    {J : OpenSubgroup (FiniteAdelicGL F (r + t + 2))}
    {a : I → InfiniteAdelicGL F (r + t + 2) → ℂ} {x : I → T.Space}
    {y : I → (dualRealization T').Space} (hJ : ∀ i, IsCutoffLevel J (x i) (y i))
    (ha : ∀ i, Continuous (a i))
    {W : Submodule ℂ (InfiniteLevi F (blockShape r t) → ℂ)}
    {f : ArchimedeanGL.SmoothFunctions F (r + t + 2)} (hf : IsInducedSection W f)
    (hslice : ∀ (k : standardInfiniteCompact F (r + t + 2)) (m : InfiniteLevi F (blockShape r t)),
      infiniteNormalizedSlice f.val k.val m =
        ∑ i, a i k.val * infinitePairWhittaker T T' ψ hψ (x i) (y i) m)
    (hφ : IsSection T T' (fun g => ∑ i, (cutoffSection (hJ i) (ha i)).val g)) (s : ℂ) :
    archimedeanOpenCellIntegrand ψ (fun g => ∑ i, (cutoffSection (hJ i) (ha i)).val g) s =
      jacquetIntegrand ψ f.val s := by
  let φ := fun g => ∑ i, (cutoffSection (hJ i) (ha i)).val g
  funext X
  let v := openCellUnipotent F r t (archimedeanMatrix F r t X)
  let g := openCellWeyl F r t * v
  let gInf := AdelicGL.infinite F (r + t + 2) g
  change leviWhittaker F r t ψ (Oneplace.twisted φ s) g *
      starRingEnd ℂ (ψ (∑ i : Fin (r + t + 1), v.val i.castSucc i.succ)) =
    f.val gInf * heightPower F r t s (AdelicGL.ofInfinite F (r + t + 2) gInf) *
      starRingEnd ℂ (ψ (∑ i : Fin (r + t + 1), v.val i.castSucc i.succ))
  refine congrArg (· * starRingEnd ℂ (ψ (∑ i : Fin (r + t + 1), v.val i.castSucc i.succ))) ?_
  have hg := finite_openCell X
  obtain ⟨β, k, hk, hpk⟩ := exists_openCell_factor g hg
  let p := AdelicBlockParabolic.ofInfinite F (blockShape r t) β
  let m := (blockShape r t).leviProjection (InfiniteAdeleRing F) β
  let N := AdelicBlockParabolic.leviPair F (blockShape r t) m 1
  let K := AdelicGL.infinite F (r + t + 2) k.val
  have hN : (blockShape r t).leviProjection (Adeles F) p = N := leviProjection_ofInfinite β
  have hWh := Oneplace.leviWhittaker_levi_mul_parabolic hφ ψ s 1 p k.val
  rw [map_one, one_mul, one_mul, hN, hpk] at hWh
  rw [hWh, leviWhittaker_cutoff_sum_levi (hψ := hψ) hJ ha s k hk m,
    sum_compactDatum_pairWhittaker ha f.val hslice k m]
  have hInf : β.val * K = gInf := by
    have h := congrArg (AdelicGL.infinite F (r + t + 2)) hpk
    rw [map_mul] at h
    change AdelicGL.infinite F (r + t + 2) (AdelicGL.ofInfinite F (r + t + 2) β.val) * K = gInf at h
    rw [AdelicGL.infinite_ofInfinite] at h
    exact h
  have hH : heightPower F r t s g = heightPower F r t s (AdelicGL.ofInfinite F (r + t + 2) gInf) :=
    heightPower_ofFinite_compact s g (hg.symm ▸ cutoffWeyl_mem)
  have hFactor : Oneplace.levFactor s N =
      (parabolicHalfCharacter F (blockShape r t) p : ℂ) * heightPower F r t s g := by
    rw [heightPower_eq s p k.property hpk]
    change Oneplace.levFactor s N =
      Oneplace.levFactor s ((blockShape r t).leviProjection (Adeles F) p)
    rw [hN]
  rw [← hH, ← hInf, induced_apply_mul hf β K, hFactor]
  ac_rfl

end Lift

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet
