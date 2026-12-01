import Langlands.Global.ArthurNormOneTruncationProjectionPairing
import Langlands.Global.AdelicRelativeTruncationLeviSlice
import Langlands.Global.AdelicRelativeTruncationProjectionPairingStatement
import Langlands.Global.ArthurTruncationL2Reduction
import Langlands.Global.AdelicIwasawaLeviSliceAutomorphy
import Langlands.Global.AdelicAdjunctionIwasawaMeasure
import Langlands.Global.AdelicNormOneHaarRightInvariantProof
import Langlands.Global.AdelicSquareIntegrableHeightExpansion
import Langlands.Global.AdelicEisensteinParabolicRangeTransport
import Langlands.Global.ArthurCuspidalRepresentativeBounds
import Langlands.Global.AdelicInducedInnerProductIntegrable
import Langlands.Global.ArthurTruncationFixedPoint
import Langlands.Global.LeftCosetUnfoldingBound
import Langlands.Automorphic.GroupSchemeRationalAutomorphicRealization
import Langlands.Automorphic.GroupSchemeAutomorphicUniformGrowthProof
import Langlands.Automorphic.GroupSchemeAutomorphicLeftTranslation
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.GroupScheme.Rational.SplitComponentProof

/-! # The relative truncation is a projection on the Levi quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces Langlands.Automorphic.GroupSchemeFunctions PositiveRealTorus

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "T" => fam.T
local notation "M" => fam.M J
local notation "P" => fam.P J
local notation "tL" => fam.torus J
local notation "hL" => (fam.isCompatible J).levi.isConnectedReductive
local notation "hiL" => (fam.intrinsicStandardRootData J).1
local notation "hνL" => (fam.intrinsicStandardRootData J).2.1
local notation "AG" => AdelicGroupPoints F G
local notation "AM" => AdelicGroupPoints F M
local notation "jA" => map F M G (fam.l J ≫ fam.p J)
local notation "U[" I "]" =>
  AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU I ≫ fam.p I))
local notation "Γ[" I "]" => parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)

omit [NumberField F] in
local instance : IsAffineHom (M).X.hom := (hL).isAffineHom
omit [NumberField F] in
local instance : Mono (tL).hom.hom.left := (hiL).isSplitSubtorus.mono

/-- The Iwasawa decomposition `G(𝔸) = U_J(𝔸) M_J(𝔸) K`. -/
private theorem exists_radical_levi_compact {K : Subgroup AG}
    (hK : IsIwasawaCompact (fam.p J) K) (g : AG) :
    ∃ (n : U[J]) (m : AM) (k : K), g = n.val * (jA m * k.val) := by
  let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
  let : IsIso (subgroupMultiplication (fam.l J) (fam.iU J)) :=
    fam.isIso_subgroupMultiplication_levi_radical J
  obtain ⟨x, k, hk, hx⟩ := hK.exists_eq g
  let E := ParabolicIwasawaMeasure.coordinates (fam.p J) (fam.iU J) (fam.l J)
    (fam.isUnipotentRadical J)
  have hprod := ParabolicIwasawaMeasure.map_coordinates (fam.p J) (fam.iU J) (fam.l J)
    (fam.isUnipotentRadical J) (E.symm x)
  rw [E.apply_symm_apply] at hprod
  refine ⟨(E.symm x).1, (E.symm x).2, ⟨k, hk⟩, ?_⟩
  rw [← hx]
  rw [show map F P G (fam.p J) x = _ from hprod, mul_assoc]
  change _ * (map F P G (fam.p J) (map F M P (fam.l J) _) * k) = _
  rw [← map_comp_apply_of_hom]

/-- Conjugation by a Levi point preserves the radical points. -/
private theorem levi_conj_mem_radical (v : AM) {n : AG} (hn : n ∈ U[J]) :
    jA v * n * (jA v)⁻¹ ∈ U[J] := by
  have h := conj_mem_adelicPoints_range (fam.p J) (fam.iU J)
    (fam.isUnipotentRadical J).1.isNormal (map F M P (fam.l J) v) hn
  rwa [← map_comp_apply_of_hom] at h

/-- Conjugation by a central Levi point preserves `U_J(𝔸) M_J(F)`. -/
private theorem central_conj_mem {z : AM} (hz : ∀ v : AM, Commute z v) {x : AG}
    (hx : x ∈ Γ[J]) : jA z * x * (jA z)⁻¹ ∈ Γ[J] := by
  have hle : Γ[J] ≤ (Γ[J]).comap (MulAut.conj (jA z)).toMonoidHom := by
    refine sup_le ?_ ?_
    · intro y hy
      exact Subgroup.mem_sup_left (fam.levi_conj_mem_radical J z hy)
    · rintro _ ⟨r, rfl⟩
      change jA z * jA (rational F M r) * (jA z)⁻¹ ∈ Γ[J]
      rw [← map_mul, ← map_inv, ← map_mul, (hz _).eq, mul_inv_cancel_right]
      exact Subgroup.mem_sup_right ⟨r, rfl⟩
  exact hle hx

section Slice

/-- Moving `jA v` past the radical factor of `g = n · jA (z n₁) · k`, for a central `z`. -/
private theorem slice_eq {A : CommGroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ T)
    (hcf : IsCentral (CommGroupScheme.groupHom f ≫ tL)) (a : AdelicGroupPoints F A.toGrp)
    (n : U[J]) (n₁ v : AM) (k : AG) :
    ∃ n' : U[J], jA v * (n.val * (jA (map F A.toGrp M (CommGroupScheme.groupHom f ≫ tL) a * n₁) * k)) =
      n'.val * (jA (v * n₁ * map F A.toGrp M (CommGroupScheme.groupHom f ≫ tL) a) * k) := by
  have hz : Commute (map F A.toGrp M (CommGroupScheme.groupHom f ≫ tL) a) n₁ :=
    commute_of_mem_center (hcf _ a) n₁
  refine ⟨⟨jA v * n.val * (jA v)⁻¹, fam.levi_conj_mem_radical J v n.property⟩, ?_⟩
  change _ = jA v * n.val * (jA v)⁻¹ * _
  rw [hz.eq, map_mul, map_mul, map_mul]
  group

/-- The value along the same slice. -/
private theorem value_slice {A : CommGroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ T)
    (hcf : IsCentral (CommGroupScheme.groupHom f ≫ tL)) (a : AdelicGroupPoints F A.toGrp)
    {ψ : AG → ℂ} (hψ : ∀ b ∈ Γ[J], ∀ x, ψ (b * x) = ψ x)
    (n : U[J]) (n₁ v : AM) (k : AG) :
    ψ (jA v * (n.val * (jA (map F A.toGrp M (CommGroupScheme.groupHom f ≫ tL) a * n₁) * k))) =
      ψ (jA (v * n₁ * map F A.toGrp M (CommGroupScheme.groupHom f ≫ tL) a) * k) := by
  obtain ⟨n', he⟩ := fam.slice_eq J f hcf a n n₁ v k
  rw [he, hψ _ (Subgroup.mem_sup_left n'.property)]

/-- The relative truncation along the outer Levi slice through `g = n · jA (z n₁) · k`, for a
central split point `z`, is the truncation on the Levi of the central translate of the slice. -/
private theorem relativeTruncation_slice (D : RelativeRootReflectionData fam.i)
    {K : Subgroup (AdelicGroupPoints F G)}
    (hK : IsIwasawaCompact (Standard.parabolicHom fam.i fam.ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F fam.i fam.ν ∅))
    {SR : Finset (characterLattice fam.T)} (hSR : (SR : Set (characterLattice fam.T)) = J.val)
    (Tp : V fam.T) (DL : RelativeRootReflectionData tL)
    (hρL : Function.Bijective (restrictToTorus F tL fam.ν ∅))
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ T) (hA : IsSplitTorus A.toGrp)
    (hcf : IsCentral (CommGroupScheme.groupHom f ≫ tL)) (a : AdelicGroupPoints F A.toGrp)
    {φ : AG → ℂ} (hc : Continuous φ)
    (hφ : ∀ b ∈ Γ[J], ∀ x, φ (b * x) = φ x) (n : U[J]) (n₁ v : AM) (k : K) :
    relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp φ
        (jA v * (n.val * (jA (map F A.toGrp M (CommGroupScheme.groupHom f ≫ tL) a * n₁) * k.val))) =
      truncation hL hiL DL (fam.projectedLevi_isIwasawaCompact J hK) hρL Tp
        (fun w => φ (jA (w * map F A.toGrp M (CommGroupScheme.groupHom f ≫ tL) a) * k.val))
        (v * n₁) := by
  obtain ⟨n', he⟩ := fam.slice_eq J f hcf a n n₁ v k.val
  rw [he, fam.relativeTruncation_outerRadical_mul J D hK hρ hSR Tp hc hφ n',
    fam.relativeTruncation_eq_truncation_leviSlice J D hK hρ hSR Tp hc hφ DL hρL _ k]
  exact (truncation_rightTranslate_splitCentral hiL (fam.projectedLevi_isIwasawaCompact J hK) hρL
    hL DL f hA hcf a Tp (fun w => φ (jA w * k.val)) (v * n₁)).symm

end Slice

/-- Right translation by a norm-one point preserves integrals over `M(F) \ M(𝔸)¹` of
left-invariant functions of the chosen representative. -/
private theorem integral_out_mul_right {B : normOneSubgroup F M → ℂ}
    (hB : ∀ b ∈ rationalNormOneSubgroup F M, ∀ w, B (b * w) = B w) (n₁ : normOneSubgroup F M) :
    (Integrable (fun q : NormOneRationalQuotient F M => B (q.out * n₁))
        (normOneRationalQuotientHaarMeasure F M) ↔
      Integrable (fun q : NormOneRationalQuotient F M => B q.out)
        (normOneRationalQuotientHaarMeasure F M)) ∧
    ∫ q, B (q.out * n₁) ∂(normOneRationalQuotientHaarMeasure F M) =
      ∫ q, B q.out ∂(normOneRationalQuotientHaarMeasure F M) := by
  have := normOneHaarRightInvariant F M (hL).smooth (hL).connectedSpace
  let eM := LeftCosetSpace.rightTranslateHomeomorph (rationalNormOneSubgroup F M) n₁
  have hmp : MeasurePreserving eM (normOneRationalQuotientHaarMeasure F M)
      (normOneRationalQuotientHaarMeasure F M) :=
    measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure F M n₁
  have hq : (fun q : NormOneRationalQuotient F M => B (q.out * n₁)) =
      (fun q : NormOneRationalQuotient F M => B q.out) ∘ eM := by
    funext q
    change _ = B (LeftCosetSpace.rightTranslate _ n₁ q).out
    conv_rhs => rw [← LeftCosetSpace.mk_out _ q]
    rw [LeftCosetSpace.rightTranslate_mk, LeftCosetSpace.apply_out_mk _ hB]
  rw [hq]
  exact ⟨hmp.integrable_comp_emb eM.measurableEmbedding,
    hmp.integral_comp eM.measurableEmbedding (fun q : NormOneRationalQuotient F M => B q.out)⟩

set_option maxHeartbeats 1600000 in
/-- **The projection pairing on one standard Levi quotient.** For automorphic forms `φ`, `ψ`
on `U_J(𝔸) M_J(F) \ G(𝔸)` and every `g ∈ G(𝔸)`, the pairings over `M_J(F) \ M_J(𝔸)¹` of
`Λ^{T,J} φ(m g)` against `Λ^{T,J} ψ(m g)` and against `ψ(m g)` converge absolutely and agree,
for `T` sufficiently regular. -/
theorem exists_relativeTruncation_projectionPairing (D : RelativeRootReflectionData fam.i)
    {K : Subgroup AG} (hmax : IsMaximalCompactSubgroup F G K)
    (hK : IsIwasawaCompact (Standard.parabolicHom fam.i fam.ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F fam.i fam.ν ∅))
    {SR : Finset (characterLattice fam.T)} (hSR : (SR : Set (characterLattice fam.T)) = J.val)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
    (hClosed : IsClosedSubgroup rho) :
    ∃ c : ℝ, ∀ Tp : V fam.T, (∀ α ∈ simpleRelativeRoots fam.i fam.ν, c < eval fam.T α Tp) →
    ∀ φ ψ : AG → ℂ,
      IsAutomorphicFunctionOn F G hs (adelicDifferentialCommutator_of_smooth F G hs) Γ[J]
        (K.comap (ofInfinite F G).toMonoidHom) rho φ →
      IsAutomorphicFunctionOn F G hs (adelicDifferentialCommutator_of_smooth F G hs) Γ[J]
        (K.comap (ofInfinite F G).toMonoidHom) rho ψ →
    ∀ g : AG,
      Integrable (fun q : NormOneRationalQuotient F M =>
          relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp φ
              (jA (q.out : normOneSubgroup F M) * g) *
            conj (relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp ψ
              (jA (q.out : normOneSubgroup F M) * g)))
        (normOneRationalQuotientHaarMeasure F M) ∧
      Integrable (fun q : NormOneRationalQuotient F M =>
          relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp φ
              (jA (q.out : normOneSubgroup F M) * g) *
            conj (ψ (jA (q.out : normOneSubgroup F M) * g)))
        (normOneRationalQuotientHaarMeasure F M) ∧
      ∫ q : NormOneRationalQuotient F M,
          relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp φ
              (jA (q.out : normOneSubgroup F M) * g) *
            conj (relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp ψ
              (jA (q.out : normOneSubgroup F M) * g)) ∂(normOneRationalQuotientHaarMeasure F M) =
        ∫ q : NormOneRationalQuotient F M,
          relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp φ
              (jA (q.out : normOneSubgroup F M) * g) *
            conj (ψ (jA (q.out : normOneSubgroup F M) * g))
            ∂(normOneRationalQuotientHaarMeasure F M) := by
  -- the data of the standard Levi
  obtain ⟨DL, -⟩ := relativeRootReflectionExistence F M hL fam.T tL hiL
  have hρL := bijective_restrictToTorus_minimal F M fam.T tL fam.ν hL hiL hνL
  have hKL := fam.projectedLevi_isIwasawaCompact J hK
  have hClosedM : IsClosedSubgroup (rho.restrict (fam.l J ≫ fam.p J)) :=
    ((fam.isCompatible J).levi.isClosedSubgroup.comp
      (fam.isCompatible J).parabolic.isClosedSubgroup).comp hClosed
  obtain ⟨c, hcM⟩ := exists_truncation_projectionPairing hL hiL hνL DL hKL hρL
    (rho.restrict (fam.l J ≫ fam.p J)) (fam.leviSmooth J) hClosedM
  refine ⟨c, fun Tp hTp φ ψ hφ hψ g => ?_⟩
  have hTpM : ∀ α ∈ simpleRelativeRoots tL fam.ν, c < eval fam.T α Tp := by
    intro α hα
    rw [(fam.intrinsicStandardRootData J).2.2.1] at hα
    exact hTp α (J.property hα)
  have hKbot : IsIwasawaCompact (fam.p fam.bot) K :=
    hK.of_range_eq ((Standard.isRepresentedBy_parabolicHom fam.i fam.ν ∅).2.trans
      (fam.isCompatible fam.bot).parabolic_eq.symm)
  -- a split component of the Levi inside the maximal split torus
  obtain ⟨Az, jZ, hsc⟩ := (splitComponentStatement F M hL).1
  have hcs := hsc.isCentralSplitTorus
  have hinj := characterRestrict_injective_of_centralSplitTorusCharacter
    centralSplitTorusCharacter hL hsc
  have := hsc.finiteIndex_range_characterRestrict hL
  obtain ⟨I, hI, ⟨e⟩⟩ := hcs.isSplitSubtorus.1
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨f, hf, -, -⟩ := hcs.exists_commFactor_of_isMaximalSplitTorus hiL
  subst hf
  have hcf : IsCentral (CommGroupScheme.groupHom f ≫ tL) := hcs.2
  -- the Iwasawa decomposition of `g` and the norm-one decomposition of its Levi part
  obtain ⟨n, m₀, k, hg⟩ := fam.exists_radical_levi_compact J (fam.isIwasawaCompact_of_bot hKbot J) g
  let aP := positiveFactor F M Az (CommGroupScheme.groupHom f ≫ tL) hinj I e m₀
  let n₁ := normOneFactor F M Az (CommGroupScheme.groupHom f ≫ tL) hinj I e m₀
  let z := map F Az.toGrp M (CommGroupScheme.groupHom f ≫ tL) aP.val
  have hm₀ : z * (n₁ : AM) = m₀ :=
    positivePointMap_mul_normOneFactor F M Az (CommGroupScheme.groupHom f ≫ tL) hinj I e m₀
  have hzc (w : AM) : Commute z w := commute_of_mem_center (hcf _ aP.val) w
  rw [← hm₀] at hg
  subst hg
  -- pointwise identities along the slice
  have hφT (v : AM) :
      relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp φ
          (jA v * (n.val * (jA (z * n₁) * k.val))) =
        truncation hL hiL DL hKL hρL Tp (fun w => φ (jA (w * z) * k.val)) (v * n₁) :=
    fam.relativeTruncation_slice J D hK hρ hSR Tp DL hρL f ⟨I, hI, ⟨e⟩⟩ hcf aP.val
      hφ.2.1.1 hφ.1 n n₁ v k
  have hψT (v : AM) :
      relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp ψ
          (jA v * (n.val * (jA (z * n₁) * k.val))) =
        truncation hL hiL DL hKL hρL Tp (fun w => ψ (jA (w * z) * k.val)) (v * n₁) :=
    fam.relativeTruncation_slice J D hK hρ hSR Tp DL hρL f ⟨I, hI, ⟨e⟩⟩ hcf aP.val
      hψ.2.1.1 hψ.1 n n₁ v k
  have hψV (v : AM) : ψ (jA v * (n.val * (jA (z * n₁) * k.val))) = ψ (jA (v * n₁ * z) * k.val) :=
    fam.value_slice J f hcf aP.val hψ.1 n n₁ v k.val
  -- automorphy of the central translates
  have hautz {θ : AG → ℂ} (hθ : IsAutomorphicFunctionOn F G hs
      (adelicDifferentialCommutator_of_smooth F G hs) Γ[J]
      (K.comap (ofInfinite F G).toMonoidHom) rho θ) :
      IsAutomorphicFunctionOn F G hs (adelicDifferentialCommutator_of_smooth F G hs) Γ[J]
        (K.comap (ofInfinite F G).toMonoidHom) rho (fun y => θ (jA z * y)) := by
    refine ⟨fun x hx y => ?_, (IsAutomorphicFunctionOn.leftTranslate
      (adelicDifferentialCommutator_of_smooth F G hs) hθ (jA z)).2⟩
    change θ (jA z * (x * y)) = θ (jA z * y)
    rw [← hθ.1 _ (fam.central_conj_mem J hzc hx) (jA z * y)]
    congr 1
    group
  -- the normalized slices agree with the central translates on `M(𝔸)¹`
  have hN (θ : AG → ℂ) (w : AM) (hw : w ∈ normOneSubgroup F M) :
      normalizedLeviValue (fam.p J) (fam.l J) (fun y => θ (jA z * y)) w k.val =
        θ (jA (w * z) * k.val) := by
    dsimp only [normalizedLeviValue]
    rw [InducedInnerProductIntegrable.parameterPower_map_of_mem_normOne _ _ hw, one_mul, ← map_comp_apply_of_hom (p := fam.p J) (fam.l J) w, ← mul_assoc,
      ← map_mul, (hzc w).eq]
  obtain ⟨H, hH, hslφ⟩ := fam.exists_leviCompact_isAutomorphicOn_normalizedLeviValue J hKbot hmax
    hClosed (hautz hφ)
  obtain ⟨H', -, hslψ⟩ := fam.exists_leviCompact_isAutomorphicOn_normalizedLeviValue J hKbot hmax
    hClosed (hautz hψ)
  let Nφ : AM → ℂ := fun m =>
    normalizedLeviValue (fam.p J) (fam.l J) (fun y => φ (jA z * y)) m k.val
  let Nψ : AM → ℂ := fun m =>
    normalizedLeviValue (fam.p J) (fam.l J) (fun y => ψ (jA z * y)) m k.val
  have : IsAffine (M).X.left := isAffine_of_isAffineHom (M).X.hom
  obtain ⟨fφ, hform, hev⟩ := rationalAutomorphicRealization (rho.restrict (fam.l J ≫ fam.p J))
    (fam.leviSmooth J) (adelicDifferentialCommutator_of_smooth F M (fam.leviSmooth J)) H Nφ
    (hslφ k)
  have hgrowth : 0 < N → HasAdelicUniformModerateGrowth F M (rho.restrict (fam.l J ≫ fam.p J))
      (fam.leviSmooth J) (adelicDifferentialCommutator_of_smooth F M (fam.leviSmooth J)) fφ :=
    fun hN0 => adelicAutomorphicUniformGrowth F M H (rho.restrict (fam.l J ≫ fam.p J))
      (fam.leviSmooth J) hL hClosedM hH hN0 fφ hform
  have hψc : Continuous Nψ := (hslψ k).2.1.1
  have hψloc : IsLocallyBoundedInvariant (rationalSubgroup F M) Nψ :=
    ⟨hψc.measurable, fun C hC => hC.exists_bound_of_continuousOn hψc.continuousOn, (hslψ k).1⟩
  have hpair := hcM Tp hTpM fφ hgrowth Nψ hψloc (hslψ k).2.2.2.2
  dsimp only at hpair
  obtain ⟨hI1, hI2, hEq⟩ := hpair
  -- comparison on `M(𝔸)¹`
  have hEqφ : Set.EqOn (fun w => φ (jA (w * z) * k.val)) (evaluate F M fφ.val)
      (normOneSubgroup F M) := by
    intro w hw
    rw [hev]
    exact (hN φ w hw).symm
  have hEqψ : Set.EqOn (fun w => ψ (jA (w * z) * k.val)) Nψ (normOneSubgroup F M) :=
    fun w hw => (hN ψ w hw).symm
  have hevinv : ∀ r ∈ rationalSubgroup F M, ∀ x,
      evaluate F M fφ.val (r * x) = evaluate F M fφ.val x := by
    rw [hev]
    exact (hslφ k).1
  let B₁ : normOneSubgroup F M → ℂ := fun w =>
    truncation hL hiL DL hKL hρL Tp (evaluate F M fφ.val) w *
      conj (truncation hL hiL DL hKL hρL Tp Nψ w)
  let B₂ : normOneSubgroup F M → ℂ := fun w =>
    truncation hL hiL DL hKL hρL Tp (evaluate F M fφ.val) w * conj (Nψ w)
  have hB₁ : ∀ b ∈ rationalNormOneSubgroup F M, ∀ w, B₁ (b * w) = B₁ w := by
    intro b hb w
    have hr := mem_rationalSubgroup_of_mem_rationalNormOne hb
    simp only [B₁, Subgroup.coe_mul]
    rw [ArthurTruncation.Idempotence.truncation_rational_mul hL hiL hνL DL hKL hρL Tp _ hevinv hr,
      ArthurTruncation.Idempotence.truncation_rational_mul hL hiL hνL DL hKL hρL Tp _ hψloc.2.2 hr]
  have hB₂ : ∀ b ∈ rationalNormOneSubgroup F M, ∀ w, B₂ (b * w) = B₂ w := by
    intro b hb w
    have hr := mem_rationalSubgroup_of_mem_rationalNormOne hb
    simp only [B₂, Subgroup.coe_mul]
    rw [ArthurTruncation.Idempotence.truncation_rational_mul hL hiL hνL DL hKL hρL Tp _ hevinv hr, hψloc.2.2 _ hr]
  have hboth (q : NormOneRationalQuotient F M) :
      relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp φ
          (jA (q.out : normOneSubgroup F M) * (n.val * (jA (z * n₁) * k.val))) *
        conj (relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp ψ
          (jA (q.out : normOneSubgroup F M) * (n.val * (jA (z * n₁) * k.val)))) =
        B₁ (q.out * n₁) := by
    rw [hφT, hψT]
    change _ = truncation hL hiL DL hKL hρL Tp (evaluate F M fφ.val)
        ((q.out * n₁ : normOneSubgroup F M) : AM) *
      conj (truncation hL hiL DL hKL hρL Tp Nψ ((q.out * n₁ : normOneSubgroup F M) : AM))
    rw [← truncation_congr_on_normOne hL hiL DL hKL hρL hνL Tp hEqφ,
      ← truncation_congr_on_normOne hL hiL DL hKL hρL hνL Tp hEqψ]
    rfl
  have hone (q : NormOneRationalQuotient F M) :
      relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp φ
          (jA (q.out : normOneSubgroup F M) * (n.val * (jA (z * n₁) * k.val))) *
        conj (ψ (jA (q.out : normOneSubgroup F M) * (n.val * (jA (z * n₁) * k.val)))) =
        B₂ (q.out * n₁) := by
    rw [hφT, hψV]
    change _ = truncation hL hiL DL hKL hρL Tp (evaluate F M fφ.val)
        ((q.out * n₁ : normOneSubgroup F M) : AM) *
      conj (Nψ ((q.out * n₁ : normOneSubgroup F M) : AM))
    rw [← truncation_congr_on_normOne hL hiL DL hKL hρL hνL Tp hEqφ,
      ← hEqψ (q.out * n₁).property]
    rfl
  have ht₁ := fam.integral_out_mul_right J hB₁ n₁
  have ht₂ := fam.integral_out_mul_right J hB₂ n₁
  refine ⟨(ht₁.1.mpr hI1).congr (ae_of_all _ fun q => (hboth q).symm),
    (ht₂.1.mpr hI2).congr (ae_of_all _ fun q => (hone q).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hboth), integral_congr_ae (ae_of_all _ hone)]
  exact ht₁.2.trans (hEq.trans ht₂.2.symm)

end Langlands.Global.StandardParabolicFamily

namespace Langlands.Global

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces Langlands.Automorphic.GroupSchemeFunctions

/-- **The relative truncation is a projection on the Levi quotient.** Proof of
`RelativeTruncationProjectionPairingStatement`: the threshold is the largest of the thresholds of
`StandardParabolicFamily.exists_relativeTruncation_projectionPairing` over the standard
parabolics, and an arbitrary Haar measure on `M_Q(𝔸)¹` is a scalar multiple of the fixed one. -/
theorem relativeTruncationProjectionPairing : RelativeTruncationProjectionPairingStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  intro 𝓕 D hρ K hmax hK₀ _ _ N d rho hsmooth hClosed Kinf
  have hSR (SQ : Finset (characterLattice T)) (hSQ : SQ ⊆ simpleFinset ν hG hi) :
      (SQ : Set (characterLattice T)) = (𝓕.finsetIndex SQ).val :=
    (Set.inter_eq_left.mpr fun a ha => (mem_simpleFinset hG hi).mp (hSQ ha)).symm
  have hex (SQ : Finset (characterLattice T)) (hSQ : SQ ∈ (simpleFinset ν hG hi).powerset) :=
    𝓕.exists_relativeTruncation_projectionPairing (𝓕.finsetIndex SQ) D hmax hK₀ hρ
      (hSR SQ (Finset.mem_powerset.mp hSQ)) rho hsmooth hClosed
  choose! c hc using hex
  refine ⟨(simpleFinset ν hG hi).powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩ c, ?_⟩
  intro SQ hSQ μM hμM μMQ φ ψ hφ hψ g x Tp hTp
  have hSQ' : SQ ∈ (simpleFinset ν hG hi).powerset := Finset.mem_powerset.mpr hSQ
  have hle := Finset.le_sup' c hSQ'
  obtain ⟨h1, h2, h3⟩ := hc SQ hSQ' Tp (fun α hα => hle.trans_lt (hTp α hα)) φ ψ hφ hψ g
  -- an arbitrary Haar measure on `M_Q(𝔸)¹` is a multiple of the fixed one
  let M := 𝓕.M (𝓕.finsetIndex SQ)
  let : LocallyCompactSpace (normOneSubgroup F M) :=
    (isClosed_normOneSubgroup F M).locallyCompactSpace
  let : μM.IsHaarMeasure := hμM
  let cH := Measure.haarScalarFactor μM (Measure.haar : Measure (normOneSubgroup F M))
  have hμQ : μMQ = cH • normOneRationalQuotientHaarMeasure F M := by
    change LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F M)
      (isDiscrete_rationalNormOneSubgroup F M) μM = _
    conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul μM
      (Measure.haar : Measure (normOneSubgroup F M))]
    simp only [normOneRationalQuotientHaarMeasure, LeftCosetSpace.haarQuotientMeasure,
      LeftCosetSpace.discreteQuotientMeasure, LeftCosetSpace.quotientMeasure,
      Measure.restrict_smul, Measure.map_smul _ (LeftCosetSpace.measurable_mk _).aemeasurable, cH]
  rw [hμQ]
  refine ⟨h1.smul_measure_nnreal, h2.smul_measure_nnreal, ?_⟩
  rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  exact congrArg _ h3

end Langlands.Global
