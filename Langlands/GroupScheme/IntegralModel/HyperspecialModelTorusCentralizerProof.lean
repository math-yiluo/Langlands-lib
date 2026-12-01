import Langlands.Geometry.Building.UnramifiedZeroTransport
import Langlands.GroupScheme.IntegralModel.HyperspecialModelTorusCentralizerStatement
import Langlands.GroupScheme.IntegralModel.UnramifiedGenericSplitTorus
import Langlands.GroupScheme.IntegralModel.TorusModelPowerIntegrality
import Langlands.Geometry.Building.KPSplitTorusBuildingProof
import Langlands.Geometry.Building.KPZeroNormKernel
import Langlands.Geometry.Building.MaximalUnramifiedValuation
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Rational.SplitTorusCharacterRestriction
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.Representation.Plancherel.TorusSplitNormFactorization
import Langlands.Geometry.Building.KPCharacterValuationDescentProof
import Langlands.BruhatTits.IntegralModels.IntegralTorusCentralizer
import Langlands.BruhatTits.IntegralModels.DepthZeroInduction
import Langlands.Geometry.Building.UnramifiedCentralizerNormOneBoundednessReduction
import Langlands.GroupScheme.RelativeLevi.HenselianQuasiSplitProof
import Langlands.GroupScheme.RelativeLevi.BorelTransport
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.GroupScheme.IntegralModel.LocalSmoothness
import Langlands.GroupScheme.IntegralModel.LocalReductivity
import Langlands.GroupScheme.Rational.FiniteFieldQuasiSplit
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.RelativeRoots
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction

/-!
# The centralizer of a maximal split torus of a hyperspecial model

This module proves `HyperspecialModelTorusCentralizerStatement`. The centralizer `Z` of the generic
fibre `i` of a maximal split torus of a model with connected reductive special fibre is the
generic fibre of the smooth closed integral centralizer of that torus. Both fibres of this
integral centralizer are tori, so over the maximal unramified extension `L` of `F` its generic
fibre is split and its integral points are the points on which every character takes unit
values. A point `x` of `Z(F)` has a power `x ^ n = i(a) · w` with `w` in the norm kernel of `Z`.
A point `s₀` of the split torus whose character valuations match those of `x` exists because
restriction of characters from `Z` to the split torus over `L` is surjective, and then
`x · i(s₀)⁻¹` is integral.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.Geometry.Building

namespace Langlands.GroupScheme.IntegralModel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Bounded points of a model split over the maximal unramified integers.** If the unramified
base change of `N` has a closed split torus whose generic fibre is an isomorphism, then a
rational point whose extension to the maximal unramified field has unit values under every
character is integral. -/
theorem mem_integralPoints_of_rationalExtend_mem_characterValuationKernel
    {L : GroupScheme (Spec (CommRingCat.of F))} (N : IntegralModel ↥𝒪[F] F L)
    {I : Type u} [Fintype I]
    (e : splitTorus (Spec (CommRingCat.of (fixedFieldIntegers F))) I ⟶
      N.baseChangeUnramified.group)
    (he : IsClosedSubgroup e) [IsIso (N.baseChangeUnramified.genericSplitTorusHom e)]
    {y : rationalPoints L}
    (hy : rationalExtend F (inertiaFixedField F) L y ∈
      characterValuationKernel (MaximalUnramified.valuation F)
        (baseChanged F (inertiaFixedField F) L)) :
    y ∈ N.integralPoints := by
  rw [← N.mem_integralPoints_rationalExtend_iff_unramified]
  set g := N.baseChangeUnramified.genericSplitTorusHom e
  set p : rationalPoints (SplitIntegralPinning.coordTorus (inertiaFixedField F) I).toGrp :=
    rationalPoints.map (inv g) (rationalExtend F (inertiaFixedField F) L y) with hpdef
  have hp : p ∈ characterValuationKernel (MaximalUnramified.valuation F)
      (SplitIntegralPinning.coordTorus (inertiaFixedField F) I).toGrp :=
    map_characterValuationKernel_le _ (inv g) ⟨_, hy, rfl⟩
  have hgp : rationalPoints.map g p = rationalExtend F (inertiaFixedField F) L y := by
    rw [hpdef, ← rationalPoints.map_comp_apply, IsIso.inv_hom_id]
    rfl
  have hval := (N.baseChangeUnramified.genericSplitTorusValue_mem_integralPoints_iff e he
    (fun j => torusCharEval
      (SplitIntegralPinning.coordTorus (inertiaFixedField F) I) (splitTorus.proj _ I j) p)).2
    fun j => exists_units_map_eq_of_valuation_eq_one
      (MaximalUnramified.valuation_le_one_iff_mem_range (F := F)) _
      ((mem_characterValuationKernel.mp hp) _)
  rw [genericSplitTorusValue, ← SplitIntegralPinning.eq_pointsEquiv_symm_torusCharEval] at hval
  rw [← hgp]
  exact hval

/-- A homomorphism to `ℤ` vanishing on the kernel of a surjective homomorphism factors through
it. -/
private theorem exists_comp_eq_of_ker {C D : Type*} [AddCommGroup C] [AddCommGroup D]
    (ρ : C →+ D) (hρ : Function.Surjective ρ) (H : C →+ ℤ)
    (hH : ∀ χ, ρ χ = 0 → H χ = 0) : ∃ H' : D →+ ℤ, ∀ χ, H' (ρ χ) = H χ :=
  ⟨AddMonoidHom.liftOfSurjective ρ hρ ⟨H, fun χ hχ => hH χ hχ⟩, fun χ =>
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ χ⟩

/-- In the situation of `exists_rationalExtend_mul_inv_mem_characterValuationKernel`, a
character of `Z` over the maximal unramified extension that restricts to zero on `A` has order
zero at the extension of `x`. -/
private theorem orderUnits_eq_one_of_characterRestrict_eq_zero
    {A : CommGroupScheme (Spec (CommRingCat.of F))}
    {Z : GroupScheme (Spec (CommRingCat.of F))} (s : A.toGrp ⟶ Z)
    {x : rationalPoints Z} {n : ℕ} (hn : n ≠ 0) (a : rationalPoints A.toGrp)
    {w : rationalPoints Z}
    (hw : rationalExtend F (inertiaFixedField F) Z w ∈
      characterValuationKernel (MaximalUnramified.valuation F)
        (baseChanged F (inertiaFixedField F) Z))
    (hx : x ^ n = rationalPoints.map s a * w)
    (χ : rationalCharacters (baseChanged F (inertiaFixedField F) Z))
    (hχ : characterRestrict ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map s)
      χ = 0) :
    IntegerValuation.orderUnits (MaximalUnramified.valuation F)
      (rationalCharacterEval χ (rationalExtend F (inertiaFixedField F) Z x)) = 1 := by
  have hw1 : IntegerValuation.orderUnits (MaximalUnramified.valuation F)
      (rationalCharacterEval χ (rationalExtend F (inertiaFixedField F) Z w)) = 1 :=
    (IntegerValuation.orderUnits_eq_one_iff _ _).2 ((mem_characterValuationKernel.mp hw) χ)
  have hs1 : IntegerValuation.orderUnits (MaximalUnramified.valuation F)
      (rationalCharacterEval χ
        (rationalExtend F (inertiaFixedField F) Z (rationalPoints.map s a))) = 1 := by
    rw [rationalExtend_map, ← rationalCharacterEval_characterRestrict, hχ,
      rationalCharacterEval_zero, map_one]
  have hxE : rationalExtend F (inertiaFixedField F) Z x ^ n =
      rationalExtend F (inertiaFixedField F) Z (rationalPoints.map s a) *
        rationalExtend F (inertiaFixedField F) Z w := by
    rw [← map_pow, hx, map_mul]
  have h3 : IntegerValuation.orderUnits (MaximalUnramified.valuation F)
      (rationalCharacterEval χ (rationalExtend F (inertiaFixedField F) Z x)) ^ n = 1 := by
    rw [← map_pow, ← map_pow, hxE, map_mul, map_mul, hs1, hw1, one_mul]
  have h4 := congrArg Multiplicative.toAdd h3
  rw [toAdd_pow, toAdd_one] at h4
  exact Multiplicative.toAdd.injective ((smul_eq_zero.1 h4).resolve_left hn)

/-- **Correcting a point by the split part.** Let `s : A → Z` be a homomorphism from a split
torus over `F` whose base change to the maximal unramified extension `L` is surjective on
characters. If `x ^ n = s(a) · w` with `n ≠ 0` and the extension of `w` to `L` has unit values
under every character, then some `s₀ ∈ A(F)` makes the extension of `x · s(s₀)⁻¹` to `L` have
unit values under every character. -/
theorem exists_rationalExtend_mul_inv_mem_characterValuationKernel
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (hA : IsSplitTorus A.toGrp)
    {Z : GroupScheme (Spec (CommRingCat.of F))} (s : A.toGrp ⟶ Z)
    (hρ : Function.Surjective (characterRestrict
      ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map s)))
    {x : rationalPoints Z} {n : ℕ} (hn : n ≠ 0) (a : rationalPoints A.toGrp)
    {w : rationalPoints Z}
    (hw : rationalExtend F (inertiaFixedField F) Z w ∈
      characterValuationKernel (MaximalUnramified.valuation F)
        (baseChanged F (inertiaFixedField F) Z))
    (hx : x ^ n = rationalPoints.map s a * w) :
    ∃ s₀ : rationalPoints A.toGrp,
      rationalExtend F (inertiaFixedField F) Z (x * (rationalPoints.map s s₀)⁻¹) ∈
        characterValuationKernel (MaximalUnramified.valuation F)
          (baseChanged F (inertiaFixedField F) Z) := by
  obtain ⟨H', hH'⟩ := exists_comp_eq_of_ker _ hρ
    (IntegerValuation.rationalCharacterValuation (MaximalUnramified.valuation F)
      (baseChanged F (inertiaFixedField F) Z) (rationalExtend F (inertiaFixedField F) Z x)).toAdd
    fun χ hχ => congrArg Multiplicative.toAdd
      (orderUnits_eq_one_of_characterRestrict_eq_zero s hn a hw hx χ hχ)
  have hbc : Function.Surjective
      (rationalCharacters.baseChange (baseMap F (inertiaFixedField F)) (G := A.toGrp)) := by
    intro χ'
    obtain ⟨ψ, hψ⟩ :=
      (hA.characterLattice_baseChange_bijective (baseMap F (inertiaFixedField F)) A).2 χ'
    exact ⟨ψ, hψ⟩
  obtain ⟨s₀, hs₀⟩ := rationalCharacterValuation_surjective_of_isSplitTorus hA
    (Multiplicative.ofAdd
      (H'.comp (rationalCharacters.baseChange (baseMap F (inertiaFixedField F)))))
  refine ⟨s₀, ?_⟩
  rw [mem_characterValuationKernel]
  intro χ
  rw [← IntegerValuation.orderUnits_eq_one_iff, map_mul, map_inv, map_mul, map_inv, map_mul,
    map_inv, mul_inv_eq_one]
  apply Multiplicative.toAdd.injective
  obtain ⟨ψ, hψ⟩ := hbc (characterRestrict
    ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map s) χ)
  rw [rationalExtend_map, ← rationalCharacterEval_characterRestrict, ← hψ,
    rationalCharacterEval_extend, MaximalUnramified.orderUnits_base_eq_fieldOrderUnits,
    ← Plancherel.rationalCharacterValuation_apply, hs₀]
  change _ = H' (rationalCharacters.baseChange _ ψ)
  rw [hψ, hH']
  rfl

/-- **Points of a torus with a good model.** Let `𝒵` be a model over `𝒪[F]` of a torus `Z`
whose special fibre is a torus, and let `s : A → Z` be a maximal split torus. Every point of
`Z(F)` is an integral point of `𝒵` times a point of `s(A(F))`. -/
theorem exists_mul_inv_mem_integralPoints_of_isTorus_special
    {Z : GroupScheme (Spec (CommRingCat.of F))} (𝒵 : IntegralModel ↥𝒪[F] F Z)
    (hZ : IsTorus Z)
    (hspecial : IsTorus ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj 𝒵.group))
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (s : A.toGrp ⟶ Z)
    (hs : IsMaximalSplitTorus s) (x : rationalPoints Z) :
    ∃ s₀ : rationalPoints A.toGrp, x * (rationalPoints.map s s₀)⁻¹ ∈ 𝒵.integralPoints := by
  classical
  have hZL : IsConnectedReductive Z := hZ.isConnectedReductive_of_fieldSplitting
  obtain ⟨I, hI, e, he, hiso⟩ :=
    𝒵.exists_isIso_genericSplitTorusHom_baseChangeUnramified hZL hspecial
  let := Fintype.ofFinite I
  have hZsplit : IsSplitTorus (baseChanged F (inertiaFixedField F) Z) :=
    ⟨I, inferInstance, ⟨(asIso (𝒵.baseChangeUnramified.genericSplitTorusHom e)).symm⟩⟩
  let T : CommGroupScheme (Spec (CommRingCat.of F)) := { toGrp := Z, comm := hZ.isCommMonObj }
  have : IsAffineHom T.X.hom := hZL.isAffineHom
  have : LocallyOfFiniteType T.X.hom := by
    have := hZL.smooth
    change LocallyOfFiniteType Z.X.hom
    infer_instance
  obtain ⟨a, w, hxw⟩ := Plancherel.exists_split_mul_commonNormKernel (T := T) s hZ hs x
  have : IsAffine Z.X.left := isAffine_of_isAffineHom Z.X.hom
  have hw : rationalExtend F (inertiaFixedField F) Z (w : rationalPoints Z) ∈
      characterValuationKernel (MaximalUnramified.valuation F)
        (baseChanged F (inertiaFixedField F) Z) := by
    have hw0 : (w : rationalPoints Z) ∈
        (characterValuationKernel (LocalGalois.Separable.fixedFieldValuation F)
          (baseChanged F (UnramifiedClosure F) Z)).comap
            (rationalExtend F (UnramifiedClosure F) Z) := by
      rw [characterValuationKernelDescent_proof F Z]
      exact w.2
    rw [Subgroup.mem_comap, mem_characterValuationKernel] at hw0
    rw [mem_characterValuationKernel]
    intro χ
    exact ((MaximalUnramified.valuation_isEquiv F).eq_one_iff_eq_one).2 (hw0 χ)
  have hρ : Function.Surjective (characterRestrict
      ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map s)) := by
    have hc := hs.1.2.baseChange (baseMap F (inertiaFixedField F))
    have : IsClosedImmersion
        ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map s).hom.hom.left := hc
    exact IsSplitTorus.characterRestrict_surjective_of_mono
      (hs.1.1.baseChange (baseMap F (inertiaFixedField F))) hZsplit _
  obtain ⟨s₀, hs₀⟩ := exists_rationalExtend_mul_inv_mem_characterValuationKernel hs.1.1 s hρ
    (Plancherel.splitNormExponent_pos (T := T) s hs.1).ne' a hw hxw
  exact ⟨s₀, mem_integralPoints_of_rationalExtend_mem_characterValuationKernel 𝒵 e he hs₀⟩

/-- A connected reductive group over `F` with a model over `𝒪[F]` whose special fibre is
connected reductive is quasi-split. -/
theorem isQuasiSplit_of_reductive_model {G : GroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel ↥𝒪[F] F G) (hG : IsConnectedReductive G)
    (hM : IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group)) :
    IsQuasiSplit G := by
  have hred : IsReductive M.group := M.isReductive_of_reductive_localField hG hM
  let : HenselianLocalRing ↥𝒪[F] := BruhatTits.IntegralModels.henselianLocalRing_integer
  have : Finite (IsLocalRing.ResidueField ↥𝒪[F]) := inferInstanceAs (Finite 𝓀[F])
  obtain ⟨-, B, i, hi⟩ := (henselianFiniteResidueQuasiSplit ↥𝒪[F] M.group hred).1
  have hgeo := hi.fieldPoint hred (Spec.algebraMap ↥𝒪[F] F)
  have hq : IsQuasiSplit M.genericFibre :=
    ⟨hred.isConnectedReductive_algebraMap _, _, _, hgeo⟩
  exact hq.of_iso M.genericIso.symm

/-- The integral split torus datum given by a split torus `S` of the model `M` itself, with
the identity generic identification. -/
def splitTorusDatum {G : GroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel ↥𝒪[F] F G) (S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F])))
    (hS : IsSplitTorus S.toGrp) (j : S.toGrp ⟶ M.group) :
    BruhatTits.IntegralModels.IntegralSplitTorusData M (M.genericTorusMap S j) where
  torus := S
  isSplit := hS
  inclusion := j
  genericIso := Iso.refl _
  generic_comm := (Category.id_comp _).symm

/-- The special fibre of the integral centralizer of a split torus whose special fibre is a
maximal split torus of a connected reductive group over the residue field is a torus. -/
theorem isTorus_special_centralizerGroup {G : GroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel ↥𝒪[F] F G) [Smooth M.group.X.hom]
    (hM : IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group))
    (S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (hS : IsSplitTorus S.toGrp)
    (j : S.toGrp ⟶ M.group)
    (hspecialMax : IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj S)
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j)) :
    IsTorus ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj
      (splitTorusDatum M S hS j).centralizerGroup) := by
  have hrep := (splitTorusDatum M S hS j).centralizer_properties.2.2.baseChange
    (Spec.algebraMap ↥𝒪[F] 𝓀[F])
  rw [← torusCentralizer_baseChange] at hrep
  exact (finiteFieldQuasiSplit 𝓀[F] _ hM).isTorus_of_represents_maximalSplitTorusCentralizer
    hspecialMax hrep

/-- **The centralizer of a maximal split torus of a hyperspecial model.** Every point of `G(F)`
centralizing the generic fibre `i` of a maximal split torus `S` of a model `M` with connected
reductive special fibre is `k · i(s)` with `k ∈ M.integralPoints` and `s ∈ S(F)`. -/
theorem hyperspecialModelTorusCentralizer : HyperspecialModelTorusCentralizerStatement.{u} := by
  intro F _ _ _ _ G hG M hM S hS j _ hspecialMax hgenericMax z hz
  have hq : IsQuasiSplit G := isQuasiSplit_of_reductive_model M hG hM
  have : Smooth M.group.X.hom := M.isSmooth_of_reductive_localField hG hM
  let A := splitTorusDatum M S hS j
  let jZ := M.genericHom A.centralizerIntegralInclusion
  have hjZ := A.centralizer_generic_isRepresentedBy
  have hZ := hq.isTorus_of_represents_maximalSplitTorusCentralizer hgenericMax hjZ
  have hjZc : IsClosedSubgroup jZ :=
    (A.centralizer_properties.1.baseChange (Spec.algebraMap ↥𝒪[F] F)).comp_iso M.genericIso
  obtain ⟨s, hs, hsj⟩ := hgenericMax.exists_lift hjZ hjZc (range_le_torusCentralizer _)
  rw [← torusCentralizer_carrier_base, ← hjZ.2] at hz
  obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hz
  obtain ⟨s₀, hs₀⟩ := exists_mul_inv_mem_integralPoints_of_isTorus_special
    (A.centralizerModel jZ hjZ) hZ (isTorus_special_centralizerGroup M hM S hS j hspecialMax)
    s hs x
  rw [A.centralizerModel_integralPoints_eq_comap, Subgroup.mem_comap] at hs₀
  refine ⟨_, hs₀, s₀, ?_⟩
  rw [map_mul, map_inv, ← rationalPoints.map_comp_apply, hsj, inv_mul_cancel_right]
  rfl

end Langlands.GroupScheme.IntegralModel
