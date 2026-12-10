import Langlands.Algebra.FiniteDimensionalLieHighestWeight
import Langlands.Algebra.ParabolicCenterProjectionWeights
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement
import Langlands.Representation.RealReductive.Cartan
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.MinimalParabolicPairExistence
import Langlands.Representation.RealReductive.ZeroReductiveInnerType
import Mathlib.Algebra.Lie.CartanExists

/-! # The inducing infinitesimal character in a minimal principal series -/

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

open Langlands.Algebra (dualLieRepresentation)
open Langlands.Algebra.HarishChandra
open Langlands.Algebra.LieCentralRadical (baseChangeHom baseChangeHom_tmul)
open Langlands.Archimedean
open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

section FiniteDimensionalParameter

universe uL uV

variable {L : Type uL} {V : Type uV} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V] {H : LieSubalgebra ℂ L}

private theorem exists_splitCartan_weightFunctional
    (hH : IsLieAbelian H) (X : H) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ∃ (lam : H →ₗ[ℂ] ℂ) (f : Module.Dual ℂ V), f ≠ 0 ∧
      (∀ h : H, ∀ v, f (π (h : L) v) = lam h * f v) ∧
      (∀ y ∈ positiveRootSubmodule H X, ∀ v, f (π y v) = 0) := by
  let : IsLieAbelian H := hH
  let σ := dualLieRepresentation π
  let D := Module.Dual ℂ V
  let : LieRingModule H D := LieRingModule.compLieHom _ (σ.comp H.incl)
  let : LieModule ℂ H D := LieModule.compLieHom _ (σ.comp H.incl)
  let weights := {ξ : H → ℂ | LieModule.weightSpace D ξ ≠ ⊥}
  have hgen {ξ : H → ℂ} (hξ : ξ ∈ weights) : LieModule.genWeightSpace D ξ ≠ ⊥ := by
    intro hbot
    exact hξ (le_bot_iff.mp (hbot ▸ LieModule.weightSpace_le_genWeightSpace (M := D) ξ))
  have hfinite : weights.Finite := (LieModule.finite_genWeightSpace_ne_bot ℂ H D).subset
    fun _ hξ => hgen hξ
  obtain ⟨ξ, hξ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable
    (k := ℂ) (L := H) (V := D)
  obtain ⟨η, hη, hmax⟩ := Set.exists_max_image weights (fun ξ => (ξ X).re) hfinite
    ⟨ξ, (LieSubmodule.nontrivial_iff_ne_bot ℂ H D).mp hξ⟩
  let ηL : LieModule.Weight ℂ H D := ⟨η, hgen hη⟩
  let : Nontrivial (LieModule.weightSpace D η) :=
    (LieSubmodule.nontrivial_iff_ne_bot ℂ H D).mpr hη
  obtain ⟨⟨f, hf⟩, hf₀⟩ := exists_ne (0 : LieModule.weightSpace D η)
  have hfne : f ≠ 0 := fun h => hf₀ (Subtype.ext h)
  have heig (h : H) : σ (h : L) f = η h • f :=
    (LieModule.mem_weightSpace η f).mp hf h
  refine ⟨-ηL.toLinear, f, hfne, ?_, ?_⟩
  · intro h v
    have hv := DFunLike.congr_fun (heig h) v
    change -f (π (h : L) v) = η h * f v at hv
    change f (π (h : L) v) = (-η h) * f v
    rw [neg_mul, ← hv, neg_neg]
  · intro y hy v
    let test := f.comp ((LinearMap.applyₗ (R := ℂ) v).comp π.toLinearMap)
    have hle : positiveRootSubmodule H X ≤ LinearMap.ker test := by
      unfold positiveRootSubmodule
      refine iSup_le fun α => iSup_le fun hα z hz => ?_
      have hzero : σ z f = 0 := by
        by_contra hn
        have hmem : σ z f ∈ LieModule.weightSpace D (η + α) := by
          rw [LieModule.mem_weightSpace]
          intro h
          have hbracket : ⁅(h : L), z⁆ = α h • z := (LieModule.mem_weightSpace α z).mp hz h
          have hcomm := DFunLike.congr_fun (σ.map_lie (h : L) z) f
          rw [hbracket, map_smul, LinearMap.smul_apply, Ring.lie_def, LinearMap.sub_apply,
            Module.End.mul_apply, Module.End.mul_apply, heig, map_smul] at hcomm
          change σ (h : L) (σ z f) = (η h + α h) • σ z f
          rw [add_smul, add_comm]
          exact sub_eq_iff_eq_add.mp hcomm.symm
        have hweight : η + α ∈ weights := (LieSubmodule.nontrivial_iff_ne_bot ℂ H D).mp
          (nontrivial_of_ne ⟨σ z f, hmem⟩ 0 (fun h => hn (congrArg Subtype.val h)))
        have hbound := hmax _ hweight
        change (η X + α X).re ≤ (η X).re at hbound
        rw [Complex.add_re] at hbound
        linarith
      exact neg_eq_zero.mp (DFunLike.congr_fun hzero v)
    exact hle hy

private theorem exists_vermaCongruence_of_finiteDimensional
    [FiniteDimensional ℂ L] (hH : IsSplitCartan H) {X : H} (hX : IsRealRegular H X)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ)
    (hχ : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L),
      UniversalEnvelopingAlgebra.lift ℂ π z.val = algebraMap ℂ (Module.End ℂ V) (χ z)) :
    ∃ lam : H →ₗ[ℂ] ℂ, ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L),
      (z : UniversalEnvelopingAlgebra ℂ L) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L) (χ z) ∈ vermaIdeal H X lam := by
  obtain ⟨lam, f, hf, heig, hpos⟩ := exists_splitCartan_weightFunctional hH.isLieAbelian X π
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  let U := UniversalEnvelopingAlgebra ℂ L
  let action := UniversalEnvelopingAlgebra.lift ℂ π
  let test : U →ₗ[ℂ] ℂ := f.comp ((LinearMap.applyₗ (R := ℂ) v).comp action.toLinearMap)
  have hle : vermaIdeal H X lam ≤ LinearMap.ker test := by
    refine sup_le ?_ ?_
    · rw [generatorRightIdeal, Submodule.span_le]
      rintro _ ⟨y, hy, q, rfl⟩
      change f (action (UniversalEnvelopingAlgebra.ι ℂ y * q) v) = 0
      rw [map_mul, Module.End.mul_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
      exact hpos y hy _
    · rw [cartanShiftSpan, Submodule.span_le]
      rintro _ ⟨h, q, rfl⟩
      change f (action ((UniversalEnvelopingAlgebra.ι ℂ (h : L) - algebraMap ℂ U (lam h)) * q) v) = 0
      rw [map_mul, Module.End.mul_apply, map_sub, LinearMap.sub_apply, map_sub,
        UniversalEnvelopingAlgebra.lift_ι_apply, AlgHom.commutes, Module.algebraMap_end_apply]
      rw [heig, map_smul, smul_eq_mul, sub_self]
  refine ⟨lam, fun z => ?_⟩
  obtain ⟨s, hs⟩ := exists_sub_mem_vermaIdeal hH hX z.val
    (fun h => commutatorMap_eq_zero_of_mem_center z.property h) lam
  have he := LinearMap.mem_ker.mp (hle hs)
  change f (action (z.val - algebraMap ℂ U s) v) = 0 at he
  rw [map_sub, LinearMap.sub_apply, map_sub, show action z.val = _ from hχ z,
    AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at he
  rwa [mul_right_cancel₀ hv he]

end FiniteDimensionalParameter

/-- A split Cartan admits a weight basis and a real-regular element. -/
theorem _root_.Langlands.Algebra.HarishChandra.IsSplitCartan.exists_weightBasis_realRegular
    {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {H : LieSubalgebra ℂ L} (hH : IsSplitCartan H) :
    ∃ (_B : WeightBasis H) (X : H), IsRealRegular H X := by
  obtain ⟨B⟩ := hH.nonempty_weightBasis
  let wt : ULift.{u} (Fin B.n) → H.toSubmodule →ₗ[ℂ] ℂ := fun a => B.w a.down
  obtain ⟨X, hX⟩ := Langlands.Algebra.ParabolicCenterProjection.exists_re_ne_zero (wt := wt)
  exact ⟨B, X, (B.isRealRegular_iff X).mpr fun a ha =>
    hX ⟨a⟩ (fun he => ha (congrArg DFunLike.coe he))⟩

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The zero Levi is of inner type if the full Levi is of inner type. -/
theorem ParabolicPair.zeroLevi_isInnerType_of_leviGroup (P : ParabolicPair R)
    (hL : P.leviGroup.IsInnerType) : P.zeroLevi.IsInnerType := by
  let L₀ := P.leviGroup.zeroReductive hL
  let toZero (m : P.zeroLeviSubgroup) : P.leviGroup.zeroGroup :=
    ⟨⟨m, m.property.1⟩, m.property.2⟩
  let ofZero (m : P.leviGroup.zeroGroup) : P.zeroLeviSubgroup :=
    ⟨m.val, ⟨m.val.property, m.property⟩⟩
  have hLie : (P.zeroLevi.lieAlgebra : Set 𝔸) = L₀.lieAlgebra := by
    ext X
    rw [SetLike.mem_coe, SetLike.mem_coe, RealReductiveGroup.mem_lieAlgebra,
      RealReductiveGroup.mem_lieAlgebra]
    exact forall_congr' fun t => ⟨fun ⟨g, hg⟩ => ⟨toZero g, hg⟩,
      fun ⟨g, hg⟩ => ⟨ofZero g, hg⟩⟩
  let e := LieEquiv.ofEq P.zeroLevi.lieAlgebra L₀.lieAlgebra hLie
  let i := baseChangeHom (K := ℂ) e.toLieHom
  let eC := e.toLinearEquiv.baseChange ℝ ℂ _ _
  have hi : Function.Injective i := eC.injective
  intro m
  let m₀ := toZero m
  have hAi (X : P.zeroLevi.complexLieAlgebra) :
      L₀.complexAdjoint m₀ (i X) = i (P.zeroLevi.complexAdjoint m X) := by
    induction X using TensorProduct.inductionOn with
    | tmul a X =>
      simp only [i, baseChangeHom_tmul, RealReductiveGroup.complexAdjoint_tmul,
        LieEquiv.coe_toLieHom]
      apply congrArg (fun Y : L₀.lieAlgebra => a ⊗ₜ[ℝ] Y)
      apply Subtype.ext
      simp only [e, RealReductiveGroup.coe_adjoint_apply, LieEquiv.ofEq_apply, L₀,
        RealReductiveGroup.zeroReductive_toUnits_apply, leviGroup_toUnits_apply,
        zeroLevi_toUnits_apply, m₀, toZero]
    | add X Y hX hY => rw [map_add, map_add, hX, hY, map_add, map_add]
  obtain ⟨w, hw, hwi⟩ := exists_innerAutomorphism_intertwines i.toLinearMap
    (fun X Y => i.map_lie X Y) (fun X => ⟨eC.symm X, by
      change X - eC (eC.symm X) ∈ LieAlgebra.center ℂ L₀.complexLieAlgebra
      rw [eC.apply_symm_apply, sub_self]
      exact zero_mem _⟩)
    (P.leviGroup.zeroReductive_isInnerType hL m₀)
  convert hw using 1
  apply Units.ext
  apply LinearMap.ext
  intro X
  apply hi
  exact (hAi X).symm.trans (hwi X)

/-- The compact zero Levi of a minimal pair has a Cartan stable under its Cartan involution. -/
theorem ParabolicPair.exists_thetaStableCartan_zeroLevi
    {P : ParabolicPair R} (hP : P.IsMinimal) :
    ∃ T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra, P.zeroLevi.IsThetaStableCartan T := by
  let M := P.zeroLevi
  let : CompactSpace P.zeroLeviSubgroup := P.compactSpace_zeroLeviSubgroup hP
  have hK : M.maximalCompact = ⊤ :=
    (M.isMaximalCompact.2 ⊤ (by simpa using isCompact_univ) le_top).symm
  have hfix (X : M.lieAlgebra) : M.lieCartan X = X := by
    apply M.mem_realKAlgebra_iff_lieCartan.mp
    have hX : (X : 𝔸) ∈ M.compactLieAlgebra := by
      let := moduleNormedRing 𝔸
      let := moduleNormedAlgebra 𝔸
      let := moduleNormedRing_completeSpace 𝔸
      change (X : 𝔸) ∈ lieSubmodule M.compactToUnits.range M.isClosed_compactToUnits_range
      rw [mem_lieSubmodule]
      intro t
      obtain ⟨g, hg⟩ := (mem_lieSubmodule M.isClosed_range).mp X.property t
      exact ⟨⟨g, by simp [hK]⟩, hg⟩
    rw [M.compactLieAlgebra_eq_map_realKAlgebra] at hX
    obtain ⟨Y, hY, hYX⟩ := hX
    rwa [Subtype.ext hYX] at hY
  obtain ⟨X, hX⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := ℝ) (L := M.lieAlgebra)
  let T := LieSubalgebra.engel ℝ X
  refine ⟨T, hX, ?_⟩
  have h : M.lieCartan = LinearMap.id := LinearMap.ext hfix
  change T.toSubmodule.map M.lieCartan = T.toSubmodule
  rw [h, Submodule.map_id]

private theorem exists_specifiedInfinitesimalCharacter
    {V : Type w} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
    (h : HasInfinitesimalCharacter dπ) :
    ∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ, HasSpecifiedInfinitesimalCharacter R dπ χ := by
  let action := (UniversalEnvelopingAlgebra.lift ℂ dπ).comp R.envelopingCenter.val
  have hscalar (z : R.envelopingCenter) : ∃ c : ℂ,
      algebraMap ℂ (Module.End ℂ V) c = action z := by
    obtain ⟨c, hc⟩ := h z.val z.property
    exact ⟨c, hc.symm⟩
  choose c hc using hscalar
  have hinj : Function.Injective (algebraMap ℂ (Module.End ℂ V)) := by
    intro a b hab
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact smul_left_injective (R := ℂ) hx (LinearMap.congr_fun hab x)
  let χ : R.envelopingCenter →ₐ[ℂ] ℂ :=
    { toFun := c
      map_zero' := hinj (by rw [hc, map_zero, map_zero])
      map_one' := hinj (by rw [hc, map_one, map_one])
      map_add' := fun x y => hinj (by rw [hc, map_add, map_add, hc, hc])
      map_mul' := fun x y => hinj (by rw [hc, map_mul, map_mul, hc, hc])
      commutes' := fun a => hinj (by rw [hc, AlgHom.commutes, Algebra.algebraMap_self_apply]) }
  exact ⟨χ, fun z => (hc z).symm⟩

/-- The inducing infinitesimal character admits a mirror Verma congruence for a prescribed
real-regular element of a split Cartan. -/
theorem MinimalPrincipalSeriesData.exists_inducingVermaCongruence
    {P : ParabolicPair R} (d : MinimalPrincipalSeriesData.{u, v, w} P)
    (hM : P.zeroLevi.IsInnerType) {H : LieSubalgebra ℂ P.zeroLevi.complexLieAlgebra}
    (hH : IsSplitCartan H) {X : H} (hX : IsRealRegular H X) :
    ∃ (χ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ) (lam : H →ₗ[ℂ] ℂ),
      (∀ z : P.zeroLevi.envelopingCenter,
        (z : UniversalEnvelopingAlgebra ℂ P.zeroLevi.complexLieAlgebra) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ P.zeroLevi.complexLieAlgebra) (χ z) ∈
        vermaIdeal H X lam) ∧
      HasInfinitesimalCharacterOnHarishChandraModule P.zeroLevi d.inducing.toFrechet χ := by
  let σ := d.inducing.toFrechet
  have hirr : IsTopologicallyIrreducibleLC σ.action := d.irreducible
  let : FiniteDimensional ℂ σ.Space := d.finiteDimensional
  have hadm : IsAdmissibleLC σ.action P.zeroLevi.maximalCompact := by
    intro n τ _
    infer_instance
  have hHC := isHarishChandraModuleOf_harishChandra P.zeroLevi σ
  let : Nontrivial (harishChandraSpace P.zeroLevi σ) :=
    ((isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule hadm hHC).mp hirr).1
  obtain ⟨χ, hχ⟩ := exists_specifiedInfinitesimalCharacter
    (((irreducibleAdmissibleCharacters 𝔸 P.zeroLeviSubgroup P.zeroLevi σ hirr hadm).2 _ _ hHC).1 hM)
  obtain ⟨lam, hlam⟩ := exists_vermaCongruence_of_finiteDimensional hH hX
    (harishChandraLieAction P.zeroLevi σ) χ hχ
  exact ⟨χ, lam, hlam, _, _, hHC, hχ⟩

/-- In inner type, the infinitesimal character of an irreducible finite-dimensional inducing
representation has a Harish-Chandra parameter for each split Cartan. -/
theorem MinimalPrincipalSeriesData.exists_inducingHarishChandraParameter
    {P : ParabolicPair R} (d : MinimalPrincipalSeriesData.{u, v, w} P)
    (hM : P.zeroLevi.IsInnerType) {H : LieSubalgebra ℂ P.zeroLevi.complexLieAlgebra}
    (hH : IsSplitCartan H) :
    ∃ (χ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ) (Λ : H →ₗ[ℂ] ℂ),
      IsHarishChandraParameter H Λ χ ∧
        HasInfinitesimalCharacterOnHarishChandraModule P.zeroLevi d.inducing.toFrechet χ := by
  obtain ⟨B, X, hX⟩ := hH.exists_weightBasis_realRegular
  obtain ⟨χ, lam, hlam, hχ⟩ := d.exists_inducingVermaCongruence hM hH hX
  refine ⟨χ, lam - B.rho X, ⟨B, X, hX, ?_⟩, hχ⟩
  intro z
  rw [sub_add_cancel]
  exact hlam z

end Langlands.RealReductive
