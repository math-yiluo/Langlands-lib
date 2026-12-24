import Langlands.Endoscopy.Rigid.TorusIotaProperties
import Langlands.Endoscopy.Rigid.TorusTateNakayama.TateNakayamaMap
import Langlands.Endoscopy.Rigid.InflationRestrictionProof
import Langlands.Endoscopy.Rigid.GerbeInverseSystem
import Langlands.Endoscopy.Rigid.TorusRestrictionUnique
import Langlands.Endoscopy.Rigid.TorusUniquenessAlgebra

/-! # Injectivity of `ι : Ȳ_{+,tor} → H¹(u → W, Z → S)` for tori -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit Transgression ProfiniteCohomology GaloisCohomology
  ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Coinvariants

/-- An element of `Y` with trivial image in `Y_Γ` lies in the augmentation submodule `I Y`. -/
theorem mem_span_of_coinvariants_mk_eq_zero {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {m : Ylat F K S}
    (h : Representation.Coinvariants.mk (LocalDuality.torusAction F K S) m = 0) :
    m ∈ Submodule.span ℤ {x : Ylat F K S | ∃ (τ : K ≃ₐ[F] K) (v : Ylat F K S),
      x = LocalDuality.torusAction F K S τ v - v} := by
  have hm := (Representation.Coinvariants.mk_eq_zero _).mp h
  refine Submodule.span_le.mpr ?_ hm
  rintro _ ⟨⟨g, v⟩, rfl⟩
  exact Submodule.subset_span ⟨g, v, rfl⟩

end Coinvariants

section Injective

variable [IsSepClosure F K] [CharZero F] {W : UExtension F K} (D : W.SectionDatum)

/-- If `y` is the image of `λ ∈ Y`, then `ι(y)` is the inflation of a class represented by the
Tate–Nakayama cochain `c ∪ λ` of a fundamental cocycle `c` of a level fixing `Y`. -/
theorem iotaMap_inflation
    (hspl : ∀ j : Level F K, ∃ α : (K ≃ₐ[F] K) → LevelMaps j,
      IsLocallyConstant α ∧ D.IsLevelSplitting j α)
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (hD : D.HasCanonicalClass inv)
    {X : TorusObject F} (hX : X.IsValid K)
    (y : YbarPlusTor (K := K) X.q) (lam : Ylat F K X.S)
    (hy : YbarPlus.mk X.q (latticeMap X.q lam) = y.val)
    (i : Level F K) (c : i.Quot → i.Quot → Kˣ) (hc : IsFundamentalCocycle inv i c)
    (hY : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K X.S, LocalDuality.torusAction F K X.S σ m = m) :
    ∃ x : LocallyConstantH1 (K ≃ₐ[F] K) (affinePoints X.S.toGrp (CommAlgCat.of F K)),
      (∃ zc : Cocycle (K ≃ₐ[F] K) (affinePoints X.S.toGrp (CommAlgCat.of F K)),
        zc.val = tateNakayamaCochain i c lam ∧ Quotient.mk _ zc = x.val) ∧
      iotaMap D hspl X hX y = schemeInflation W X.z x := by
  have hc' : IsFundamentalCocycle inv (⟨i.subgroup, i.card⟩ : Level F K) c := hc
  obtain ⟨α, hlc, hα, hpow⟩ := exists_isLevelSplitting_of_isFundamentalCocycle hinv D hD _ hc'
  have hnorm : IsLevelNormZero (⟨i.subgroup, i.card⟩ : Level F K) lam := by
    obtain ⟨k, hk0, hmem⟩ := exists_nsmul_mem_augmentationImage X.q y hy
    rw [augmentationImage_eq_map] at hmem
    obtain ⟨m, hm, hqm⟩ := hmem
    have hkm : m = (k : ℤ) • lam := hX.latticeMap_injective (by rw [hqm, map_zsmul])
    have h0 := isLevelNormZero_of_mem_span (i := (⟨i.subgroup, i.card⟩ : Level F K)) hY hm
    rw [hkm] at h0
    unfold IsLevelNormZero at h0 ⊢
    simp only [map_zsmul, ← Finset.smul_sum] at h0
    exact ylat_smul_injective hX.isTorus (n := (k : ℤ)) (by exact_mod_cast hk0.ne')
      (h0.trans (smul_zero _).symm)
  let d : IotaDatum D X y := ⟨⟨i.subgroup, i.card⟩, latticeMap X.q lam, lam, hy, hY, hnorm,
    by rw [map_nsmul, ← natCast_zsmul]; rfl, α, hlc, hα⟩
  rw [iotaMap_eq D hspl hX d]
  have hlz : d.lam = (d.level.order : ℤ) • lam := by
    rw [IotaDatum.lam_def, ← natCast_zsmul]
    rfl
  have hφ : (levelInvariantHom d.level d.lam d.isLevelFixed_lam d.isLevelNormZero_lam
      (pointSubgroup K X.z) (d.levelHom_mem hX)).val = 1 := by
    refine MonoidHom.ext fun x => ?_
    show levelHom d.level d.lam d.isLevelNormZero_lam x = 1
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (levelProj d.level x)
    rw [levelHom_apply, ← hf, levelEvalU_mk, hlz]
    exact levelEval_order_zsmul_eq_one _ _ f
  have hb := isSplitting_levelEval D d.isLevelFixed_lam d.isLevelNormZero_lam hα
  have hlcb : IsLocallyConstant fun σ => levelEval d.level d.lam (α σ) := hlc.comp _
  have hval : ∀ σ, levelEval d.level d.lam (α σ) = tateNakayamaCochain i c lam σ := fun σ => by
    rw [IotaDatum.lam_def, levelEval_nsmul,
      show α σ ^ Nat.card d.level.Quot = fundamentalMaps d.level c σ from hpow σ]
    exact levelEval_fundamentalMaps (j := (⟨i.subgroup, i.card⟩ : Level F K)) hY c lam σ
  refine ⟨⟨Quotient.mk _ ⟨_, IsSplitting.cocycle D hφ hb⟩, ⟨_, IsSplitting.cocycle D hφ hb⟩,
    hlcb, rfl⟩, ⟨⟨_, IsSplitting.cocycle D hφ hb⟩, funext hval, rfl⟩, ?_⟩
  show d.toClass hX = inflation W _
  rw [inflation_eq_mk (W := W) _ ⟨_, IsSplitting.cocycle D hφ hb⟩ hlcb rfl]
  exact sectionCocycle_eq_inflation D _ hφ hlcb hb

/-- The class in `Y_Γ` of an element `λ ∈ Y` whose image `q(λ)` represents a torsion class of
`Ȳ_+` is torsion. -/
theorem coinvariants_mk_mem_torsion {X : TorusObject F} (hX : X.IsValid K)
    (y : YbarPlusTor (K := K) X.q) (lam : Ylat F K X.S)
    (hy : YbarPlus.mk X.q (latticeMap X.q lam) = y.val) :
    Representation.Coinvariants.mk (LocalDuality.torusAction F K X.S) lam ∈
      Submodule.torsion ℤ (Representation.Coinvariants (LocalDuality.torusAction F K X.S)) := by
  obtain ⟨k, hk0, hmem⟩ := exists_nsmul_mem_augmentationImage X.q y hy
  rw [augmentationImage_eq_map] at hmem
  obtain ⟨m, hm, hqm⟩ := hmem
  have hkm : m = (k : ℤ) • lam := hX.latticeMap_injective (by rw [hqm, map_zsmul])
  rw [Submodule.mem_torsion_iff]
  refine ⟨⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hk0.ne')⟩, ?_⟩
  show (k : ℤ) • Representation.Coinvariants.mk _ lam = 0
  rw [← map_zsmul, ← hkm, Representation.Coinvariants.mk_eq_zero]
  refine Submodule.span_le.mpr ?_ hm
  rintro _ ⟨τ, v, rfl⟩
  exact Representation.Coinvariants.sub_mem_ker τ v

/-- If `y` is the image of `λ ∈ Y`, then `ι(y)` is the inflation of the Tate–Nakayama class
`d⁻¹[λ]` of `[λ] ∈ (Y_Γ)_tor`. -/
theorem iotaMap_eq_inflation_symm
    (hspl : ∀ j : Level F K, ∃ α : (K ≃ₐ[F] K) → LevelMaps j,
      IsLocallyConstant α ∧ D.IsLevelSplitting j α)
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (hD : D.HasCanonicalClass inv)
    {X : TorusObject F} (hX : X.IsValid K)
    {dTN : LocalDuality.TorusH1 F K X.S ≃* LocalDuality.TorusClasses F K X.S} (hdTN : IsTateNakayamaMap inv X.S dTN)
    (y : YbarPlusTor (K := K) X.q) (lam : Ylat F K X.S)
    (hy : YbarPlus.mk X.q (latticeMap X.q lam) = y.val) :
    iotaMap D hspl X hX y = schemeInflation W X.z (dTN.symm (Multiplicative.ofAdd
      ⟨_, coinvariants_mk_mem_torsion hX y lam hy⟩)) := by
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_fixing (K := K) X.S hX.isTorus
  obtain ⟨c, hc⟩ := exists_isFundamentalCocycle hinv (⟨N, 1⟩ : Level F K)
  obtain ⟨x, ⟨zc, hzc, hzx⟩, hι⟩ := iotaMap_inflation D hspl hinv hD hX y lam hy _ c hc hN
  obtain ⟨zc', hz', hzv', hze'⟩ :=
    hdTN _ c hc hN ⟨_, coinvariants_mk_mem_torsion hX y lam hy⟩ lam rfl
  rw [hι, hze']
  congr 1
  apply Subtype.ext
  rw [← hzx]
  exact congrArg (Quotient.mk _) (Subtype.ext (hzc.trans hzv'.symm))

theorem iotaMap_zero
    (hspl : ∀ j : Level F K, ∃ α : (K ≃ₐ[F] K) → LevelMaps j,
      IsLocallyConstant α ∧ D.IsLevelSplitting j α)
    {X : TorusObject F} (hX : X.IsValid K) : iotaMap D hspl X hX 0 = 1 := by
  have h := iotaMap_add D hspl hX 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- **`ι` is injective.** If `ι(y) = 1`, the restriction of `ι(y)` to `u` is trivial, so the
element `λ` with `q(λ) = n ȳ` is divisible by `n` (hypothesis `hB`, the kernel of evaluation at
`μ_n`), `ȳ = q(m)` and `ι(y)` is the inflation of the Tate–Nakayama class of `[m]`; inflation and
Tate–Nakayama are injective, so `m ∈ I Y` and `y = 0`. -/
theorem iotaMap_injective
    (hspl : ∀ j : Level F K, ∃ α : (K ≃ₐ[F] K) → LevelMaps j,
      IsLocallyConstant α ∧ D.IsLevelSplitting j α)
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (hD : D.HasCanonicalClass inv)
    {X : TorusObject F} (hX : X.IsValid K)
    (hB : ∀ (n : ℕ+) (lam : Ylat F K X.S),
      (∀ x : Kˣ, x ^ (n : ℕ) = 1 → cocharacterEval lam x = 1) →
        ∃ m : Ylat F K X.S, lam = (n : ℤ) • m) :
    Function.Injective (iotaMap D hspl X hX) := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨dTN, hdTN⟩ := exists_isTateNakayamaMap hinv X.S hX.isTorus
  suffices h0 : ∀ y, iotaMap D hspl X hX y = 1 → y = 0 by
    intro a b hab
    have hsub : iotaMap D hspl X hX (a - b) = 1 := by
      have h := iotaMap_add D hspl hX (a - b) b
      rw [sub_add_cancel, hab] at h
      exact mul_right_cancel (h.symm.trans (one_mul _).symm)
    exact sub_eq_zero.mp (h0 _ hsub)
  intro y hy1
  obtain ⟨ybar, i, hy, hN, hnorm, hrange⟩ := exists_lift_level X.q hX.isTorus_bar y
  obtain ⟨-, -, ψ, lam, hψ, hq, hδ⟩ := iotaMap_lifts D hspl hX y ybar i hy hN hnorm hrange
    (rigidOne W (pointSubgroup K X.z)) ((RigidH1.one_def W _).symm.trans hy1.symm)
  have h1 : ∀ x : Kˣ, x ^ (i.order : ℕ) = 1 → cocharacterEval lam x = 1 := by
    intro x hx
    obtain ⟨u, hu⟩ := levelProj_surjective_of_charZero i (levelDelta i x hx)
    rw [← hδ x hx, ← hu]
    exact (DFunLike.congr_fun hψ u).symm
  obtain ⟨m, hm⟩ := hB i.order lam h1
  have hyb : ybar = latticeMap X.q m := by
    refine ylat_smul_injective hX.isTorus_bar (n := (i.order : ℤ))
      (by exact_mod_cast i.order.ne_zero) ?_
    show (i.order : ℤ) • ybar = (i.order : ℤ) • latticeMap X.q m
    rw [← hq, hm, map_zsmul]
  have hym : YbarPlus.mk X.q (latticeMap X.q m) = y.val := hyb ▸ hy
  have h00 : YbarPlus.mk X.q (latticeMap X.q (0 : Ylat F K X.S)) =
      (0 : YbarPlusTor (K := K) X.q).val := by
    rw [map_zero]
    rfl
  have e1 := iotaMap_eq_inflation_symm D hspl hinv hD hX hdTN y m hym
  have e0 := iotaMap_eq_inflation_symm D hspl hinv hD hX hdTN 0 0 h00
  rw [hy1] at e1
  rw [iotaMap_zero] at e0
  have hξ := Multiplicative.ofAdd.injective
    (dTN.symm.injective (inflation_injective W (e1.symm.trans e0)))
  have hm0 : Representation.Coinvariants.mk (LocalDuality.torusAction F K X.S) m = 0 := by
    have h' : Representation.Coinvariants.mk (LocalDuality.torusAction F K X.S) m =
        Representation.Coinvariants.mk (LocalDuality.torusAction F K X.S) 0 :=
      congrArg Subtype.val hξ
    exact h'.trans (map_zero _)
  have hq0 : latticeMap X.q m ∈ augmentationImage (K := K) X.q := by
    rw [augmentationImage_eq_map]
    exact ⟨m, mem_span_of_coinvariants_mk_eq_zero hm0, rfl⟩
  apply Subtype.ext
  rw [← hym]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hq0

end Injective

end Langlands.Endoscopy.Rigid
