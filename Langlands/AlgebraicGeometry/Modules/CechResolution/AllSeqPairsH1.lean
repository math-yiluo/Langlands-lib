import Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeqAlternating
import Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeqCup

/-! # All-pairs and all-sequence classes in degree one -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq

variable {R : CommRingCat.{u}} {X : Scheme.{u}} (π : X ⟶ Spec R)
  (𝒰 : X.OrderedAffineCover) (M : X.Modules)

/-- Read an all-pairs cochain in the all-sequence degree-one coordinates. -/
def allPairsCochain (z : AllPairsCochain (OModulePresheaf.ofModules π M) 𝒰) :
    cochain π 𝒰.U M 1 :=
  fun σ => (OModulePresheaf.ofModules π M).res
    (le_inf (inter_le_apply σ 0) (inter_le_apply σ 1)) (z (σ 0) (σ 1))

lemma dCochain_allPairsCochain
    (z : allPairsCocycles (OModulePresheaf.ofModules π M) 𝒰) :
    dCochain π 𝒰.U M 1 (allPairsCochain π 𝒰 M z.1) = 0 := by
  funext τ
  rw [dCochain_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl,
    pow_zero, pow_one, neg_one_sq, one_zsmul, neg_one_zsmul, allPairsCochain,
    OModulePresheaf.res_res, Pi.zero_apply]
  let F := OModulePresheaf.ofModules π M
  have h₀₁ : inter 𝒰.U τ ≤ 𝒰.U (τ 0) ⊓ 𝒰.U (τ 1) :=
    le_inf (inter_le_apply τ 0) (inter_le_apply τ 1)
  have h₁₂ : inter 𝒰.U τ ≤ 𝒰.U (τ 1) ⊓ 𝒰.U (τ 2) :=
    le_inf (inter_le_apply τ 1) (inter_le_apply τ 2)
  have h₀₂ : inter 𝒰.U τ ≤ 𝒰.U (τ 0) ⊓ 𝒰.U (τ 2) :=
    le_inf (inter_le_apply τ 0) (inter_le_apply τ 2)
  change F.res h₁₂ (z.1 (τ 1) (τ 2)) + - F.res h₀₂ (z.1 (τ 0) (τ 2)) +
    F.res h₀₁ (z.1 (τ 0) (τ 1)) = 0
  rw [← z.2 (τ 0) (τ 1) (τ 2) h₀₁ h₁₂ h₀₂]
  abel

/-- An all-pairs cocycle, regarded as a cycle in the all-sequence complex. -/
def allPairsCocycle (z : allPairsCocycles (OModulePresheaf.ofModules π M) 𝒰) :
    LinearMap.ker (dCochain π 𝒰.U M 1) :=
  ⟨allPairsCochain π 𝒰 M z.1, dCochain_allPairsCochain π 𝒰 M z⟩

lemma restrictIncreasingCochain_allPairsCocycle
    (z : allPairsCocycles (OModulePresheaf.ofModules π M) 𝒰) :
    (restrictIncreasingCochain π 𝒰 M).f 1 (allPairsCochain π 𝒰 M z.1) =
      (alternatingEquiv (OModulePresheaf.ofModules π M) 𝒰 z).val := by
  funext s
  rw [restrictIncreasingCochain_f_apply, alternatingEquiv_apply_coe]
  rfl

private lemma increasingCycle_mem_ker (c : (cechCochainComplex π 𝒰 M).cycles 1) :
    (cechCochainComplex π 𝒰 M).iCycles 1 c ∈
      LinearMap.ker ((OModulePresheaf.ofModules π M).d 𝒰 1) := by
  rw [LinearMap.mem_ker]
  have h := congrArg (fun f => f c) ((cechCochainComplex π 𝒰 M).iCycles_d 1 2)
  exact h

private lemma cechHomologyOneEquiv_homologyπ (c : (cechCochainComplex π 𝒰 M).cycles 1) :
    cechHomologyOneEquiv π 𝒰 M ((cechCochainComplex π 𝒰 M).homologyπ 1 c) =
      Submodule.mkQ _ ⟨_, increasingCycle_mem_ker π 𝒰 M c⟩ := by
  let K := cechCochainComplex π 𝒰 M
  let F := OModulePresheaf.ofModules π M
  let S := ModuleCat.shortComplexOfCompEqZero (F.d 𝒰 0) (F.d 𝒰 1)
    (OModulePresheaf.d_comp_d F 𝒰 0)
  let e : K.sc' 0 1 2 ≅ S :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp only [Iso.refl_hom]; exact
        (CochainComplex.of_d (V := ModuleCat.{u} R)
          (fun i => ModuleCat.of R (F.cochain 𝒰 i))
          (fun i => ModuleCat.ofHom (F.d 𝒰 i)) 0).symm)
      (by simp only [Iso.refl_hom]; exact
        (CochainComplex.of_d (V := ModuleCat.{u} R)
          (fun i => ModuleCat.of R (F.cochain 𝒰 i))
          (fun i => ModuleCat.ofHom (F.d 𝒰 i)) 1).symm)
  let b := K.cyclesIsoSc' 0 1 2 (by simp) (by simp)
  let d := ShortComplex.cyclesMap e.hom
  have hc : S.moduleCatCyclesIso.hom (d (b.hom c)) =
      ⟨K.iCycles 1 c, increasingCycle_mem_ker π 𝒰 M c⟩ := by
    apply Subtype.ext
    change (S.moduleCatCyclesIso.hom ≫ S.moduleCatLeftHomologyData.i) (d (b.hom c)) = _
    rw [ShortComplex.moduleCatCyclesIso_hom_i, ← ConcreteCategory.comp_apply,
      ShortComplex.cyclesMap_i]
    change (K.sc' 0 1 2).iCycles (b.hom c) = K.iCycles 1 c
    exact congrArg (fun f => f c)
      (HomologicalComplex.cyclesIsoSc'_hom_iCycles K 0 1 2 (by simp) (by simp))
  let q := Submodule.quotEquivOfEq _ _ (LinearMap.range_codRestrict
    ((F.d 𝒰 1).ker) (F.d 𝒰 0) (fun x => LinearMap.mem_ker.mpr
      (congrArg (fun f : F.cochain 𝒰 0 →ₗ[R] F.cochain 𝒰 2 => f x)
        (OModulePresheaf.d_comp_d F 𝒰 0))))
  change q ((K.homologyπ 1 ≫ (K.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom ≫
    ShortComplex.homologyMap e.hom ≫ S.moduleCatHomologyIso.hom) c) = _
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc, ShortComplex.homologyπ_naturality_assoc,
    ShortComplex.π_moduleCatCyclesIso_hom]
  simp only [ConcreteCategory.comp_apply]
  change q (S.moduleCatLeftHomologyData.π (S.moduleCatCyclesIso.hom (d (b.hom c)))) = _
  rw [hc]
  rfl

variable [IsSeparated π] [M.IsQuasicoherent]

/-- The normalized all-pairs class agrees with the class in the all-sequence complex,
after both comparisons to actual cohomology. -/
theorem cohomologyIso_allPairsCocycle
    (z : allPairsCocycles (OModulePresheaf.ofModules π M) 𝒰) :
    (cohomologyIso π 𝒰.U M 𝒰.iSup_eq_top 𝒰.isAffineOpen 1).hom
        (classMap π 𝒰.U M 0 (allPairsCocycle π 𝒰 M z)) =
      allPairsH1Map π 𝒰 M z := by
  let c := cyclesOfKer π 𝒰.U M 0 (allPairsCocycle π 𝒰 M z)
  let g := restrictIncreasingCochain π 𝒰 M
  let c' := HomologicalComplex.cyclesMap g 1 c
  have hz : (cechCochainComplex π 𝒰 M).iCycles 1 c' =
      (alternatingEquiv (OModulePresheaf.ofModules π M) 𝒰 z).val := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i,
      ConcreteCategory.comp_apply, cyclesOfKer_i]
    exact restrictIncreasingCochain_allPairsCocycle π 𝒰 M z
  have hq : cechHomologyOneEquiv π 𝒰 M ((cechCochainComplex π 𝒰 M).homologyπ 1 c') =
      allPairsH1EquivHSucc (OModulePresheaf.ofModules π M) 𝒰 (Submodule.mkQ _ z) := by
    rw [cechHomologyOneEquiv_homologyπ]
    change Submodule.mkQ _ ⟨_, increasingCycle_mem_ker π 𝒰 M c'⟩ =
      Submodule.mkQ _ (alternatingEquiv (OModulePresheaf.ofModules π M) 𝒰 z)
    exact congrArg (Submodule.mkQ _) (Subtype.ext hz)
  have hc : HomologicalComplex.homologyMap g 1 ((cochainComplex π 𝒰.U M).homologyπ 1 c) =
      (cechCochainComplex π 𝒰 M).homologyπ 1 c' := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality]
    rfl
  rw [← cohomologyIso_restrictIncreasing, ConcreteCategory.comp_apply, classMap_apply]
  change (cechCohomologyIso π 𝒰 M 1).hom
      (HomologicalComplex.homologyMap g 1 ((cochainComplex π 𝒰.U M).homologyπ 1 c)) =
    (cechCohomologyIso π 𝒰 M 1).hom ((cechHomologyOneEquiv π 𝒰 M).symm
      (allPairsH1EquivHSucc (OModulePresheaf.ofModules π M) 𝒰 (Submodule.mkQ _ z)))
  rw [hc, ← hq, LinearEquiv.symm_apply_apply]

end Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq
