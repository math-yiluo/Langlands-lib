import Langlands.BaseChange.TwistedCharacter.CyclicAssociatedCentralizerAlgebras
import Langlands.GroupScheme.RestrictedAffinePointEndomorphism
import Langlands.GroupScheme.Torus.RelativeReductive
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerSchemeModel
import Langlands.Shimura.PEL.HarrisKottwitzRegularCentralizerTorus
import Langlands.Shimura.PEL.HarrisKottwitzRegularNormCentralizer
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularFibreSumsComparison
import Langlands.Shimura.Unitary.KottwitzRegularCentralizerTorus
import Langlands.Shimura.Unitary.KottwitzSplitChartCentralizer

/-! # Affine test points of regular local centralizers -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.BaseChange Langlands.CentralSimple Langlands.Global Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzDual Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.KottwitzGlobal

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

open private pointConjugation exists_regularCentralizerNormMap
  regularCentralizerNormMap_range regularCentralizerNormMap_involution
  similitudeMap_injective exists_similitudeMap_eq from
  Langlands.Shimura.PEL.HarrisKottwitzRegularNormCentralizer

section ScalarExtension

variable {A B L : Type} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B] [Field L] [Algebra ℚ L]
  (F : L ⊗[ℚ] B →ₐ[L] L ⊗[ℚ] A)
  (R : Type) [CommRing R] [Algebra ℚ R] [Algebra L R] [IsScalarTower ℚ L R]

private def centralizerMapOn : R ⊗[ℚ] B →ₐ[R] R ⊗[ℚ] A :=
  (baseChangeTowerEquiv ℚ L R A).symm.toAlgHom.comp
    ((Algebra.TensorProduct.lTensor R F).comp (baseChangeTowerEquiv ℚ L R B).toAlgHom)

private theorem centralizerMapOn_tmul (r : R) (b : B) :
    centralizerMapOn F R (r ⊗ₜ[ℚ] b) =
      (baseChangeTowerEquiv ℚ L R A).symm (r ⊗ₜ[L] F (1 ⊗ₜ[ℚ] b)) := rfl

private theorem centralizerMapOn_tmul' (r : R) (b : L ⊗[ℚ] B) :
    centralizerMapOn F R ((baseChangeTowerEquiv ℚ L R B).symm (r ⊗ₜ[L] b)) =
      (baseChangeTowerEquiv ℚ L R A).symm (r ⊗ₜ[L] F b) := by
  simp only [centralizerMapOn, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  rfl

private theorem towerSymm_one_tmul (a : L ⊗[ℚ] A) :
    (baseChangeTowerEquiv ℚ L R A).symm ((1 : R) ⊗ₜ[L] a) =
      changeCoefficients (IsScalarTower.toAlgHom ℚ L R) a := by
  induction a using TensorProduct.inductionOn with
  | tmul l v =>
    simp only [baseChangeTowerEquiv_symm_tmul, changeCoefficients_tmul, Algebra.smul_def,
      mul_one, IsScalarTower.coe_toAlgHom']
  | add v z hv hz => simp only [TensorProduct.tmul_add, map_add, hv, hz]

private theorem centralizerMapOn_changeCoefficients (b : L ⊗[ℚ] B) :
    centralizerMapOn F R (changeCoefficients (IsScalarTower.toAlgHom ℚ L R) b) =
      changeCoefficients (IsScalarTower.toAlgHom ℚ L R) (F b) := by
  rw [← towerSymm_one_tmul R b, centralizerMapOn_tmul', towerSymm_one_tmul]

private theorem centralizerMapOn_naturality
    {S : Type} [CommRing S] [Algebra ℚ S] [Algebra L S] [IsScalarTower ℚ L S]
    (f : R →ₐ[L] S) (x : R ⊗[ℚ] B) :
    changeCoefficients (f.restrictScalars ℚ) (centralizerMapOn F R x) =
      centralizerMapOn F S (changeCoefficients (f.restrictScalars ℚ) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r b =>
    rw [centralizerMapOn_tmul, changeCoefficients_tmul, centralizerMapOn_tmul]
    generalize F (1 ⊗ₜ[ℚ] b) = z
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      simp only [baseChangeTowerEquiv_symm_tmul, changeCoefficients_tmul,
        AlgHom.restrictScalars_apply]
      exact congrArg (· ⊗ₜ[ℚ] v) (f.toLinearMap.map_smul a r)
    | add z₁ z₂ h₁ h₂ =>
      simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]

private theorem centralizerMapOn_involution (σ : AlgebraInvolution ℚ A)
    (τ : AlgebraInvolution ℚ B) (hF : ∀ b, F (τ.baseChange L b) = σ.baseChange L (F b))
    (x : R ⊗[ℚ] B) :
    centralizerMapOn F R (τ.baseChange R x) = σ.baseChange R (centralizerMapOn F R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r b =>
    change centralizerMapOn F R (r ⊗ₜ[ℚ] τ b) = _
    rw [centralizerMapOn_tmul, centralizerMapOn_tmul]
    have h := hF ((1 : L) ⊗ₜ[ℚ] b)
    change F ((1 : L) ⊗ₜ[ℚ] τ b) = _ at h
    rw [h]
    apply (baseChangeTowerEquiv ℚ L R A).injective
    rw [baseChangeTowerEquiv_involution, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rfl
  | add x₁ x₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]

private theorem centralizerMapOn_range (hI : Function.Injective F)
    (a : L ⊗[ℚ] A) (ha : F.range = Subalgebra.centralizer L {a}) :
    Function.Injective (centralizerMapOn F R) ∧
      (centralizerMapOn F R).range =
        Subalgebra.centralizer R {changeCoefficients (IsScalarTower.toAlgHom ℚ L R) a} := by
  let w := baseChangeTowerEquiv ℚ L R A
  let e := (AlgEquiv.ofInjective F hI).trans (Subalgebra.equivOfEq _ _ ha)
  let g := (baseChangeTowerEquiv ℚ L R B).trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans
      ((baseChangeElementCentralizer R a).trans
        ((elementCentralizerCongr w.symm ((1 : R) ⊗ₜ[L] a)).trans
          (Subalgebra.equivOfEq _ _ (by rw [show w.symm ((1 : R) ⊗ₜ[L] a) = _ from
            towerSymm_one_tmul R a])))))
  have hg (x : R ⊗[ℚ] B) : (g x).val = centralizerMapOn F R x := by
    obtain ⟨y, rfl⟩ := (baseChangeTowerEquiv ℚ L R B).symm.surjective x
    induction y using TensorProduct.inductionOn with
    | tmul r b =>
      rw [centralizerMapOn_tmul']
      simp [g, w, e, baseChangeElementCentralizer_val, AlgEquiv.ofInjective_apply]
    | add y z hy hz => simp only [map_add, Subalgebra.coe_add, hy, hz]
  refine ⟨fun x y h => g.injective (Subtype.ext ((hg x).trans (h.trans (hg y).symm))), ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change centralizerMapOn F R y ∈ _
    rw [← hg y]
    exact (g y).property
  · intro hx
    obtain ⟨y, hy⟩ := g.surjective ⟨x, hx⟩
    exact ⟨y, (hg y).symm.trans (congrArg Subtype.val hy)⟩

variable (σ : AlgebraInvolution ℚ A) (τ : AlgebraInvolution ℚ B)
  (hF : ∀ b, F (τ.baseChange L b) = σ.baseChange L (F b))

private def centralizerPointsMapOn : τ.Points R →* σ.Points R :=
  (τ.baseChange R).map (σ.baseChange R) (centralizerMapOn F R).toRingHom (RingHom.id R)
    (centralizerMapOn_involution F R σ τ hF) (centralizerMapOn F R).commutes

private theorem centralizerPointsMapOn_naturality
    {S : Type} [CommRing S] [Algebra ℚ S] [Algebra L S] [IsScalarTower ℚ L S]
    (f : R →ₐ[L] S) (x : τ.Points R) :
    σ.pointsMap (f.restrictScalars ℚ) (centralizerPointsMapOn F R σ τ hF x) =
      centralizerPointsMapOn F S σ τ hF (τ.pointsMap (f.restrictScalars ℚ) x) := by
  apply Subtype.ext
  exact Prod.ext (Units.ext (centralizerMapOn_naturality F R f (x.1.1 : R ⊗[ℚ] B))) rfl

private theorem centralizerPointsMapOn_injective (hI : Function.Injective (centralizerMapOn F R)) :
    Function.Injective (centralizerPointsMapOn F R σ τ hF) :=
  similitudeMap_injective (τ.baseChange R) (σ.baseChange R) (centralizerMapOn F R)
    (centralizerMapOn_involution F R σ τ hF) hI

private theorem centralizerPointsMapOn_range (hI : Function.Injective (centralizerMapOn F R))
    (a : σ.Points R)
    (ha : (centralizerMapOn F R).range = Subalgebra.centralizer R {(a.1.1 : R ⊗[ℚ] A)})
    (x : σ.Points R) :
    x ∈ Set.range (centralizerPointsMapOn F R σ τ hF) ↔ Commute a x := by
  have hmem (z : R ⊗[ℚ] A) :
      z ∈ (centralizerMapOn F R).range ↔ Commute (a.1.1 : R ⊗[ℚ] A) z := by
    rw [ha]
    simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
      Commute, SemiconjBy]
  constructor
  · rintro ⟨u, rfl⟩
    apply Subtype.ext
    refine Prod.ext (Units.ext ?_) (mul_comm _ _)
    exact (hmem _).mp ⟨(u.1.1 : R ⊗[ℚ] B), rfl⟩
  · intro hx
    have hc : Commute (a.1.1 : R ⊗[ℚ] A) (x.1.1 : R ⊗[ℚ] A) :=
      congrArg (fun z : σ.Points R => (z.1.1 : R ⊗[ℚ] A)) hx.eq
    exact exists_similitudeMap_eq (τ.baseChange R) (σ.baseChange R) (centralizerMapOn F R)
      (centralizerMapOn_involution F R σ τ hF) hI x
      ((hmem _).mpr hc) ((hmem _).mpr (Commute.units_inv_right_iff.mpr hc))

end ScalarExtension

section Semilinear

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}

local notation "σ" => D.rationalInvolution
local notation "B" gamma:max => (σ).similitudeCentralizerAlgebra gamma
local notation "τ" gamma:max => (σ).similitudeCentralizerInvolution gamma

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem centralizerPointsMapOn_twist {gamma : (σ).similitudes}
    {L : Type} [Field L] [Algebra ℚ L]
    {R : Type} [CommRing R] [Algebra ℚ R] [Algebra L R] [IsScalarTower ℚ L R]
    (F : L ⊗[ℚ] B gamma →ₐ[L] L ⊗[ℚ] A)
    (hF : ∀ b, F ((τ gamma).baseChange L b) = (σ).baseChange L (F b))
    (φ : L →ₐ[ℚ] L) (ψ : R →ₐ[ℚ] R)
    (hψ : ψ.comp (IsScalarTower.toAlgHom ℚ L R) =
      (IsScalarTower.toAlgHom ℚ L R).comp φ)
    (δ : (σ).Points L)
    (hφ : ∀ z, pointConjugation (D := D) δ (changeCoefficients φ (F z)) =
      F (changeCoefficients φ z))
    (z : (τ gamma).Points R) :
    let d := (σ).pointsMap (IsScalarTower.toAlgHom ℚ L R) δ
    let f := centralizerPointsMapOn F R σ (τ gamma) hF
    d * (σ).pointsMap ψ (f z) * d⁻¹ = f ((τ gamma).pointsMap ψ z) := by
  let i := IsScalarTower.toAlgHom ℚ L R
  let d := (σ).pointsMap i δ
  have hψi {U : Type} [Ring U] [Algebra ℚ U] (x : L ⊗[ℚ] U) :
      changeCoefficients ψ (changeCoefficients i x) =
        changeCoefficients i (changeCoefficients φ x) := by
    change ((changeCoefficients ψ).comp (changeCoefficients i)) x =
      ((changeCoefficients i).comp (changeCoefficients φ)) x
    rw [← changeCoefficients_comp, hψ, changeCoefficients_comp]
  have hc (x : L ⊗[ℚ] A) :
      pointConjugation (D := D) d (changeCoefficients i x) =
        changeCoefficients i (pointConjugation (D := D) δ x) := by
    change changeCoefficients i (δ.1.1 : L ⊗[ℚ] A) * changeCoefficients i x *
        changeCoefficients i ((δ⁻¹).1.1 : L ⊗[ℚ] A) =
      changeCoefficients i ((δ.1.1 : L ⊗[ℚ] A) * x * ((δ⁻¹).1.1 : L ⊗[ℚ] A))
    rw [_root_.map_mul, _root_.map_mul]
  have h_one (b : B gamma) :
      pointConjugation (D := D) d (changeCoefficients ψ (centralizerMapOn F R (1 ⊗ₜ[ℚ] b))) =
        centralizerMapOn F R (changeCoefficients ψ (1 ⊗ₜ[ℚ] b)) := by
    have hb : changeCoefficients i ((1 : L) ⊗ₜ[ℚ] b) = (1 : R) ⊗ₜ[ℚ] b := by
      rw [changeCoefficients_tmul, _root_.map_one]
    rw [← hb, centralizerMapOn_changeCoefficients, hψi, hc, hφ, hψi,
      centralizerMapOn_changeCoefficients]
  have ht (x : R ⊗[ℚ] B gamma) :
      pointConjugation (D := D) d (changeCoefficients ψ (centralizerMapOn F R x)) =
        centralizerMapOn F R (changeCoefficients ψ x) := by
    have factor (r : R) (b : B gamma) : r ⊗ₜ[ℚ] b =
        algebraMap R (R ⊗[ℚ] B gamma) r * (1 ⊗ₜ[ℚ] b) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.algebraMap_self_apply, mul_one, one_mul]
    induction x using TensorProduct.inductionOn with
    | tmul r b =>
      change _ = centralizerMapOn F R (ψ r ⊗ₜ[ℚ] b)
      rw [factor r b, factor (ψ r) b]
      simp only [_root_.map_mul, AlgHom.commutes, AlgEquiv.commutes,
        changeCoefficients_scalar, h_one b, changeCoefficients_tmul, _root_.map_one]
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
  apply Subtype.ext
  refine Prod.ext (Units.ext (ht (z.1.1 : R ⊗[ℚ] B gamma))) (Units.ext ?_)
  change (d.1.2 : R) * ψ (z.1.2 : R) * ((d.1.2⁻¹ : Rˣ) : R) = ψ (z.1.2 : R)
  rw [mul_comm (d.1.2 : R), mul_assoc, Units.mul_inv, mul_one]

end Semilinear

section AffineTests

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {p : ℕ} [Fact p.Prime] {gamma : D.rationalInvolution.similitudes}

local notation "σ" => D.rationalInvolution
local notation "B" => (σ).similitudeCentralizerAlgebra gamma
local notation "τ" => (σ).similitudeCentralizerInvolution gamma
local notation "Fp" => BaseField p
local notation "Test" => CommAlgCat (CommRingCat.of Fp)

private def ordinaryCentralizerPointsEquiv (x : LocalPoints D.toSecondKindInvolution
    (rationalPrimePlace p)) (F : Fp ⊗[ℚ] B →ₐ[Fp] Fp ⊗[ℚ] A)
    (hF : ∀ b, F ((τ).baseChange Fp b) = (σ).baseChange Fp (F b))
    (hI : Function.Injective F)
    (hRange : F.range = Subalgebra.centralizer Fp {(x.1.1 : Fp ⊗[ℚ] A)})
    (R : Test) :
    (τ).Points (Fp ⊗[Fp] R) ≃* centralizerOn (p := p) (AlgHom.id Fp Fp) x R := by
  let S := Fp ⊗[Fp] R
  let f := centralizerPointsMapOn F S σ τ hF
  have ⟨hi, hr⟩ := centralizerMapOn_range F S hI _ hRange
  have hm (z : (σ).Points S) : z ∈ Set.range f ↔
      z ∈ centralizerOn (p := p) (AlgHom.id Fp Fp) x R := by
    rw [mem_centralizerOn_id_iff]
    exact (centralizerPointsMapOn_range F S σ τ hF hi (basePointsMap S x) hr z).trans
      Commute.symm_iff
  let g := f.codRestrict _ fun z => (hm _).mp ⟨z, rfl⟩
  refine MulEquiv.ofBijective g ⟨fun _ _ h => centralizerPointsMapOn_injective F S σ τ hF hi
    (congrArg Subtype.val h), ?_⟩
  intro z
  obtain ⟨u, hu⟩ := (hm z.val).mpr z.property
  exact ⟨u, Subtype.ext hu⟩

attribute [local instance] extensionAlgebraInst extensionScalarTowerInst

variable {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  (T : TestDatum.{0, 0, 0, 0} c θ nfun j)

local notation "L" => T.extension.field.Carrier
local notation "φ" => T.extensionFrobenius.restrictScalars ℚ

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

private def twistedCentralizerPointsEquiv (δ : T.ExtensionPoints)
    (F : L ⊗[ℚ] B →ₐ[L] L ⊗[ℚ] A)
    (hF : ∀ b, F ((τ).baseChange L b) = (σ).baseChange L (F b))
    (hI : Function.Injective F)
    (hRange : F.range = Subalgebra.centralizer L {((T.norm δ).1.1 : L ⊗[ℚ] A)})
    (hφ : ∀ z, pointConjugation (D := D) δ (changeCoefficients φ (F z)) =
      F (changeCoefficients φ z))
    (R : Test) :
    (τ).Points (Fp ⊗[Fp] R) ≃* centralizerOn (p := p) T.extensionFrobenius δ R := by
  let S := L ⊗[Fp] R
  let i := (testInclusion T R).restrictScalars ℚ
  let b := (testBaseMap T R).restrictScalars ℚ
  let ψ := (testFrobenius T R).restrictScalars ℚ
  let d := (σ).pointsMap i δ
  let a := (σ).pointsMap i (T.norm δ)
  let f := centralizerPointsMapOn F S σ τ hF
  have ⟨hi, hr⟩ := centralizerMapOn_range F S hI _ hRange
  have hψ : ψ.comp i = i.comp φ := by
    ext t
    exact DFunLike.congr_fun (testFrobenius_comp_testInclusion T R) t
  have hf (u : (τ).Points S) :
      d * (σ).pointsMap ψ (f u) * d⁻¹ = f ((τ).pointsMap ψ u) :=
    centralizerPointsMapOn_twist F hF φ ψ hψ δ hφ u
  have hn : iteratedNorm ((σ).pointsMap ψ) (localDegree p θ nfun * j) d = a :=
    (testInclusion_norm (D := T) (R := R) δ).symm
  have hfixed (u : (σ).Points S) :
      u ∈ centralizerOn (p := p) T.extensionFrobenius δ R ↔
        d * (σ).pointsMap ψ u * d⁻¹ = u := by
    change u⁻¹ * d * (σ).pointsMap ψ u = d ↔ _
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  let g := (f.comp ((τ).pointsMap b)).codRestrict
    (centralizerOn (p := p) T.extensionFrobenius δ R) fun u => by
      apply (hfixed _).mpr
      rw [MonoidHom.comp_apply, hf, pointsMap_apply_apply]
      change f ((τ).pointsMap (((testFrobenius T R).comp (testBaseMap T R)).restrictScalars ℚ) u) = _
      rw [testFrobenius_comp_testBaseMap]
  have hfI : Function.Injective f := centralizerPointsMapOn_injective F S σ τ hF hi
  refine MulEquiv.ofBijective g ⟨fun _ _ h =>
    (τ).pointsMap_injective (testBaseMap_injective T R) (hfI (congrArg Subtype.val h)), ?_⟩
  intro z
  have hz : z.val⁻¹ * d * (σ).pointsMap ψ z.val = d := z.property
  have hzN := iteratedNorm_twistedConj ((σ).pointsMap ψ) (localDegree p θ nfun * j) z.val d
  rw [hz, hn, pointsMap_iterate_eq_self σ ψ _ (testFrobenius_iterate T R)] at hzN
  have hc : Commute a z.val := calc
    a * z.val = z.val * (z.val⁻¹ * a * z.val) := by group
    _ = z.val * a := by rw [← hzN]
  obtain ⟨u, hu⟩ := (centralizerPointsMapOn_range F S σ τ hF hi a hr z.val).mpr hc
  have hfu : f u = z.val := hu
  have hfix : (τ).pointsMap ψ u = u := hfI (by rw [← hf, hfu]; exact (hfixed _).mp z.property)
  obtain ⟨v, hv⟩ := (τ).exists_pointsMap_eq_of_fixed («ι» := b) (testBaseMap_injective T R)
    ψ (testFrobenius_fixed T R) u hfix
  exact ⟨v, Subtype.ext ((congrArg f hv).trans hfu)⟩

private def localCentralizerGroup :
    GroupScheme (Spec (CommRingCat.of Fp)) :=
  (GroupScheme.baseChange (Spec.algebraMap ℚ (CommAlgCat.of ℚ Fp))).obj
    (Langlands.Shimura.PEL.KottwitzPointCount.rationalCentralizer D gamma).group

private def testTensorCoefficients (R : Test) :
    RestrictedAffinePoints.res (CommAlgCat.of ℚ Fp) R ≃ₐ[ℚ] Fp ⊗[Fp] R := by
  letI : Algebra ℚ R := Algebra.compHom R (algebraMap ℚ Fp)
  letI : IsScalarTower ℚ Fp R := IsScalarTower.of_algebraMap_eq' rfl
  exact (Algebra.TensorProduct.lid Fp R).symm.restrictScalars ℚ

private def localCentralizerTestEquiv (R : Test) :
    (localCentralizerGroup (p := p) (gamma := gamma)).affinePoints R ≃* (τ).Points (Fp ⊗[Fp] R) :=
  let F := CommAlgCat.of (CommRingCat.of ℚ) Fp
  let G := (Langlands.Shimura.PEL.KottwitzPointCount.rationalCentralizer D gamma).group
  ((RestrictedAffinePoints.pointsEquiv F G R).trans
    (rationalCentralizerAffinePointsEquiv D gamma (RestrictedAffinePoints.res F R))).trans
    ((τ).pointsEquiv (testTensorCoefficients R))

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
private theorem localCentralizerTestEquiv_naturality {R R' : Test} (f : R ⟶ R')
    (z : (localCentralizerGroup (gamma := gamma)).affinePoints R) :
    localCentralizerTestEquiv (gamma := gamma) R'
      ((localCentralizerGroup (gamma := gamma)).affinePointMap f z) =
      (τ).pointsMap ((Algebra.TensorProduct.map (AlgHom.id Fp Fp) f.hom).restrictScalars ℚ)
        (localCentralizerTestEquiv (gamma := gamma) R z) := by
  let F := CommAlgCat.of (CommRingCat.of ℚ) Fp
  let G := (Langlands.Shimura.PEL.KottwitzPointCount.rationalCentralizer D gamma).group
  have h :
      RestrictedAffinePoints.pointsEquiv F G R'
          ((localCentralizerGroup (gamma := gamma)).affinePointMap f z) =
        G.affinePointMap (RestrictedAffinePoints.resHom F f)
          (RestrictedAffinePoints.pointsEquiv F G R z) := by
    obtain ⟨u, rfl⟩ := (RestrictedAffinePoints.pointsEquiv F G R).symm.surjective z
    change RestrictedAffinePoints.pointsEquiv F G R'
      (((GroupScheme.baseChange (Spec.algebraMap ℚ F)).obj G).affinePointMap f
        ((RestrictedAffinePoints.pointsEquiv F G R).symm u)) = _
    rw [RestrictedAffinePoints.pointsEquiv_symm_naturality, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
  change (τ).pointsMap (testTensorCoefficients R').toAlgHom
      (rationalCentralizerAffinePointsEquiv D gamma (RestrictedAffinePoints.res F R')
        (RestrictedAffinePoints.pointsEquiv F G R'
          ((localCentralizerGroup (gamma := gamma)).affinePointMap f z))) =
    (τ).pointsMap ((Algebra.TensorProduct.map (AlgHom.id Fp Fp) f.hom).restrictScalars ℚ)
      ((τ).pointsMap (testTensorCoefficients R).toAlgHom
        (rationalCentralizerAffinePointsEquiv D gamma (RestrictedAffinePoints.res F R)
          (RestrictedAffinePoints.pointsEquiv F G R z)))
  rw [h, rationalCentralizerAffinePointsEquiv_naturality, pointsMap_apply_apply,
    pointsMap_apply_apply]
  rfl

private def centralizerModelOfTestEquiv {M : Type} [Field M] [Algebra ℚ M] [Algebra Fp M]
    [IsScalarTower ℚ Fp M] {ϕ : M →ₐ[Fp] M} {x : (σ).Points M}
    (htorus : IsTorus (localCentralizerGroup (p := p) (gamma := gamma)))
    (P : ∀ R : Test, (τ).Points (Fp ⊗[Fp] R) ≃* centralizerOn (p := p) ϕ x R)
    (hP : ∀ {R R' : Test} (f : R ⟶ R') (z : (τ).Points (Fp ⊗[Fp] R)),
      (P R' ((τ).pointsMap
        ((Algebra.TensorProduct.map (AlgHom.id Fp Fp) f.hom).restrictScalars ℚ) z)).val =
        (σ).pointsMap ((Algebra.TensorProduct.map (AlgHom.id Fp M) f.hom).restrictScalars ℚ)
          (P R z).val) :
    CentralizerModel (p := p) ϕ x where
  group := localCentralizerGroup (gamma := gamma)
  affine := by
    let := RelativeTorus.IsTorus.isAffineHom htorus.isRelativeTorus
    exact isAffine_of_isAffineHom (localCentralizerGroup (p := p) (gamma := gamma)).X.hom
  reductive := htorus.isConnectedReductive_of_fieldSplitting
  points R := (localCentralizerTestEquiv R).trans (P R)
  naturality {R R'} f z := by
    change (P R' (localCentralizerTestEquiv (gamma := gamma) R'
      ((localCentralizerGroup (gamma := gamma)).affinePointMap f z))).val = _
    rw [localCentralizerTestEquiv_naturality, hP]
    rfl

omit [Module.Finite ℚ A] in
private theorem ordinaryCentralizerPointsEquiv_naturality
    (x : LocalPoints D.toSecondKindInvolution (rationalPrimePlace p))
    (F : Fp ⊗[ℚ] B →ₐ[Fp] Fp ⊗[ℚ] A)
    (hF : ∀ b, F ((τ).baseChange Fp b) = (σ).baseChange Fp (F b))
    (hI : Function.Injective F)
    (hRange : F.range = Subalgebra.centralizer Fp {(x.1.1 : Fp ⊗[ℚ] A)})
    {R R' : Test} (f : R ⟶ R') (z : (τ).Points (Fp ⊗[Fp] R)) :
    (ordinaryCentralizerPointsEquiv x F hF hI hRange R'
      ((τ).pointsMap ((Algebra.TensorProduct.map (AlgHom.id Fp Fp) f.hom).restrictScalars ℚ) z)).val =
      (σ).pointsMap ((Algebra.TensorProduct.map (AlgHom.id Fp Fp) f.hom).restrictScalars ℚ)
        (ordinaryCentralizerPointsEquiv x F hF hI hRange R z).val :=
  (centralizerPointsMapOn_naturality F (Fp ⊗[Fp] R) σ τ hF
    (Algebra.TensorProduct.map (AlgHom.id Fp Fp) f.hom) z).symm

omit [Module.Finite ℚ A] in
private theorem twistedCentralizerPointsEquiv_naturality (δ : T.ExtensionPoints)
    (F : L ⊗[ℚ] B →ₐ[L] L ⊗[ℚ] A)
    (hF : ∀ b, F ((τ).baseChange L b) = (σ).baseChange L (F b))
    (hI : Function.Injective F)
    (hRange : F.range = Subalgebra.centralizer L {((T.norm δ).1.1 : L ⊗[ℚ] A)})
    (hφ : ∀ z, pointConjugation (D := D) δ (changeCoefficients φ (F z)) =
      F (changeCoefficients φ z))
    {R R' : Test} (f : R ⟶ R') (z : (τ).Points (Fp ⊗[Fp] R)) :
    (twistedCentralizerPointsEquiv T δ F hF hI hRange hφ R'
      ((τ).pointsMap ((Algebra.TensorProduct.map (AlgHom.id Fp Fp) f.hom).restrictScalars ℚ) z)).val =
      (σ).pointsMap ((Algebra.TensorProduct.map (AlgHom.id Fp L) f.hom).restrictScalars ℚ)
        (twistedCentralizerPointsEquiv T δ F hF hI hRange hφ R z).val := by
  let fL := Algebra.TensorProduct.map (AlgHom.id L L) f.hom
  let fF := Algebra.TensorProduct.map (AlgHom.id Fp Fp) f.hom
  have hB : (τ).pointsMap (fL.restrictScalars ℚ)
      ((τ).pointsMap ((testBaseMap T R).restrictScalars ℚ) z) =
        (τ).pointsMap ((testBaseMap T R').restrictScalars ℚ)
          ((τ).pointsMap (fF.restrictScalars ℚ) z) := by
    change (τ).pointsMap ((Algebra.TensorProduct.map (AlgHom.id Fp L) f.hom).restrictScalars ℚ)
      ((τ).pointsMap ((testBaseMap T R).restrictScalars ℚ) z) = _
    simp only [pointsMap_apply_apply]
    change (τ).pointsMap (((Algebra.TensorProduct.map (AlgHom.id Fp L) f.hom).comp
        (testBaseMap T R)).restrictScalars ℚ) z =
      (τ).pointsMap (((testBaseMap T R').comp fF).restrictScalars ℚ) z
    rw [tensorMap_comp_testBaseMap]
  change centralizerPointsMapOn F (L ⊗[Fp] R') σ τ hF
      ((τ).pointsMap ((testBaseMap T R').restrictScalars ℚ)
        ((τ).pointsMap (fF.restrictScalars ℚ) z)) =
    (σ).pointsMap (fL.restrictScalars ℚ)
      (centralizerPointsMapOn F (L ⊗[Fp] R) σ τ hF
        ((τ).pointsMap ((testBaseMap T R).restrictScalars ℚ) z))
  rw [centralizerPointsMapOn_naturality, hB]

end AffineTests

/-- The ordinary and twisted centralizers in a regular matching fibre admit models
that are étale inner forms of a single quasi-split group over the base field. -/
def RegularFibreInnerFormModelsOfDivisionStatement {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E] [Field K] [NumberField K]
    [IsTotallyComplex K] [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
    [Algebra E A] [Algebra K A] [IsScalarTower E K A] [Algebra ℚ A]
    [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (_C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    {p : ℕ} [Fact p.Prime] {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
    (T : TestDatum.{0, 0, 0, 0} c θ nfun j) : Prop :=
  D.IsDivision → ∀ gamma, IsRegularRational D gamma →
    RegularFibreInnerFormModels T (D.rationalInvolution.diagonalPoints (BaseField p) gamma)

section Models

attribute [local instance] extensionAlgebraInst extensionScalarTowerInst

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {p : ℕ} [Fact p.Prime] {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  (T : TestDatum.{0, 0, 0, 0} c θ nfun j)

local notation "σ" => D.rationalInvolution
local notation "Fp" => BaseField p
local notation "L" => T.extension.field.Carrier
local notation "φ" => T.extensionFrobenius.restrictScalars ℚ

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

/-- Base change the rational centralizer torus and identify its affine points
with the ordinary and twisted centralizer points throughout the matching fibre. -/
theorem regularFibreInnerFormModels_of_division :
    RegularFibreInnerFormModelsOfDivisionStatement D C T := by
  classical
  intro hD gamma hreg
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  let G := localCentralizerGroup (p := p) (gamma := gamma)
  have htorus : IsTorus G := (regularRationalCentralizerTorus D C gamma hreg).baseChange
  let : IsCommMonObj G.X := htorus.isCommMonObj
  let q := QuasiSplitCentralizer.ofGroup G
    (isQuasiSplit_of_commutative G htorus.isConnectedReductive_of_fieldSplitting)
  let x₀ : LocalPoints D.toSecondKindInvolution (rationalPrimePlace p) :=
    (σ).diagonalPoints Fp gamma
  have hdiag : baseGeometricPoints x₀ =
      (σ).diagonalPoints (PadicAlgCl p) gamma := (σ).pointsMap_diagonalPoints _ _
  let X := {x : LocalPoints D.toSecondKindInvolution (rationalPrimePlace p) //
    IsStablyConjugate x₀ x}
  let Y := {δ : T.ExtensionPoints // T.IsNormOf x₀ δ}
  have ho (x : X) : ∃ I : CentralizerModel (p := p) (AlgHom.id Fp Fp) x.val,
      I.group = G := by
    obtain ⟨g, hg⟩ := x.property
    have hg' : g * (σ).diagonalPoints (PadicAlgCl p) gamma * g⁻¹ =
        (σ).pointsMap (baseEmbedding p) x.val := by
      change _ = baseGeometricPoints x.val
      rw [← hdiag, ← hg]
      group
    obtain ⟨F, hF, _⟩ := exists_regularCentralizerNormMap hD hreg (baseEmbedding p) hg'
      (AlgHom.id ℚ Fp) 1 (by rw [one_mul, inv_one, mul_one, pointsMap_id]; rfl)
    obtain ⟨hI, hRange⟩ := regularCentralizerNormMap_range (baseEmbedding p) hg' F hF
    have hInv := regularCentralizerNormMap_involution (baseEmbedding p) F hF
    exact ⟨centralizerModelOfTestEquiv htorus
      (ordinaryCentralizerPointsEquiv x.val F hInv hI hRange)
      (ordinaryCentralizerPointsEquiv_naturality x.val F hInv hI hRange), rfl⟩
  have ht (δ : Y) : ∃ I : CentralizerModel (p := p) T.extensionFrobenius δ.val,
      I.group = G := by
    obtain ⟨g, hg⟩ := δ.property
    let e := T.extension.embedding.restrictScalars ℚ
    have hg' : g * (σ).diagonalPoints (PadicAlgCl p) gamma * g⁻¹ =
        (σ).pointsMap e (T.norm δ.val) := by
      change _ = T.extensionGeometricPoints (T.norm δ.val)
      rw [← hdiag, ← hg]
      group
    have hy : δ.val * (σ).pointsMap φ (T.norm δ.val) * δ.val⁻¹ = T.norm δ.val := by
      change δ.val * T.twist (T.norm δ.val) * δ.val⁻¹ = T.norm δ.val
      rw [norm_eq_iteratedNorm T,
        ← inv_mul_iteratedNorm_mul T.twist _ δ.val (twist_iterate_eq_self T δ.val)]
      group
    obtain ⟨F, hF, hφ⟩ := exists_regularCentralizerNormMap hD hreg e hg' φ δ.val hy
    obtain ⟨hI, hRange⟩ := regularCentralizerNormMap_range e hg' F hF
    have hInv := regularCentralizerNormMap_involution e F hF
    exact ⟨centralizerModelOfTestEquiv htorus
      (twistedCentralizerPointsEquiv T δ.val F hInv hI hRange hφ)
      (twistedCentralizerPointsEquiv_naturality T δ.val F hInv hI hRange hφ), rfl⟩
  choose IF hIF using ho
  choose IU hIU using ht
  refine ⟨q, IF, IU, ?_, ?_⟩
  · intro x
    rw [hIF x]
    exact AutomorphicAction.IsEtaleInnerForm.refl q.action
  · intro δ
    rw [hIU δ]
    exact AutomorphicAction.IsEtaleInnerForm.refl q.action

end Models

end Langlands.Shimura.KottwitzGlobal
