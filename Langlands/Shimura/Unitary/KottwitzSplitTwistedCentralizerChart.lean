import Langlands.Shimura.Unitary.KottwitzSplitCentralizerChart
import Langlands.Shimura.Unitary.CentralExchangeTwisted
import Langlands.Shimura.Unitary.KottwitzSplitChartNormFibre

/-! # Twisted centralizers of a split chart as unit groups of twisted centralizer algebras -/

noncomputable section

open NumberField IsDedekindDomain Topology
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.HarmonicAnalysis.UnitConjugation

/-- **Module topology along a ring isomorphism.** Let `e : R ≃+* R'` be a homeomorphic ring
isomorphism of topological fields and `M` a finite-dimensional `R'`-vector space with its module
topology, on which `R` acts through `e`. Then `M` also has the `R`-module topology. -/
theorem isModuleTopology_of_ringEquiv {R R' M : Type*} [Field R] [Field R'] [TopologicalSpace R]
    [TopologicalSpace R'] [IsTopologicalRing R] [IsTopologicalRing R'] (e : R ≃+* R')
    (he : Continuous e) (he' : Continuous e.symm) [AddCommGroup M] [Module R M] [Module R' M]
    [TopologicalSpace M] [IsModuleTopology R' M] [Module.Finite R' M]
    (hsmul : ∀ (r : R) (m : M), r • m = e r • m) : IsModuleTopology R M := by
  have : ContinuousAdd M := IsModuleTopology.toContinuousAdd R' M
  let b := Module.finBasis R' M
  have hb : Continuous b.equivFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
  have hb' : Continuous b.equivFun.symm :=
    IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap
  let f : (Fin (Module.finrank R' M) → R) ≃ₗ[R] M :=
    { toFun := fun a => b.equivFun.symm (fun i => e (a i))
      invFun := fun m i => e.symm (b.equivFun m i)
      map_add' := fun a a' => by
        rw [show (fun i => e ((a + a') i)) = (fun i => e (a i)) + (fun i => e (a' i)) from
          funext fun i => by simp, map_add]
      map_smul' := fun r a => by
        rw [show (fun i => e ((r • a) i)) = e r • (fun i => e (a i)) from
          funext fun i => by simp, map_smul, RingHom.id_apply, hsmul]
      left_inv := fun a => by
        funext i
        simp only [LinearEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]
      right_inv := fun m => by
        simp only [RingEquiv.apply_symm_apply]
        exact b.equivFun.symm_apply_apply m }
  have hf : Continuous f := hb'.comp (continuous_pi fun i => he.comp (continuous_apply i))
  have hf' : Continuous f.symm :=
    continuous_pi fun i => he'.comp ((continuous_apply i).comp hb)
  exact IsModuleTopology.iso (⟨f, hf, hf'⟩ : (Fin _ → R) ≃L[R] M)


section TowerChart

variable {F : Type*} [NormedField F]
variable {S : Type*} [Field S] [Algebra F S]
variable {P : Type*} [Ring P] [Algebra S P] [Algebra F P] [IsScalarTower F S P]

/-- In a product with a second factor `S`, the first component of `Ring.inverse (a, 1)` is
`Ring.inverse a`. -/
theorem fst_ring_inverse_mk_one' (a : P) : (Ring.inverse ((a, 1) : P × S)).1 = Ring.inverse a := by
  by_cases ha : IsUnit a
  · have hu : IsUnit ((a, 1) : P × S) := Prod.isUnit_iff.2 ⟨ha, isUnit_one⟩
    have h1 : Ring.inverse ((a, 1) : P × S) * (a, 1) = 1 := Ring.inverse_mul_cancel _ hu
    have h2 : (Ring.inverse ((a, 1) : P × S)).1 * a = 1 := by simpa using congrArg Prod.fst h1
    calc (Ring.inverse ((a, 1) : P × S)).1
        = (Ring.inverse ((a, 1) : P × S)).1 * (a * Ring.inverse a) := by
          rw [Ring.mul_inverse_cancel _ ha, mul_one]
      _ = Ring.inverse a := by rw [← mul_assoc, h2, one_mul]
  · have hu : ¬ IsUnit ((a, 1) : P × S) := fun h => ha (Prod.isUnit_iff.1 h).1
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ ha, Prod.fst_zero]

/-- The first component of the Cayley map of `P × S` at `(y, 0)` is the Cayley map of `P` at
`y`, the Cayley map being taken over `F`. -/
theorem cayleyMap_mk_zero_fst' (y : P) :
    (cayleyMap (F := F) ((y, 0) : P × S)).1 = cayleyMap (F := F) y := by
  have h : (1 : P × S) - (2⁻¹ : F) • ((y, 0) : P × S) = (1 - (2⁻¹ : F) • y, 1) := by
    ext <;> simp
  simp only [cayleyMap]
  rw [h, Prod.fst_mul, fst_ring_inverse_mk_one']
  simp

/-- The Cayley chart of a similitude group with scalars in a field `S` over `F`: `(Z, t)` goes
to `((1 + t/2) · cayley(Z - t/2), (1 + t/2)²)`, the Cayley map being taken over `F`. -/
def towerSimilitudeCayley (v : P × S) : P × S :=
  ((1 + v.2 / 2) • cayleyMap (F := F) (v.1 - algebraMap S P (v.2 / 2)), (1 + v.2 / 2) ^ 2)

/-- **The tower similitude Cayley chart has identity derivative** over an ultrametric field `F`
with `2 ≠ 0`, in the coordinates of any `F`-basis of `P × S`. -/
theorem hasChartDerivative_towerSimilitudeCayley [IsUltrametricDist F] (h2 : (2 : F) ≠ 0)
    {κ : Type*} [Fintype κ] (b : Module.Basis κ F (P × S)) :
    HasChartDerivative b (towerSimilitudeCayley (F := F) (S := S) (P := P)) LinearMap.id := by
  have h2S : (2 : S) ≠ 0 := by
    have : algebraMap F S 2 = 2 := map_ofNat _ 2
    rw [← this]
    exact (map_ne_zero (algebraMap F S)).2 h2
  set LS : (P × S) →ₗ[F] (P × S) :=
    ((2⁻¹ : S) • (Algebra.linearMap S (P × S) ∘ₗ LinearMap.snd S P S)).restrictScalars F
  set LY : (P × S) →ₗ[F] (P × S) := (LinearMap.inl S P S ∘ₗ
    (LinearMap.fst S P S - (2⁻¹ : S) • (Algebra.linearMap S P ∘ₗ LinearMap.snd S P S))).restrictScalars F
  have hS := HasChartDerivative.affine (b := b) LS 1
  have hC := (hasChartDerivative_cayleyMap (b := b) h2).comp_linearMap LY
  have h1 := (HasChartDerivative.const (b := b) ((1, 0) : P × S)).mul (hS.mul hC)
  have h2' := (HasChartDerivative.const (b := b) ((0, 1) : P × S)).mul (hS.mul hS)
  have hsum := h1.add h2'
  have hLS : ∀ v : P × S, LS v = ((2⁻¹ : S) • algebraMap S P v.2, (2⁻¹ : S) * v.2) := by
    intro v; ext <;> simp [LS]
  have hLY : ∀ v : P × S, LY v = (v.1 - (2⁻¹ : S) • algebraMap S P v.2, 0) := by
    intro v; ext <;> simp [LY]
  refine (hsum.of_linearMap_eq ?_).congr_of_eqOn one_pos fun v _ => ?_
  · have hc0 : cayleyMap (F := F) (0 : P × S) = 1 := by simp [cayleyMap]
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, hc0, add_zero,
      mul_one, one_mul, zero_add]
    rw [hLS, hLY]
    ext
    · simp
    · simp only [Prod.snd_add, Prod.snd_mul, zero_mul, add_zero, one_mul]
      rw [← two_mul, ← mul_assoc, mul_inv_cancel₀ h2S, one_mul, zero_add]
  · rw [hLS, hLY]
    ext
    · simp only [towerSimilitudeCayley, Prod.fst_add, Prod.fst_mul, Prod.fst_one,
        one_mul, zero_mul, add_zero, cayleyMap_mk_zero_fst']
      have e1 : algebraMap S P (2⁻¹ * v.2) = (2⁻¹ : S) • algebraMap S P v.2 := by
        rw [map_mul, Algebra.smul_def]
      rw [div_eq_inv_mul, e1, add_mul, one_mul, add_smul, one_smul, smul_mul_assoc,
        ← Algebra.smul_def, smul_smul]
    · simp only [towerSimilitudeCayley, Prod.snd_add, Prod.snd_mul, Prod.snd_one,
        zero_mul, zero_add, one_mul]
      ring

end TowerChart

end Langlands.HarmonicAnalysis.UnitConjugation

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.BaseChange
open TraceFormula

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

local instance padicFieldCharZero' (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

local instance extensionAlgebraInst' (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    Algebra (BaseField p) D.extension.field.Carrier :=
  D.extensionAlgebra

local instance extensionScalarTowerInst' (D : TestDatum.{u, v, w, uU} c θ nfun j) :
    IsScalarTower ℚ (BaseField p) D.extension.field.Carrier :=
  D.extensionScalarTower

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (h : IsSplitAbovePrime E K p)

local notation "L" => D.extension.field.Carrier
local notation "QL" => UpperExtensionMatrices E K n p D.extension.field.Carrier

/-- The point group over `L` of a split chart as the units of `Π_{w upper} M_n(K_w ⊗ L) × L`. -/
def extensionChartUnitsEquiv : D.ExtensionPoints ≃* (QL × L)ˣ :=
  (extensionPointsEquiv c L h).trans MulEquiv.prodUnits.symm

theorem extensionChartUnitsEquiv_val (g : D.ExtensionPoints) :
    ((extensionChartUnitsEquiv D h g : (QL × L)ˣ) : QL × L) =
      ((extensionSplitting c L h).projection (g.1.1 : L ⊗[ℚ] A), (g.1.2 : L)) :=
  rfl

/-- Arithmetic Frobenius on `Π_{w upper} M_n(K_w ⊗ L) × L`, acting on the coefficients in `L`. -/
def chartFrobenius : (QL × L) ≃ₐ[BaseField p] (QL × L) :=
  AlgEquiv.prodCongr
    (AlgEquiv.piCongrRight fun w =>
      ((factorFrobenius D w.1).restrictScalars (BaseField p)).mapMatrix)
    D.extensionFrobeniusEquiv

theorem chartFrobenius_apply_fst (v : QL × L) (w : UpperPlace E K p) :
    (chartFrobenius D v).1 w = (v.1 w).map (factorFrobenius D w.1) := rfl

theorem chartFrobenius_apply_snd (v : QL × L) :
    (chartFrobenius D v).2 = D.extensionFrobeniusEquiv v.2 := rfl

/-- The chart intertwines the Frobenius twist of the points with the chart Frobenius. -/
theorem extensionChartUnitsEquiv_twist (g : D.ExtensionPoints) :
    extensionChartUnitsEquiv D h (D.twist g) =
      Units.map (chartFrobenius D).toAlgHom.toRingHom.toMonoidHom (extensionChartUnitsEquiv D h g) := by
  apply Units.ext
  rw [Units.coe_map, extensionChartUnitsEquiv_val, extensionChartUnitsEquiv_val]
  refine Prod.ext (funext fun w => ?_) ?_
  · ext k l
    have hw := congrArg (fun M : GeneralLinear n (w.1.1.adicCompletion K ⊗[BaseField p] L) =>
      M.val k l) (upperFactor_twist D h w g)
    simp only [upperFactor_val, entrywiseAut_apply_apply] at hw
    exact hw
  · rfl

/-- The twisted centralizer algebra of a point `δ` of `G(L)` in `Π_{w upper} M_n(K_w ⊗ L) × L`:
the elements `v` with `δ̂ Φ(v) = v δ̂`, where `δ̂` is the chart value of `δ` and `Φ` the chart
Frobenius. It is an algebra over `ℚ_p`. -/
abbrev twistedChartCentralizerAlgebra (δ : D.ExtensionPoints) : Subalgebra (BaseField p) (QL × L) :=
  twistedCentralizerSubalgebra (chartFrobenius D)
    ((extensionChartUnitsEquiv D h δ : (QL × L)ˣ) : QL × L)

/-- The Frobenius twisted centralizer of `δ` as the unit group of its twisted centralizer
algebra. -/
def twistedChartCentralizerEquiv (δ : D.ExtensionPoints) :
    twistedCentralizer D.twist δ ≃* (twistedChartCentralizerAlgebra D h δ)ˣ :=
  (twistedCentralizerMulEquiv (extensionChartUnitsEquiv D h) D.twist
      (Units.map (chartFrobenius D).toAlgHom.toRingHom.toMonoidHom)
      (extensionChartUnitsEquiv_twist D h) δ).trans
    (twistedCentralizerUnitsEquiv (chartFrobenius D) (extensionChartUnitsEquiv D h δ))

theorem twistedChartCentralizerEquiv_val (δ : D.ExtensionPoints)
    (g : twistedCentralizer D.twist δ) :
    (((twistedChartCentralizerEquiv D h δ g : (twistedChartCentralizerAlgebra D h δ)ˣ) :
        twistedChartCentralizerAlgebra D h δ) : QL × L) =
      ((extensionChartUnitsEquiv D h (g : D.ExtensionPoints) : (QL × L)ˣ) : QL × L) :=
  rfl

section Tangent

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The projection of the chart over `L` maps scalars of `L` to scalars. -/
theorem extensionSplitting_projection_algebraMap (s : L) :
    (extensionSplitting c L h).projection (algebraMap L (L ⊗[ℚ] A) s) = algebraMap L QL s := by
  funext w
  ext k l
  change extensionChart c L (algebraMap L (L ⊗[ℚ] A) s) w.1 k l = _
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    extensionChart_tmul, ← Algebra.TensorProduct.one_def, map_one]
  rw [Pi.algebraMap_apply, Matrix.algebraMap_matrix_apply]
  simp only [Pi.one_apply, Matrix.one_apply]
  split_ifs
  · rfl
  · exact TensorProduct.zero_tmul _ _

/-- The projection of the chart over `L` turns coefficient Frobenius into the entrywise
Frobenius of the chart algebra. -/
theorem extensionSplitting_projection_frobenius (b : L ⊗[ℚ] A) (w : UpperPlace E K p) :
    (extensionSplitting c L h).projection
        (AlgebraInvolution.changeCoefficients (D.extension.frobenius.toAlgHom.restrictScalars ℚ) b) w =
      ((extensionSplitting c L h).projection b w).map (factorFrobenius D w.1) := by
  have hf : D.extension.frobenius.toAlgHom.restrictScalars ℚ =
      D.extensionFrobenius.restrictScalars ℚ := AlgHom.ext fun _ => rfl
  rw [hf]
  change extensionChart c L _ w.1 = (extensionChart c L b w.1).map _
  rw [extensionChart_changeCoefficients]
  ext k l
  simp only [Matrix.map_apply, map_extensionFrobenius_eq]

/-- The tangent map of the chart over `L`, as a `ℚ_p`-linear map: `(Z, t) ↦ (π Z, t)`. -/
def extensionChartTangentMap : (L ⊗[ℚ] A) × L →ₗ[BaseField p] QL × L where
  toFun z := ((extensionSplitting c L h).projection z.1, z.2)
  map_add' z z' := by simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
  map_smul' s z := by
    have hπ := extensionSplitting_projection_algebraMap D h
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Prod.smul_mk]
    rw [← algebraMap_smul L s z.1, (extensionSplitting c L h).projection_smul hπ,
      algebraMap_smul]

theorem extensionChartTangentMap_apply (z : (L ⊗[ℚ] A) × L) :
    extensionChartTangentMap D h z = ((extensionSplitting c L h).projection z.1, z.2) := rfl

/-- The tangent map sends tangent vectors of the twisted centralizer of `δ` into the twisted
centralizer algebra of `δ`. -/
theorem extensionChartTangentMap_mem (δ : D.ExtensionPoints) {z : (L ⊗[ℚ] A) × L}
    (hz : IsCentralizerTangent (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ z) :
    extensionChartTangentMap D h z ∈ twistedChartCentralizerAlgebra D h δ := by
  obtain ⟨-, h2, h3⟩ := hz
  rw [mem_twistedCentralizerSubalgebra, extensionChartUnitsEquiv_val,
    extensionChartTangentMap_apply]
  refine Prod.ext ?_ ?_
  · funext w
    have := congrArg (fun y => (extensionSplitting c L h).projection y w) h2
    simp only [map_mul, Pi.mul_apply, extensionSplitting_projection_frobenius] at this
    simpa [chartFrobenius_apply_fst] using this
  · change (δ.1.2 : L) * D.extensionFrobeniusEquiv z.2 = z.2 * δ.1.2
    have h3' : D.extensionFrobeniusEquiv z.2 = z.2 := h3
    exact (congrArg (fun y => (δ.1.2 : L) * y) h3').trans (mul_comm _ _)

/-- Coefficient Frobenius fixes the scalars of `ℚ_p` in `L ⊗ A`. -/
theorem changeCoefficients_frobenius_algebraMap (c : BaseField p) :
    AlgebraInvolution.changeCoefficients (A := A) (D.extension.frobenius.toAlgHom.restrictScalars ℚ)
        (algebraMap (BaseField p) (L ⊗[ℚ] A) c) = algebraMap (BaseField p) (L ⊗[ℚ] A) c := by
  rw [Algebra.TensorProduct.algebraMap_apply, AlgebraInvolution.changeCoefficients_tmul]
  congr 1
  exact D.extensionFrobenius.commutes c

/-- Tangent vectors of the Frobenius twisted centralizer form a `ℚ_p`-subspace. -/
theorem isCentralizerTangent_frobenius_sum (δ : D.ExtensionPoints) {ι : Type*} (s : Finset ι)
    {b : ι → (L ⊗[ℚ] A) × L}
    (hb : ∀ i, IsCentralizerTangent (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ (b i))
    (a : ι → BaseField p) :
    IsCentralizerTangent (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ
      (∑ i ∈ s, a i • b i) := by
  classical
  set τ := D.extension.frobenius.toAlgHom.restrictScalars ℚ
  have hτc : ∀ (c : BaseField p) (t : L), τ (c • t) = c • τ t := by
    intro c t
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    exact D.extensionFrobenius.commutes c
  have hτz : ∀ (c : BaseField p) (y : L ⊗[ℚ] A),
      AlgebraInvolution.changeCoefficients τ (c • y) =
        c • AlgebraInvolution.changeCoefficients τ y := by
    intro c y
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, changeCoefficients_frobenius_algebraMap]
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨by simp, by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨h1, h2, h3⟩ := hb i
    obtain ⟨ih1, ih2, ih3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add]
      have e : algebraMap L (L ⊗[ℚ] A) (a i • (b i).2) =
          a i • algebraMap L (L ⊗[ℚ] A) (b i).2 :=
        (Algebra.linearMap L (L ⊗[ℚ] A)).map_smul_of_tower (a i) (b i).2
      have eρ : (σ.rationalInvolution.baseChange L).linear (a i • (b i).1) =
          a i • (σ.rationalInvolution.baseChange L).linear (b i).1 :=
        (σ.rationalInvolution.baseChange L).linear.map_smul_of_tower (a i) (b i).1
      rw [e, ← h1, smul_add, eρ, ← ih1]
      abel
    · simp only [Prod.fst_add, Prod.smul_fst, map_add, hτz, mul_add, add_mul, mul_smul_comm,
        smul_mul_assoc, h2, ih2]
    · simp only [Prod.snd_add, Prod.smul_snd, map_add, hτc, h3, ih3]

/-- Coefficient Frobenius as a ring automorphism of `L ⊗ A`. -/
def coefficientFrobenius : (L ⊗[ℚ] A) ≃+* (L ⊗[ℚ] A) :=
  (Algebra.TensorProduct.congr (D.extensionFrobeniusEquiv.restrictScalars ℚ)
    (AlgEquiv.refl : A ≃ₐ[ℚ] A)).toRingEquiv

theorem coefficientFrobenius_apply (b : L ⊗[ℚ] A) :
    coefficientFrobenius D b =
      AlgebraInvolution.changeCoefficients (D.extension.frobenius.toAlgHom.restrictScalars ℚ) b :=
  rfl

/-- The entrywise Frobenius of `Π_{w upper} M_n(K_w ⊗ L)` as a ring automorphism. -/
def chartFrobeniusMatrices : QL ≃+* QL :=
  (AlgEquiv.piCongrRight fun w =>
    ((factorFrobenius D w.1).restrictScalars (BaseField p)).mapMatrix).toRingEquiv

theorem chartFrobeniusMatrices_apply (q : QL) (w : UpperPlace E K p) :
    chartFrobeniusMatrices D q w = (q w).map (factorFrobenius D w.1) := rfl

/-- The entrywise Frobenius fixes the scalars of `L` fixed by Frobenius. -/
theorem chartFrobeniusMatrices_algebraMap {t : L} (ht : D.extensionFrobeniusEquiv t = t) :
    chartFrobeniusMatrices D (algebraMap L QL t) = algebraMap L QL t := by
  funext w
  ext k l
  rw [chartFrobeniusMatrices_apply, Matrix.map_apply, Pi.algebraMap_apply,
    Matrix.algebraMap_matrix_apply]
  split_ifs
  · rw [Algebra.TensorProduct.right_algebraMap_apply]
    change (factorFrobenius D w.1) ((1 : w.1.1.adicCompletion K) ⊗ₜ[BaseField p] t) = _
    rw [tensorFactorAut_tmul]
    rw [show D.extensionFrobeniusEquiv t = t from ht]
  · exact map_zero _

/-- **Twisted tangent vectors from the twisted centralizer algebra.** Every element of the twisted
centralizer algebra of `δ` is the image of a tangent vector of the Frobenius twisted centralizer
of `δ`. -/
theorem exists_extensionChartTangentMap_eq (δ : D.ExtensionPoints)
    (v : twistedChartCentralizerAlgebra D h δ) :
    ∃ z, IsCentralizerTangent (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ z ∧
      extensionChartTangentMap D h z = v := by
  set P := extensionSplitting c L h
  have hπ := extensionSplitting_projection_algebraMap D h
  have hv : ((extensionChartUnitsEquiv D h δ : (QL × L)ˣ) : QL × L) * chartFrobenius D v.1 =
      v.1 * ((extensionChartUnitsEquiv D h δ : (QL × L)ˣ) : QL × L) := v.2
  rw [extensionChartUnitsEquiv_val] at hv
  have hv1 : P.projection (δ.1.1 : L ⊗[ℚ] A) * chartFrobeniusMatrices D (v.1 : QL × L).1 =
      (v.1 : QL × L).1 * P.projection (δ.1.1 : L ⊗[ℚ] A) := congrArg Prod.fst hv
  have hv2 : D.extensionFrobeniusEquiv (v.1 : QL × L).2 = (v.1 : QL × L).2 := by
    have h2 : (δ.1.2 : L) * D.extensionFrobeniusEquiv (v.1 : QL × L).2 =
        (v.1 : QL × L).2 * δ.1.2 := congrArg Prod.snd hv
    rw [mul_comm ((v.1 : QL × L).2)] at h2
    exact mul_left_cancel₀ (Units.ne_zero δ.1.2) h2
  set z := P.tangentOfProjection (v.1 : QL × L).1 (v.1 : QL × L).2
  have hz := P.tangentOfProjection_tangent hπ (v.1 : QL × L).1 (v.1 : QL × L).2
  have hπz := P.projection_tangentOfProjection (v.1 : QL × L).1 (v.1 : QL × L).2
  refine ⟨z, ⟨hz, ?_, hv2⟩, Prod.ext hπz rfl⟩
  have hψ : ∀ b, P.projection (coefficientFrobenius D b) =
      chartFrobeniusMatrices D (P.projection b) := by
    intro b
    funext w
    rw [coefficientFrobenius_apply, extensionSplitting_projection_frobenius]
    rfl
  have hτψ : ∀ b, (σ.rationalInvolution.baseChange L) (coefficientFrobenius D b) =
      coefficientFrobenius D ((σ.rationalInvolution.baseChange L) b) := by
    intro b
    rw [coefficientFrobenius_apply, coefficientFrobenius_apply]
    exact (σ.rationalInvolution.changeCoefficients_involution _ b).symm
  have hcrit := P.twistedCommute_iff_projection hπ (coefficientFrobenius D)
    (chartFrobeniusMatrices D) hψ hτψ δ hz (chartFrobeniusMatrices_algebraMap D hv2)
  exact hcrit.2 (by rw [hπz]; exact hv1)

/-- Tangent vectors of the twisted centralizer are determined by their chart image. -/
theorem eq_of_extensionChartTangentMap_eq (δ : D.ExtensionPoints) {z z' : (L ⊗[ℚ] A) × L}
    (hz : IsCentralizerTangent (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ z)
    (hz' : IsCentralizerTangent (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ z')
    (he : extensionChartTangentMap D h z = extensionChartTangentMap D h z') : z = z' := by
  have e1 : (extensionSplitting c L h).projection z.1 = (extensionSplitting c L h).projection z'.1 :=
    congrArg Prod.fst he
  have e2 : z.2 = z'.2 := by
    have e2' := congrArg Prod.snd he
    rwa [extensionChartTangentMap_apply, extensionChartTangentMap_apply] at e2'
  exact (extensionSplitting c L h).tangent_eq_of_projection_eq
    (extensionSplitting_projection_algebraMap D h) hz.1 hz'.1 e1 e2

/-- The basis of the twisted centralizer algebra given by the chart images of a tangent basis of
the twisted centralizer. -/
def twistedChartCentralizerBasis (δ : D.ExtensionPoints) {d : ℕ}
    (b : Fin d → (L ⊗[ℚ] A) × L)
    (hb : IsCentralizerTangentBasis (p := p)
      (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ b) :
    Module.Basis (Fin d) (BaseField p) (twistedChartCentralizerAlgebra D h δ) :=
  Module.Basis.mk
    (v := fun i => ⟨extensionChartTangentMap D h (b i), extensionChartTangentMap_mem D h δ (hb.1 i)⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : extensionChartTangentMap D h (∑ i, g i • b i) = extensionChartTangentMap D h 0 := by
        rw [map_sum, map_zero]
        simpa using congrArg Subtype.val hg
      have h0 : IsCentralizerTangent (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ 0 := by
        simpa using isCentralizerTangent_frobenius_sum D δ (∅ : Finset (Fin d)) hb.1 g
      have hzero := eq_of_extensionChartTangentMap_eq D h δ
        (isCentralizerTangent_frobenius_sum D δ _ hb.1 g) h0 hsum
      obtain ⟨a, -, ha⟩ := hb.2 0 h0
      have hg0 : g = a := ha g hzero.symm
      have h00 : (0 : Fin d → BaseField p) = a := ha 0 (by simp)
      intro i
      rw [hg0, ← h00]
      rfl)
    (by
      rintro v -
      obtain ⟨z, hz, hzv⟩ := exists_extensionChartTangentMap_eq D h δ v
      obtain ⟨a, ha, -⟩ := hb.2 z hz
      refine Submodule.mem_span_range_iff_exists_fun _ |>.2 ⟨a, ?_⟩
      apply Subtype.ext
      rw [← hzv, ha, map_sum]
      simp)

theorem twistedChartCentralizerBasis_apply (δ : D.ExtensionPoints) {d : ℕ}
    (b : Fin d → (L ⊗[ℚ] A) × L)
    (hb : IsCentralizerTangentBasis (p := p)
      (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ b) (i : Fin d) :
    ((twistedChartCentralizerBasis D h δ b hb i : twistedChartCentralizerAlgebra D h δ) : QL × L) =
      extensionChartTangentMap D h (b i) := by
  rw [twistedChartCentralizerBasis, Module.Basis.mk_apply]

/-- A ring automorphism commutes with `Ring.inverse`. -/
theorem ringEquiv_ringInverse {R : Type*} [Ring R] (Φ : R ≃+* R) (x : R) :
    Φ (Ring.inverse x) = Ring.inverse (Φ x) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have hΦ : Φ (u : R) = ((Units.map Φ.toRingHom.toMonoidHom u : Rˣ) : R) := rfl
    rw [Ring.inverse_unit, hΦ, Ring.inverse_unit, ← map_inv]
    rfl
  · have hΦx : ¬ IsUnit (Φ x) := fun h => hx (by simpa using h.map Φ.symm)
    rw [Ring.inverse_non_unit _ hx, Ring.inverse_non_unit _ hΦx, map_zero]

/-- If `a y' = y a` for a unit `a`, then `a (Ring.inverse y') = (Ring.inverse y) a`. -/
theorem mul_ringInverse_of_mul_eq {R : Type*} [Ring R] {a y y' : R} (ha : IsUnit a)
    (h : a * y' = y * a) : a * Ring.inverse y' = Ring.inverse y * a := by
  obtain ⟨u, rfl⟩ := ha
  have hy' : y' = ↑u⁻¹ * y * ↑u := by
    rw [mul_assoc, ← h, ← mul_assoc, Units.inv_mul, one_mul]
  subst hy'
  by_cases hy : IsUnit y
  · obtain ⟨v, rfl⟩ := hy
    have e : (↑u⁻¹ * ↑v * ↑u : R) = ((u⁻¹ * v * u : Rˣ) : R) := by simp
    rw [e, Ring.inverse_unit, Ring.inverse_unit]
    simp [mul_assoc]
  · have hy'' : ¬ IsUnit (↑u⁻¹ * y * ↑u : R) := fun h' => hy (by
      have := ((u.isUnit.mul h').mul u⁻¹.isUnit)
      simpa [mul_assoc] using this)
    rw [Ring.inverse_non_unit _ hy, Ring.inverse_non_unit _ hy'', mul_zero, zero_mul]

/-- The entrywise Frobenius maps scalars of `L` to their Frobenius images. -/
theorem chartFrobeniusMatrices_algebraMap' (t : L) :
    chartFrobeniusMatrices D (algebraMap L QL t) = algebraMap L QL (D.extensionFrobeniusEquiv t) := by
  funext w
  ext k l
  rw [chartFrobeniusMatrices_apply, Matrix.map_apply, Pi.algebraMap_apply,
    Matrix.algebraMap_matrix_apply, Pi.algebraMap_apply, Matrix.algebraMap_matrix_apply]
  split_ifs
  · rw [Algebra.TensorProduct.right_algebraMap_apply, Algebra.TensorProduct.right_algebraMap_apply]
    change (factorFrobenius D w.1) ((1 : w.1.1.adicCompletion K) ⊗ₜ[BaseField p] t) = _
    rw [tensorFactorAut_tmul]
  · exact map_zero _

/-- **The twisted chart preserves the twisted centralizer algebra.** -/
theorem towerSimilitudeCayley_mem (δ : D.ExtensionPoints) {v : QL × L}
    (hv : v ∈ twistedChartCentralizerAlgebra D h δ) :
    Langlands.HarmonicAnalysis.UnitConjugation.towerSimilitudeCayley (F := BaseField p) v ∈
      twistedChartCentralizerAlgebra D h δ := by
  rw [mem_twistedCentralizerSubalgebra, extensionChartUnitsEquiv_val] at hv ⊢
  set X : QL := (extensionSplitting c L h).projection (δ.1.1 : L ⊗[ℚ] A)
  have hXu : IsUnit X := by
    have := (extensionChartUnitsEquiv D h δ).isUnit
    rw [Prod.isUnit_iff] at this
    simpa [extensionChartUnitsEquiv_val] using this.1
  have h1 : X * chartFrobeniusMatrices D v.1 = v.1 * X := congrArg Prod.fst hv
  have ht : D.extensionFrobeniusEquiv v.2 = v.2 := by
    have h2 : (δ.1.2 : L) * D.extensionFrobeniusEquiv v.2 = v.2 * δ.1.2 := congrArg Prod.snd hv
    rw [mul_comm v.2] at h2
    exact mul_left_cancel₀ (Units.ne_zero δ.1.2) h2
  set s : L := 1 + v.2 / 2
  have hs : D.extensionFrobeniusEquiv s = s := by
    simp only [s, map_add, map_one, map_div₀, ht, map_ofNat]
  set y : QL := v.1 - algebraMap L QL (v.2 / 2)
  have hdiv : D.extensionFrobeniusEquiv (v.2 / 2) = v.2 / 2 := by
    rw [map_div₀, ht, map_ofNat]
  have hy : X * chartFrobeniusMatrices D y = y * X := by
    simp only [y, map_sub, chartFrobeniusMatrices_algebraMap', hdiv, mul_sub, sub_mul, h1,
      Algebra.commutes]
  have hlin : ∀ (c : BaseField p) (q : QL), chartFrobeniusMatrices D (c • q) =
      c • chartFrobeniusMatrices D q := by
    intro c q
    funext w
    ext k l
    simp only [chartFrobeniusMatrices_apply, Matrix.map_apply, Pi.smul_apply, Matrix.smul_apply]
    exact map_smul ((factorFrobenius D w.1).restrictScalars (BaseField p)) c (q w k l)
  have hplus : X * chartFrobeniusMatrices D (1 + (2⁻¹ : BaseField p) • y) =
      (1 + (2⁻¹ : BaseField p) • y) * X := by
    rw [map_add, map_one, hlin, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, hy,
      smul_mul_assoc]
  have hminus : X * chartFrobeniusMatrices D (1 - (2⁻¹ : BaseField p) • y) =
      (1 - (2⁻¹ : BaseField p) • y) * X := by
    rw [map_sub, map_one, hlin, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, hy,
      smul_mul_assoc]
  have hcay : X * chartFrobeniusMatrices D
      (Langlands.HarmonicAnalysis.UnitConjugation.cayleyMap (F := BaseField p) y) =
      Langlands.HarmonicAnalysis.UnitConjugation.cayleyMap (F := BaseField p) y * X := by
    simp only [Langlands.HarmonicAnalysis.UnitConjugation.cayleyMap, map_mul,
      ringEquiv_ringInverse]
    rw [← mul_assoc, hplus, mul_assoc, mul_ringInverse_of_mul_eq hXu hminus, mul_assoc]
  refine Prod.ext ?_ ?_
  · change X * chartFrobeniusMatrices D (s • Langlands.HarmonicAnalysis.UnitConjugation.cayleyMap
      (F := BaseField p) y) = (s • Langlands.HarmonicAnalysis.UnitConjugation.cayleyMap
      (F := BaseField p) y) * X
    rw [Algebra.smul_def, map_mul, chartFrobeniusMatrices_algebraMap', hs, ← mul_assoc,
      ← Algebra.commutes, mul_assoc, hcay, ← mul_assoc, ← Algebra.smul_def]
  · change (δ.1.2 : L) * D.extensionFrobeniusEquiv (s ^ 2) = s ^ 2 * δ.1.2
    rw [map_pow, hs]
    exact mul_comm _ _

/-- The tower similitude Cayley chart restricted to the twisted centralizer algebra of `δ`. -/
def twistedChartCayley (δ : D.ExtensionPoints) (v : twistedChartCentralizerAlgebra D h δ) :
    twistedChartCentralizerAlgebra D h δ :=
  ⟨Langlands.HarmonicAnalysis.UnitConjugation.towerSimilitudeCayley (F := BaseField p)
    (v : QL × L), towerSimilitudeCayley_mem D h δ v.2⟩

theorem twistedChartCayley_val (δ : D.ExtensionPoints) (v : twistedChartCentralizerAlgebra D h δ) :
    (twistedChartCayley D h δ v : QL × L) =
      Langlands.HarmonicAnalysis.UnitConjugation.towerSimilitudeCayley (F := BaseField p)
        (v : QL × L) := rfl

theorem twistedChartCayley_zero (δ : D.ExtensionPoints) : twistedChartCayley D h δ 0 = 1 := by
  apply Subtype.ext
  rw [twistedChartCayley_val]
  simp [Langlands.HarmonicAnalysis.UnitConjugation.towerSimilitudeCayley,
    Langlands.HarmonicAnalysis.UnitConjugation.cayleyMap]

/-- The restricted twisted chart has identity derivative in the coordinates of any `ℚ_p`-basis
of the twisted centralizer algebra. -/
theorem hasChartDerivative_twistedChartCayley (δ : D.ExtensionPoints) {d : ℕ}
    (bC : Module.Basis (Fin d) (BaseField p) (twistedChartCentralizerAlgebra D h δ)) :
    Langlands.HarmonicAnalysis.UnitConjugation.HasChartDerivative bC
      (twistedChartCayley D h δ) LinearMap.id := by
  have := D.isCyclicAlgebra_extensionFrobeniusEquiv.1
  let bhat := Module.finBasis (BaseField p) (QL × L)
  have hC := Langlands.HarmonicAnalysis.UnitConjugation.hasChartDerivative_towerSimilitudeCayley
    (F := BaseField p) (S := L) (P := QL)
    (by have := algebraRat.charZero (BaseField p); exact two_ne_zero) bhat
  exact hC.of_injective bC (twistedChartCentralizerAlgebra D h δ).val.toLinearMap
    Subtype.val_injective one_pos (fun v _ => rfl) (fun v => rfl)

/-- Halving by `2⁻¹ ∈ ℚ_p` and by `2⁻¹ ∈ L` agree on `Π_{w upper} M_n(K_w ⊗ L)`. -/
theorem two_inv_smul_eq (y : QL) : (2⁻¹ : L) • y = (2⁻¹ : BaseField p) • y := by
  rw [← algebraMap_smul L (2⁻¹ : BaseField p) y, map_inv₀, map_ofNat]

/-- **Cayley points in the chart over `L`.** The chart value of a Cayley point of a tangent
vector `z` is the tower similitude Cayley chart at the chart image of `z`. -/
theorem extensionChartUnitsEquiv_of_isCayleyPoint {z : (L ⊗[ℚ] A) × L} {g : D.ExtensionPoints}
    (hg : IsCayleyPoint z g) :
    ((extensionChartUnitsEquiv D h g : (QL × L)ˣ) : QL × L) =
      Langlands.HarmonicAnalysis.UnitConjugation.towerSimilitudeCayley (F := BaseField p)
        (extensionChartTangentMap D h z) := by
  obtain ⟨hu, heq, hν⟩ := hg
  have hπ := extensionSplitting_projection_algebraMap D h
  set P := extensionSplitting c L h
  have hP := P.projection_cayley_eq hπ z (g.1.1 : L ⊗[ℚ] A) heq
  rw [P.projection_halfVector hπ, two_inv_smul_eq] at hP
  have hunit : IsUnit (1 - (2⁻¹ : BaseField p) •
      (P.projection z.1 - algebraMap L QL (z.2 / 2))) := by
    have := hu.map P.projection
    rwa [map_sub, map_one, ← AlgebraInvolution.CentralExchangeSplitting.halfVector,
      P.projection_halfVector hπ, two_inv_smul_eq] at this
  rw [extensionChartUnitsEquiv_val, extensionChartTangentMap_apply]
  refine Prod.ext ?_ hν
  simp only [Langlands.HarmonicAnalysis.UnitConjugation.towerSimilitudeCayley,
    Langlands.HarmonicAnalysis.UnitConjugation.cayleyMap]
  rw [← smul_mul_assoc, ← hP, mul_assoc, Ring.mul_inverse_cancel _ hunit, mul_one]

include h in
/-- **Small Cayley points exist in the twisted centralizer.** -/
theorem exists_isCayleyPoint_twistedChartCentralizer (δ : D.ExtensionPoints) {d : ℕ}
    (b : Fin d → (L ⊗[ℚ] A) × L)
    (hb : IsCentralizerTangentBasis (p := p)
      (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ b) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : Fin d → BaseField p, ‖a‖ ≤ r →
      ∃ g : twistedCentralizer D.twist δ,
        IsCayleyPoint (∑ i, a i • b i) (g : D.ExtensionPoints) := by
  have := D.isCyclicAlgebra_extensionFrobeniusEquiv.1
  have hπ := extensionSplitting_projection_algebraMap D h
  set P := extensionSplitting c L h
  let bhat := Module.finBasis (BaseField p) (QL × L)
  let Zl : (Fin d → BaseField p) →ₗ[BaseField p] (L ⊗[ℚ] A) × L :=
    Fintype.linearCombination (BaseField p) b
  let Lh : QL × L →ₗ[BaseField p] QL × L :=
    (LinearMap.inl L QL L ∘ₗ ((2⁻¹ : L) •
      (LinearMap.fst L QL L - (2⁻¹ : L) • (Algebra.linearMap L QL ∘ₗ LinearMap.snd L QL L)))).restrictScalars
        (BaseField p)
  let Lt : QL × L →ₗ[BaseField p] QL × L :=
    (LinearMap.inr L QL L ∘ₗ ((2⁻¹ : L) • LinearMap.snd L QL L)).restrictScalars (BaseField p)
  obtain ⟨r1, hr1, h1⟩ := Langlands.HarmonicAnalysis.UnitConjugation.exists_isUnit_one_add_linearMap
    bhat (Lh ∘ₗ extensionChartTangentMap D h ∘ₗ Zl)
  obtain ⟨r2, hr2, h2⟩ := Langlands.HarmonicAnalysis.UnitConjugation.exists_isUnit_one_add_linearMap
    bhat (-(Lh ∘ₗ extensionChartTangentMap D h ∘ₗ Zl))
  obtain ⟨r3, hr3, h3⟩ := Langlands.HarmonicAnalysis.UnitConjugation.exists_isUnit_one_add_linearMap
    bhat (Lt ∘ₗ extensionChartTangentMap D h ∘ₗ Zl)
  refine ⟨min r1 (min r2 r3), lt_min hr1 (lt_min hr2 hr3), fun a ha => ?_⟩
  set z := ∑ i, a i • b i
  have hzt : IsCentralizerTangent (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ z := by
    simpa using isCentralizerTangent_frobenius_sum D δ Finset.univ hb.1 a
  have hZl : Zl a = z := Fintype.linearCombination_apply _ _ _
  have hhalf : P.projection (AlgebraInvolution.CentralExchangeSplitting.halfVector z) =
      ((Lh ∘ₗ extensionChartTangentMap D h ∘ₗ Zl) a).1 := by
    rw [P.projection_halfVector hπ]
    simp [Lh, hZl, extensionChartTangentMap_apply, div_eq_inv_mul, smul_sub, Algebra.smul_def,
      mul_sub]
    rfl
  have hu1 : IsUnit (1 + P.projection (AlgebraInvolution.CentralExchangeSplitting.halfVector z)) := by
    have := (Prod.isUnit_iff.1 (h1 a (ha.trans (min_le_left _ _)))).1
    rwa [Prod.fst_add, Prod.fst_one, ← hhalf] at this
  have hu2 : IsUnit (1 - P.projection (AlgebraInvolution.CentralExchangeSplitting.halfVector z)) := by
    have := (Prod.isUnit_iff.1 (h2 a (ha.trans ((min_le_right _ _).trans (min_le_left _ _))))).1
    rwa [LinearMap.neg_apply, Prod.fst_add, Prod.fst_one, Prod.fst_neg, ← hhalf,
      ← sub_eq_add_neg] at this
  have ht : 1 + z.2 / 2 ≠ 0 := by
    have := (Prod.isUnit_iff.1 (h3 a (ha.trans ((min_le_right _ _).trans (min_le_right _ _))))).2
    have he : ((Lt ∘ₗ extensionChartTangentMap D h ∘ₗ Zl) a).2 = z.2 / 2 := by
      simp [Lt, hZl, extensionChartTangentMap_apply, div_eq_inv_mul]
    rw [Prod.snd_add, Prod.snd_one, he] at this
    exact this.ne_zero
  obtain ⟨g', hU, hE, hM⟩ := P.exists_similitude_cayley hπ hzt.1 hu2 hu1 ht
  set g'' : D.ExtensionPoints := g'
  have hcay : IsCayleyPoint z g'' := ⟨hU, hE, hM⟩
  have hmem : g'' ∈ twistedCentralizer D.twist δ := by
    rw [mem_twistedCentralizer]
    apply (extensionChartUnitsEquiv D h).injective
    rw [map_mul, map_mul, map_inv, extensionChartUnitsEquiv_twist]
    apply Units.ext
    have hin := towerSimilitudeCayley_mem D h δ (extensionChartTangentMap_mem D h δ hzt)
    rw [mem_twistedCentralizerSubalgebra, ← extensionChartUnitsEquiv_of_isCayleyPoint D h hcay] at hin
    simp only [Units.val_mul, Units.coe_map]
    change _ * _ * chartFrobenius D _ = _
    rw [mul_assoc, hin, ← mul_assoc, Units.inv_mul, one_mul]
  exact ⟨⟨g'', hmem⟩, hcay⟩

theorem twistedChartCentralizerBasis_equivFun_symm (δ : D.ExtensionPoints) {d : ℕ}
    (b : Fin d → (L ⊗[ℚ] A) × L)
    (hb : IsCentralizerTangentBasis (p := p)
      (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ b) (a : Fin d → BaseField p) :
    (((twistedChartCentralizerBasis D h δ b hb).equivFun.symm a :
        twistedChartCentralizerAlgebra D h δ) : QL × L) =
      extensionChartTangentMap D h (∑ i, a i • b i) := by
  rw [Module.Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SetLike.val_smul, twistedChartCentralizerBasis_apply, map_smul]

/-- The Frobenius twisted Cayley box of level `m` consists of the Cayley points of the vectors
`∑ a i • b i` with `‖a‖ ≤ ‖p‖^m`. -/
theorem twisted_cayleyBox_eq (δ : D.ExtensionPoints) {d : ℕ} (b : Fin d → (L ⊗[ℚ] A) × L)
    (m : ℕ) :
    cayleyBox (p := p) D.twist δ b m =
      {g : twistedCentralizer D.twist δ | ∃ a : Fin d → BaseField p,
        ‖a‖ ≤ ‖(p : BaseField p)‖ ^ m ∧ IsCayleyPoint (∑ i, a i • b i) (g : D.ExtensionPoints)} := by
  ext g
  simp only [cayleyBox, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, (exists_eq_pow_mul_iff m _).mp ⟨a, rfl⟩, ha⟩
  · rintro ⟨c, hc, hcg⟩
    obtain ⟨a, rfl⟩ := (exists_eq_pow_mul_iff m c).mpr hc
    exact ⟨a, hcg⟩

/-- **Twisted Cayley boxes as chart images.** For all sufficiently small `ρ`, the preimage under
`twistedChartCentralizerEquiv` of the set of values of the restricted twisted chart on the
coordinate box of radius `ρ` is the set of twisted centralizer elements that are Cayley points of
`∑ a i • b i` with `‖a‖ ≤ ρ`. -/
theorem twistedChartCentralizerEquiv_preimage_eq (δ : D.ExtensionPoints) {d : ℕ}
    (b : Fin d → (L ⊗[ℚ] A) × L)
    (hb : IsCentralizerTangentBasis (p := p)
      (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ b) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ : ℝ, ρ ≤ r →
      twistedChartCentralizerEquiv D h δ ⁻¹'
          {u : (twistedChartCentralizerAlgebra D h δ)ˣ | ∃ v : twistedChartCentralizerAlgebra D h δ,
            ‖(twistedChartCentralizerBasis D h δ b hb).equivFun v‖ ≤ ρ ∧
              twistedChartCayley D h δ v = u} =
        {g : twistedCentralizer D.twist δ | ∃ a : Fin d → BaseField p, ‖a‖ ≤ ρ ∧
          IsCayleyPoint (∑ i, a i • b i) (g : D.ExtensionPoints)} := by
  obtain ⟨r, hr, hex⟩ := exists_isCayleyPoint_twistedChartCentralizer D h δ b hb
  refine ⟨r, hr, fun ρ hρ => ?_⟩
  set bC := twistedChartCentralizerBasis D h δ b hb
  have hval : ∀ (a : Fin d → BaseField p) (g : twistedCentralizer D.twist δ),
      IsCayleyPoint (∑ i, a i • b i) (g : D.ExtensionPoints) →
      twistedChartCayley D h δ (bC.equivFun.symm a) =
        ((twistedChartCentralizerEquiv D h δ g : (twistedChartCentralizerAlgebra D h δ)ˣ) :
          twistedChartCentralizerAlgebra D h δ) := by
    intro a g hg
    apply Subtype.ext
    rw [twistedChartCayley_val, twistedChartCentralizerBasis_equivFun_symm,
      twistedChartCentralizerEquiv_val, extensionChartUnitsEquiv_of_isCayleyPoint D h hg]
  ext g
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, hφ⟩
    refine ⟨bC.equivFun v, hv, ?_⟩
    obtain ⟨g', hg'⟩ := hex (bC.equivFun v) (hv.trans hρ)
    have hgg : g' = g := by
      apply (twistedChartCentralizerEquiv D h δ).injective
      apply Units.ext
      rw [← hval _ g' hg', LinearEquiv.symm_apply_apply, hφ]
    rwa [← hgg]
  · rintro ⟨a, ha, hg⟩
    refine ⟨bC.equivFun.symm a, ?_, hval a g hg⟩
    rwa [LinearEquiv.apply_symm_apply]

end Tangent

section TwistedTopology

/-- The extension carries the topology of its local data. -/
local instance extensionFieldTopology' : TopologicalSpace L := D.extension.localData.topology

local instance extensionFieldTopologicalRing' : IsTopologicalRing L := by
  let := D.extension.localData.valuativeRel
  have := D.extension.localData.localField
  infer_instance

omit h in
/-- The extension has the `ℚ_p`-module topology, `ℚ_p` being the completion `BaseField p`. -/
theorem isModuleTopology_extensionField : IsModuleTopology (BaseField p) L := by
  have := D.extension.localData.moduleTopology
  have : IsTopologicalRing L := by
    let := D.extension.localData.valuativeRel
    have := D.extension.localData.localField
    infer_instance
  have : Module.Finite ℚ_[p] L := D.extension.cyclic.1
  refine Langlands.HarmonicAnalysis.UnitConjugation.isModuleTopology_of_ringEquiv
    (baseFieldEquiv p).toRingEquiv continuous_baseFieldEquiv continuous_baseFieldEquiv_symm
    fun r l => ?_
  rw [Algebra.smul_def, Algebra.smul_def]
  congr 1

/-- The canonical topology of the completion `K_w` as a `p`-adic field. -/
local instance splitPlaceFieldTopology' (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    TopologicalSpace (splitPlaceField w).Carrier :=
  (splitPlaceField w).canonicalTopologicalData.topology

/-- `ℚ_p` acts on the canonical copy of `K_w` through the completion map. -/
local instance splitPlaceFieldAlgebra' (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    Algebra (BaseField p) (splitPlaceField w).Carrier :=
  (FiniteExtension.completionMap (rationalPrimePlace p) w.1).toAlgebra

omit h in
/-- The completion `K_w`, with its canonical topology, has the `ℚ_p`-module topology. -/
theorem isModuleTopology_splitPlaceField (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    IsModuleTopology (BaseField p) (splitPlaceField w).Carrier := by
  have := (splitPlaceField w).canonicalTopologicalData.moduleTopology
  have := splitPlaceField_isTopologicalRing w
  refine Langlands.HarmonicAnalysis.UnitConjugation.isModuleTopology_of_ringEquiv
    (baseFieldEquiv p).toRingEquiv continuous_baseFieldEquiv continuous_baseFieldEquiv_symm
    fun r x => ?_
  rw [Algebra.smul_def, Algebra.smul_def]
  congr 1
  change _ = FiniteExtension.completionMap (rationalPrimePlace p) w.1
    ((baseFieldEquiv p).symm (baseFieldEquiv p r))
  rw [AlgEquiv.symm_apply_apply]
  rfl

attribute [local instance] factorAlgebra factorTopology factor_isModuleTopology
  factor_isTopologicalRing

omit h in
/-- The factor `K_w ⊗[ℚ_p] L`, with its module topology over `K_w`, has the `ℚ_p`-module
topology. -/
theorem isModuleTopology_factor (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    IsModuleTopology (BaseField p) (w.1.adicCompletion K ⊗[BaseField p] L) := by
  have := isModuleTopology_splitPlaceField (K := K) (p := p) w
  have := splitPlaceField_isTopologicalRing w
  have := factor_moduleFinite D w
  have : IsScalarTower (BaseField p) (splitPlaceField w).Carrier
      (w.1.adicCompletion K ⊗[BaseField p] L) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact isModuleTopology_of_isScalarTower (BaseField p) (splitPlaceField w).Carrier
    (w.1.adicCompletion K ⊗[BaseField p] L)

omit h in
/-- The chart algebra `Π_{w upper} M_n(K_w ⊗ L) × L` has the `ℚ_p`-module topology. -/
theorem isModuleTopology_extensionChartAlgebra : IsModuleTopology (BaseField p) (QL × L) := by
  have := isModuleTopology_extensionField D
  have hF : ∀ w : UpperPlace E K p,
      IsModuleTopology (BaseField p) (w.1.1.adicCompletion K ⊗[BaseField p] L) :=
    fun w => isModuleTopology_factor D w.1
  have hM : ∀ w : UpperPlace E K p, IsModuleTopology (BaseField p)
      (Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K ⊗[BaseField p] L)) :=
    fun w => inferInstanceAs
      (IsModuleTopology (BaseField p) (Fin n → Fin n → w.1.1.adicCompletion K ⊗[BaseField p] L))
  infer_instance

/-- The twisted centralizer algebra has the `ℚ_p`-module topology. -/
theorem isModuleTopology_twistedChartCentralizerAlgebra (δ : D.ExtensionPoints) :
    IsModuleTopology (BaseField p) (twistedChartCentralizerAlgebra D h δ) := by
  have := isModuleTopology_extensionChartAlgebra D
  exact Langlands.HarmonicAnalysis.UnitConjugation.isModuleTopology_submodule
    (Subalgebra.toSubmodule (twistedChartCentralizerAlgebra D h δ))

variable [Module.Finite ℚ A]

/-- The chart value of a point of `G(L)` depends continuously on the point. -/
theorem continuous_extensionChartUnitsEquiv_val :
    Continuous fun g : D.ExtensionPoints =>
      ((extensionChartUnitsEquiv D h g : (QL × L)ˣ) : QL × L) := by
  let : TopologicalSpace (L ⊗[ℚ] A) := moduleTopology L _
  have hfun : (fun g : D.ExtensionPoints => ((extensionChartUnitsEquiv D h g : (QL × L)ˣ) : QL × L)) =
      fun g => ((extensionSplitting c L h).projection (g.1.1 : L ⊗[ℚ] A), (g.1.2 : L)) :=
    funext fun g => extensionChartUnitsEquiv_val D h g
  rw [hfun]
  refine Continuous.prodMk (continuous_pi fun w => ?_) ?_
  · change Continuous fun g : D.ExtensionPoints => extensionChart c L (g.1.1 : L ⊗[ℚ] A) w.1
    exact (continuous_extensionChart_apply D w.1).comp
      (Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val))
  · exact Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)

/-- `twistedChartCentralizerEquiv` is continuous. -/
theorem continuous_twistedChartCentralizerEquiv (δ : D.ExtensionPoints) :
    Continuous (twistedChartCentralizerEquiv D h δ) := by
  have hval := continuous_extensionChartUnitsEquiv_val D h
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_induced_rng.2 (hval.comp continuous_subtype_val)
  · refine continuous_induced_rng.2
      (((hval.comp continuous_inv).comp continuous_subtype_val).congr fun g => ?_)
    change _ = ((((twistedChartCentralizerEquiv D h δ g)⁻¹ :
      (twistedChartCentralizerAlgebra D h δ)ˣ) : twistedChartCentralizerAlgebra D h δ) : QL × L)
    rw [← map_inv]
    rfl

omit h in
/-- The Frobenius twisted centralizer of a point is closed. -/
theorem isClosed_twistedCentralizer_twist (δ : D.ExtensionPoints) :
    IsClosed (twistedCentralizer D.twist δ : Set D.ExtensionPoints) := by
  have : T2Space L := D.extension.localData.fieldT2
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution L
  have hτ := continuous_twist D
  have : (twistedCentralizer D.twist δ : Set D.ExtensionPoints) =
      {g | g⁻¹ * δ * D.twist g = δ} := rfl
  rw [this]
  exact isClosed_eq ((continuous_inv.mul continuous_const).mul hτ) continuous_const

section TwistedHaar

open MeasureTheory

attribute [local instance] baseField_properSpace

local instance subgroupBorelSpace'' {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (J : Subgroup G) : BorelSpace J :=
  Subtype.borelSpace (· ∈ J)

instance twistedChartCentralizerAlgebra_isTopologicalRing (δ : D.ExtensionPoints) :
    IsTopologicalRing (twistedChartCentralizerAlgebra D h δ) :=
  inferInstanceAs (IsTopologicalRing (twistedChartCentralizerAlgebra D h δ).toSubring)

instance twistedChartCentralizerAlgebra_locallyCompactSpace (δ : D.ExtensionPoints) :
    LocallyCompactSpace (twistedChartCentralizerAlgebra D h δ) :=
  have := D.isCyclicAlgebra_extensionFrobeniusEquiv.1
  have := isModuleTopology_twistedChartCentralizerAlgebra D h δ
  have := baseField_locallyCompactSpace p
  (locallyCompact_t2_of_isModuleTopology (BaseField p) (twistedChartCentralizerAlgebra D h δ)).1

set_option maxHeartbeats 1000000 in
/-- **Haar measures on a Frobenius twisted centralizer of a split chart.** Let `b` be a tangent
basis of the twisted centralizer of `δ` and `μ` an additive Haar measure on the twisted
centralizer algebra. For all sufficiently high levels `m`, every Haar measure `mH` on the
twisted centralizer is carried by `twistedChartCentralizerEquiv` to `mH(cayleyBox m) / μ(X_m)`
times `unitHaarOfAdditive`, where `X_m` is the coordinate box of radius `‖p‖^m` for the basis
`twistedChartCentralizerBasis`. -/
theorem exists_map_twistedChartCentralizerEquiv_eq_smul (δ : D.ExtensionPoints) {d : ℕ}
    (b : Fin d → (L ⊗[ℚ] A) × L)
    (hb : IsCentralizerTangentBasis (p := p)
      (D.extension.frobenius.toAlgHom.restrictScalars ℚ) δ b)
    [MeasurableSpace (twistedChartCentralizerAlgebra D h δ)]
    [BorelSpace (twistedChartCentralizerAlgebra D h δ)]
    [MeasurableSpace (twistedChartCentralizerAlgebra D h δ)ˣ]
    [BorelSpace (twistedChartCentralizerAlgebra D h δ)ˣ]
    (μ : Measure (twistedChartCentralizerAlgebra D h δ)) [μ.IsAddHaarMeasure] :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ (mH : Measure (twistedCentralizer D.twist δ)) [mH.IsHaarMeasure],
        mH.map (twistedChartCentralizerEquiv D h δ) =
          (mH (cayleyBox (p := p) D.twist δ b m) /
            μ {v | ‖(twistedChartCentralizerBasis D h δ b hb).equivFun v‖ ≤
              ‖(p : BaseField p)‖ ^ m}) •
            Langlands.HarmonicAnalysis.UnitConjugation.unitHaarOfAdditive
              (twistedChartCentralizerAlgebra D h δ) μ := by
  have := D.isCyclicAlgebra_extensionFrobeniusEquiv.1
  have : LocallyCompactSpace L := by
    let := D.extension.localData.valuativeRel
    exact D.extension.localData.localField.toLocallyCompactSpace
  have : T2Space L := D.extension.localData.fieldT2
  have := D.extension.localData.moduleTopology
  have : SecondCountableTopology L := secondCountable_of_isModuleTopology ℚ_[p] L
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution L
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution L
  have := points_secondCountableTopology σ.rationalInvolution L
  have : LocallyCompactSpace (twistedCentralizer D.twist δ) :=
    (isClosed_twistedCentralizer_twist D δ).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (twistedCentralizer D.twist δ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SigmaCompactSpace (twistedCentralizer D.twist δ) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  have hmt := isModuleTopology_twistedChartCentralizerAlgebra D h δ
  have : T2Space (twistedChartCentralizerAlgebra D h δ) :=
    have := baseField_locallyCompactSpace p
    (locallyCompact_t2_of_isModuleTopology (BaseField p) (twistedChartCentralizerAlgebra D h δ)).2
  have hval := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := BaseField p)
    (A := twistedChartCentralizerAlgebra D h δ)
  have : LocallyCompactSpace (twistedChartCentralizerAlgebra D h δ)ˣ := hval.locallyCompactSpace
  have : T2Space (twistedChartCentralizerAlgebra D h δ)ˣ := hval.isEmbedding.t2Space
  let Θ := continuousMulEquivOfContinuous (twistedChartCentralizerEquiv D h δ)
    (continuous_twistedChartCentralizerEquiv D h δ)
  have hΘ : (⇑Θ : twistedCentralizer D.twist δ → (twistedChartCentralizerAlgebra D h δ)ˣ) =
      ⇑(twistedChartCentralizerEquiv D h δ) :=
    funext fun g => continuousMulEquivOfContinuous_apply _ _ g
  obtain ⟨r₀, hr₀, hmain⟩ :=
    Langlands.HarmonicAnalysis.UnitConjugation.exists_map_eq_smul_unitHaarOfAdditive
      (twistedChartCentralizerBasis D h δ b hb) μ (twistedChartCayley_zero D h δ)
      (hasChartDerivative_twistedChartCayley D h δ _) Θ
  obtain ⟨r₁, hr₁, hpre⟩ := twistedChartCentralizerEquiv_preimage_eq D h δ b hb
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (lt_min hr₀ hr₁) (baseField_norm_natCast_lt_one p)
  refine ⟨m₀, fun m hm mH _ => ?_⟩
  have hρpos : 0 < ‖(p : BaseField p)‖ ^ m := pow_pos (baseField_norm_natCast_pos p) m
  have hρle : ‖(p : BaseField p)‖ ^ m ≤ min r₀ r₁ :=
    (pow_le_pow_of_le_one (norm_nonneg _) (baseField_norm_natCast_lt_one p).le hm).trans
      hm₀.le
  have h1 := hmain _ hρpos (hρle.trans (min_le_left _ _)) mH
  have hbox : Θ ⁻¹' {u : (twistedChartCentralizerAlgebra D h δ)ˣ |
        ∃ v : twistedChartCentralizerAlgebra D h δ,
          ‖(twistedChartCentralizerBasis D h δ b hb).equivFun v‖ ≤ ‖(p : BaseField p)‖ ^ m ∧
            twistedChartCayley D h δ v = u} = cayleyBox (p := p) D.twist δ b m := by
    rw [hΘ, hpre _ (hρle.trans (min_le_right _ _)), twisted_cayleyBox_eq]
  rw [hbox, hΘ] at h1
  exact h1

end TwistedHaar

end TwistedTopology

end Langlands.Shimura.KottwitzLocal
