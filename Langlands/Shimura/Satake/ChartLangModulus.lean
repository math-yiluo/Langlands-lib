import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Langlands.Shimura.Satake.ChartLangModulusStatement

/-! # Invertibility and determinant of the chart Lang blocks -/

noncomputable section

open NumberField IsDedekindDomain Langlands Langlands.Global.AdelicFunctoriality MeasureTheory
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension NNReal TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.KottwitzUnramified.Satake

variable {E K A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}
variable [IsScalarTower E K A]

local notation "F" => p.adicCompletion ℚ
local notation "Places" => FinitePlacesAbove K p
local notation "Matrices" => MatrixProduct K p n
local notation "θ" => transportedInvolution σ

local instance langModulusValuativeRel : ValuativeRel F := Global.FiniteCompletion.valuativeRel p
local instance langModulusLocalField : IsNonarchimedeanLocalField F :=
  Global.FiniteCompletion.isNonarchimedeanLocalField p

variable (c : UnramifiedChart σ p n)

private def rationalDiagonalUnit (a : Places → Fin n → Fˣ) : Matricesˣ where
  val w := Matrix.diagonal fun i => FiniteExtension.completionMap p w.1 (a w i : F)
  inv w := Matrix.diagonal fun i => FiniteExtension.completionMap p w.1 ((a w i)⁻¹ : Fˣ)
  val_inv := by
    funext w
    simp only [Pi.mul_apply, Pi.one_apply, Matrix.diagonal_mul_diagonal, ← map_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, Matrix.diagonal_one]
  inv_val := by
    funext w
    simp only [Pi.mul_apply, Pi.one_apply, Matrix.diagonal_mul_diagonal, ← map_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, Matrix.diagonal_one]

private theorem inverse_chartDiagonal {t : c.torus} {a : Places → Fin n → Fˣ}
    (ha : HasChartDiagonal c t a) : HasChartDiagonal c t⁻¹ (fun w i => (a w i)⁻¹) := by
  have h : pointUnit c.charts t.1 = rationalDiagonalUnit a := Units.ext ha
  change (pointUnit c.charts (t.1⁻¹) : Matrices) = _
  rw [map_inv, h]
  rfl

private def langFactor (a : Places → Fin n → Fˣ) (w : Places) (i j : Fin n) : F :=
  1 - (a w j : F) / (a w i : F)

private theorem langFactor_ne_zero {a : Places → Fin n → Fˣ}
    (ha : ∀ w, Function.Injective (a w)) (w : Places) {i j : Fin n} (h : i ≠ j) :
    langFactor a w i j ≠ 0 := by
  intro hz
  have hj : (a w j : F) = (a w i : F) := by
    have he := (sub_eq_zero.mp hz).symm
    rwa [div_eq_iff (a w i).ne_zero, one_mul] at he
  exact h ((ha w (Units.ext hj)).symm)

private theorem lang_difference_entry {t : c.torus} {a : Places → Fin n → Fˣ}
    (ha : HasChartDiagonal c t a) (X : Matrices) (w : Places) (i j : Fin n) :
    (X - chartAdInv c t X) w i j = langFactor a w i j • X w i j := by
  change X w i j - (((pointUnit c.charts (t⁻¹ : c.torus).1 : Matrices) w * X w) *
    (pointUnit c.charts t.1 : Matrices) w) i j = _
  rw [show (pointUnit c.charts t.1 : Matrices) w = _ from congrFun ha w,
    show (pointUnit c.charts (t⁻¹ : c.torus).1 : Matrices) w = _ from
      congrFun (inverse_chartDiagonal c ha) w, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change X w i j - (algebraMap F (w.1.adicCompletion K) ↑((a w i)⁻¹ : Fˣ) * X w i j *
    algebraMap F (w.1.adicCompletion K) ↑(a w j)) = _
  simp only [langFactor, Algebra.smul_def, map_sub, map_one,
    map_div₀, Units.val_inv_eq_inv_val, map_inv₀]
  ring

private def langDifference (a : Places → Fin n → Fˣ) : Matrices →ₗ[F] Matrices where
  toFun X w i j := langFactor a w i j • X w i j
  map_add' X Y := by
    funext w i j
    exact smul_add _ _ _
  map_smul' r X := by
    funext w i j
    exact smul_comm (langFactor a w i j) r (X w i j)

private theorem langDifference_eq {t : c.torus} {a : Places → Fin n → Fˣ}
    (ha : HasChartDiagonal c t a) (X : Matrices) :
    langDifference a X = X - chartAdInv c t X := by
  funext w i j
  exact (lang_difference_entry c ha X w i j).symm

private theorem involution_adInv (t : c.torus) (X : Matrices) :
    θ c.charts (chartAdInv c t X) = chartAdInv c t (θ c.charts X) := by
  let u := pointUnit c.charts t.1
  let s := Units.map (algebraMap F Matrices).toMonoidHom t.1.1.2
  have hu : (u : Matrices) * θ c.charts u = s := by
    rw [pointUnit_similitude]
    funext w
    exact chartEquiv_algebraMap c.charts _ w
  have hu' : θ c.charts (u : Matrices) = (u⁻¹ : Matricesˣ) * (s : Matrices) := by
    rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
  have hv : θ c.charts ((u⁻¹ : Matricesˣ) : Matrices) = (s⁻¹ : Matricesˣ) * (u : Matrices) := by
    apply ((u⁻¹ * s).isUnit.mul_right_injective : Function.Injective
      ((↑(u⁻¹ * s) : Matrices) * ·))
    change ((u⁻¹ : Matricesˣ) : Matrices) * s * θ c.charts ↑(u⁻¹ : Matricesˣ) =
      ((u⁻¹ : Matricesˣ) : Matrices) * s * ((↑(s⁻¹ : Matricesˣ) : Matrices) * u)
    rw [← hu', ← transportedInvolution_mul, Units.inv_mul, transportedInvolution_one,
      ← mul_assoc, hu', mul_assoc ((u⁻¹ : Matricesˣ) : Matrices), Units.mul_inv, mul_one,
      Units.inv_mul]
  have hs : Commute (s : Matrices) (θ c.charts X) := Algebra.commutes _ _
  simp only [chartAdInv, Subgroup.coe_inv, map_inv, transportedInvolution_mul]
  change θ c.charts (u : Matrices) *
    (θ c.charts X * θ c.charts ((u⁻¹ : Matricesˣ) : Matrices)) = _
  rw [hu', hv]
  calc
    _ = (↑(u⁻¹ : Matricesˣ) : Matrices) * (((s : Matrices) * θ c.charts X) * ↑(s⁻¹ : Matricesˣ)) *
        (u : Matrices) := by simp only [mul_assoc]
    _ = _ := by rw [hs.eq, mul_assoc (θ c.charts X), Units.mul_inv, mul_one]

private theorem involution_langDifference {t : c.torus} {a : Places → Fin n → Fˣ}
    (ha : HasChartDiagonal c t a) (X : Matrices) :
    θ c.charts (langDifference a X) = langDifference a (θ c.charts X) := by
  rw [langDifference_eq c ha, langDifference_eq c ha]
  change chartInvolutionLinear c (X - chartAdInv c t X) = _
  rw [map_sub]
  exact congrArg (θ c.charts X - ·) (involution_adInv c t X)

private def langSkewMap {t : c.torus} {a : Places → Fin n → Fˣ}
    (ha : HasChartDiagonal c t a) (d : Fin n) : chartSkewHeight c d →ₗ[F] chartSkewHeight c d :=
  (langDifference a).restrict fun X hX => (mem_chartSkewHeight d _).2 ⟨
    fun w i j h => by
      change langFactor a w i j • X w i j = 0
      rw [((mem_chartSkewHeight d X).1 hX).1 w i j h, smul_zero],
    by rw [involution_langDifference c ha, ((mem_chartSkewHeight d X).1 hX).2, map_neg]⟩

private theorem langSkewMap_injective {t : c.torus} {a : Places → Fin n → Fˣ}
    (ha : HasChartDiagonal c t a) (hinj : ∀ w, Function.Injective (a w)) (d : Fin n) :
    Function.Injective (langSkewMap c ha d) := by
  intro X Y h
  apply Subtype.ext
  funext w i j
  by_cases hij : j.val = i.val + d.val + 1
  · have hne : i ≠ j := by intro he; subst j; omega
    have he := congrArg (fun Z : chartSkewHeight c d => Z.1 w i j) h
    change langFactor a w i j • X.1 w i j = langFactor a w i j • Y.1 w i j at he
    exact (smul_right_injective _ (langFactor_ne_zero hinj w hne)) he
  · rw [((mem_chartSkewHeight d X.1).1 X.2).1 w i j hij,
      ((mem_chartSkewHeight d Y.1).1 Y.2).1 w i j hij]

private def langSkewEquiv {t : c.torus} {a : Places → Fin n → Fˣ}
    (ha : HasChartDiagonal c t a) (hinj : ∀ w, Function.Injective (a w)) (d : Fin n) :
    chartSkewHeight c d ≃ₗ[F] chartSkewHeight c d := by
  let (w : Places) : Module.Finite F (w.1.adicCompletion K) := FiniteExtension.local_finite p w.1
  exact LinearEquiv.ofInjectiveEndo (langSkewMap c ha d) (langSkewMap_injective c ha hinj d)

private def langHeightMap (a : Places → Fin n → Fˣ) (d : Fin n) :
    chartHeightBlock (K := K) (p := p) d →ₗ[F] chartHeightBlock (K := K) (p := p) d :=
  (langDifference a).restrict fun X hX w i j h => by
    change langFactor a w i j • X w i j = 0
    rw [hX w i j h, smul_zero]

private theorem chartEquiv_center (k : K) :
    chartEquiv c.charts ((1 : F) ⊗ₜ[ℚ] algebraMap K A k) = algebraMap K Matrices k := by
  funext w
  change c.charts w (PlaceTensor.placeTensorEquiv (K := K) p A
    ((1 : F) ⊗ₜ[ℚ] algebraMap K A k) w) = _
  rw [PlaceTensor.placeTensorEquiv_tmul, map_one]
  have he : (1 : w.1.adicCompletion K) ⊗ₜ[K] (algebraMap K A k) =
      algebraMap (w.1.adicCompletion K) (w.1.adicCompletion K ⊗[K] A)
        (algebraMap K _ k) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    simp [Algebra.smul_def]
  rw [he, AlgEquiv.commutes]
  rfl

private theorem involution_center (k : K) :
    θ c.charts (algebraMap K Matrices k) = algebraMap K Matrices (cmConjugation E K k) := by
  rw [← chartEquiv_center c, transportedInvolution, RingEquiv.symm_apply_apply,
    AlgebraInvolution.baseChange_tmul,
    show σ.rationalInvolution (algebraMap K A k) = algebraMap K A (cmConjugation E K k) from
      σ.onCenter k, chartEquiv_center]

private def centerScale (k : K) : Matrices →ₗ[F] Matrices :=
  Algebra.lmul F Matrices (algebraMap K Matrices k)

private theorem centerScale_entry (k : K) (X : Matrices) (w : Places) (i j : Fin n) :
    centerScale k X w i j = algebraMap K (w.1.adicCompletion K) k * X w i j := by
  change ((algebraMap K (Matrix (Fin n) (Fin n) (w.1.adicCompletion K)) k) * X w) i j = _
  rw [IsScalarTower.algebraMap_apply K (w.1.adicCompletion K)
    (Matrix (Fin n) (Fin n) (w.1.adicCompletion K)), Matrix.algebraMap_eq_diagonal,
    Matrix.diagonal_mul]
  rfl

private theorem centerScale_mul (k l : K) (X : Matrices) :
    centerScale k (centerScale l X) = centerScale (k * l) X := by
  change algebraMap K Matrices k * (algebraMap K Matrices l * X) =
    algebraMap K Matrices (k * l) * X
  rw [map_mul, mul_assoc]

private theorem centerScale_one (X : Matrices) : centerScale (1 : K) X = X := by
  change algebraMap K Matrices (1 : K) * X = X
  rw [map_one, one_mul]

private theorem involution_centerScale (k : K) (X : Matrices) :
    θ c.charts (centerScale k X) = centerScale (cmConjugation E K k) (θ c.charts X) := by
  change θ c.charts (algebraMap K Matrices k * X) =
    algebraMap K Matrices (cmConjugation E K k) * θ c.charts X
  rw [transportedInvolution_mul, involution_center, Algebra.commutes]

private theorem involution_centerScale_anti (k : K) (hk : cmConjugation E K k = -k)
    (X : Matrices) : θ c.charts (centerScale k X) = -centerScale k (θ c.charts X) := by
  rw [involution_centerScale, hk]
  change algebraMap K Matrices (-k) * θ c.charts X = -(algebraMap K Matrices k * θ c.charts X)
  rw [map_neg, neg_mul]

private theorem centerScale_preservesHeight (k : K) {d : Fin n}
    {X : Matrices} (hX : X ∈ chartHeightBlock d) : centerScale k X ∈ chartHeightBlock d :=
  fun w i j h => by rw [centerScale_entry, hX w i j h, mul_zero]

private theorem involution_preservesHeight {d : Fin n} {X : Matrices}
    (hX : X ∈ chartHeightBlock d) : θ c.charts X ∈ chartHeightBlock d := by
  intro w i j h
  rw [c.involution_eq, hX _ _ _ (by simp only [Fin.val_rev]; omega), map_zero]

private theorem exists_antiInvariant_scalar : ∃ k : K, k ≠ 0 ∧ cmConjugation E K k = -k := by
  obtain ⟨x, hx⟩ : ∃ x : K, cmConjugation E K x ≠ x := by
    by_contra! h
    exact cmConjugation_ne_one E K (AlgEquiv.ext h)
  refine ⟨x - cmConjugation E K x, sub_ne_zero.mpr hx.symm, ?_⟩
  rw [map_sub, cmConjugation_involutive, neg_sub]

private def skewPair (d : Fin n) (k : K) :
    (chartSkewHeight c d × chartSkewHeight c d) →ₗ[F] chartHeightBlock (K := K) (p := p) d where
  toFun X := ⟨X.1.1 + centerScale k X.2.1, (chartHeightBlock (K := K) (p := p) d).add_mem X.1.2.1
    (centerScale_preservesHeight k X.2.2.1)⟩
  map_add' X Y := by
    apply Subtype.ext
    change (X.1.1 + Y.1.1) + centerScale k (X.2.1 + Y.2.1) =
      (X.1.1 + centerScale k X.2.1) + (Y.1.1 + centerScale k Y.2.1)
    rw [map_add]
    abel
  map_smul' r X := by
    apply Subtype.ext
    change r • X.1.1 + centerScale k (r • X.2.1) = r • (X.1.1 + centerScale k X.2.1)
    rw [map_smul, smul_add]

private theorem skewPair_bijective (d : Fin n) {k : K} (hk0 : k ≠ 0)
    (hk : cmConjugation E K k = -k) : Function.Bijective (skewPair c d k) := by
  have htwo : (2 : F) ≠ 0 := by
    simpa only [map_ofNat] using
      ((map_ne_zero (algebraMap ℚ F)).2 (by norm_num : (2 : ℚ) ≠ 0))
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have h := congrArg Subtype.val hX
    change X.1.1 + centerScale k X.2.1 = 0 at h
    have hs := congrArg (chartInvolutionLinear c) h
    rw [map_add, map_zero] at hs
    change θ c.charts X.1.1 + θ c.charts (centerScale k X.2.1) = 0 at hs
    rw [involution_centerScale_anti c k hk,
      ((mem_chartSkewHeight d _).1 X.1.2).2, ((mem_chartSkewHeight d _).1 X.2.2).2,
      map_neg, neg_neg] at hs
    have h₁ : (2 : F) • X.1.1 = 0 := by
      rw [two_smul]
      calc
        _ = (X.1.1 + centerScale k X.2.1) - (-X.1.1 + centerScale k X.2.1) := by abel
        _ = 0 := by rw [h, hs, sub_zero]
    have h₂ : (2 : F) • centerScale k X.2.1 = 0 := by
      rw [two_smul]
      calc
        _ = (X.1.1 + centerScale k X.2.1) + (-X.1.1 + centerScale k X.2.1) := by abel
        _ = 0 := by rw [h, hs, add_zero]
    have h' : centerScale k X.2.1 = 0 := (smul_eq_zero.mp h₂).resolve_left htwo
    have hh := congrArg (centerScale k⁻¹) h'
    rw [map_zero, centerScale_mul, inv_mul_cancel₀ hk0, centerScale_one] at hh
    exact Prod.ext (Subtype.ext ((smul_eq_zero.mp h₁).resolve_left htwo)) (Subtype.ext hh)
  · intro X
    let b : F := (2 : F)⁻¹
    let Xm := b • (X.1 - θ c.charts X.1)
    let Xp := b • (X.1 + θ c.charts X.1)
    have hXm : θ c.charts Xm = -Xm := by
      change chartInvolutionLinear c Xm = _
      simp only [Xm, map_smul, map_sub]
      change b • (θ c.charts X.1 - θ c.charts (θ c.charts X.1)) = _
      rw [transportedInvolution_transportedInvolution, ← neg_sub, smul_neg]
    have hXp : θ c.charts Xp = Xp := by
      change chartInvolutionLinear c Xp = _
      simp only [Xp, map_smul, map_add]
      change b • (θ c.charts X.1 + θ c.charts (θ c.charts X.1)) = _
      rw [transportedInvolution_transportedInvolution, add_comm]
    have hinv : cmConjugation E K k⁻¹ = -(k⁻¹) := by rw [map_inv₀, hk, inv_neg]
    let H : Submodule F Matrices := chartHeightBlock d
    have hXθ : θ c.charts X.1 ∈ H := involution_preservesHeight c X.2
    have hm : Xm ∈ H := H.smul_mem b (H.sub_mem X.2 hXθ)
    have hp : Xp ∈ H := H.smul_mem b (H.add_mem X.2 hXθ)
    refine ⟨(⟨Xm, (mem_chartSkewHeight d _).2 ⟨hm, hXm⟩⟩,
      ⟨centerScale k⁻¹ Xp, (mem_chartSkewHeight d _).2 ⟨centerScale_preservesHeight _ hp, by
        rw [involution_centerScale_anti c _ hinv, hXp]⟩⟩), ?_⟩
    apply Subtype.ext
    change Xm + centerScale k (centerScale k⁻¹ Xp) = X.1
    rw [centerScale_mul, mul_inv_cancel₀ hk0, centerScale_one]
    change b • (X.1 - θ c.charts X.1) + b • (X.1 + θ c.charts X.1) = X.1
    rw [← smul_add, show X.1 - θ c.charts X.1 + (X.1 + θ c.charts X.1) = X.1 + X.1 by abel,
      ← two_smul F, smul_smul, inv_mul_cancel₀ htwo, one_smul]

private theorem centerScale_langDifference (k : K) (a : Places → Fin n → Fˣ) (X : Matrices) :
    centerScale k (langDifference a X) = langDifference a (centerScale k X) := by
  funext w i j
  rw [centerScale_entry]
  change algebraMap K (w.1.adicCompletion K) k * (langFactor a w i j • X w i j) =
    langFactor a w i j • centerScale k X w i j
  rw [centerScale_entry, Algebra.mul_smul_comm]

private theorem langHeightMap_det_eq_sq {t : c.torus} {a : Places → Fin n → Fˣ}
    (ha : HasChartDiagonal c t a) (d : Fin n) :
    (langHeightMap a d).det = (langSkewMap c ha d).det ^ 2 := by
  let (w : Places) : Module.Finite F (w.1.adicCompletion K) := FiniteExtension.local_finite p w.1
  obtain ⟨k, hk0, hk⟩ := exists_antiInvariant_scalar (E := E) (K := K)
  let e := LinearEquiv.ofBijective (skewPair c d k) (skewPair_bijective c d hk0 hk)
  let L := langSkewMap c ha d
  have h : (e : _ →ₗ[F] _).comp ((L.prodMap L).comp (e.symm : _ →ₗ[F] _)) =
      langHeightMap a d := by
    apply LinearMap.ext
    intro X
    obtain ⟨Y, rfl⟩ := e.surjective X
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    change langDifference a Y.1.1 + centerScale k (langDifference a Y.2.1) =
      langDifference a (Y.1.1 + centerScale k Y.2.1)
    rw [map_add, centerScale_langDifference]
  rw [← h, LinearMap.det_conj, LinearMap.det_prodMap, pow_two]

private abbrev HeightEntry (d : Fin n) :=
  {q : Fin n × Fin n // q.2.val = q.1.val + d.val + 1}

private def heightEntries (d : Fin n) : chartHeightBlock (K := K) (p := p) d ≃ₗ[F]
    (∀ v : Places × HeightEntry d, v.1.1.adicCompletion K) where
  toFun X v := X.1 v.1 v.2.1.1 v.2.1.2
  invFun x := ⟨fun w i j => if h : j.val = i.val + d.val + 1 then x (w, ⟨(i, j), h⟩) else 0,
    fun _ _ _ h => dite_eq_right h⟩
  left_inv X := by
    apply Subtype.ext
    funext w i j
    change (if h : j.val = i.val + d.val + 1 then X.1 w i j else 0) = X.1 w i j
    split
    · rfl
    · exact (X.2 w i j ‹_›).symm
  right_inv x := by
    funext v
    exact dite_eq_left v.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem langHeightMap_det {a : Places → Fin n → Fˣ} (d : Fin n)
    (hp : IsUnramifiedAt p K) :
    (langHeightMap a d).det = ∏ w, ∏ v : HeightEntry d,
      langFactor a w v.1.1 v.1.2 ^ inertiaDegree w := by
  classical
  let (w : Places) : Module.Finite F (w.1.adicCompletion K) := FiniteExtension.local_finite p w.1
  let V := Places × HeightEntry d
  let e := heightEntries (K := K) (p := p) d
  let L : (∀ v : V, v.1.1.adicCompletion K) →ₗ[F] (∀ v : V, v.1.1.adicCompletion K) :=
    (e : _ →ₗ[F] _) ∘ₗ langHeightMap a d ∘ₗ (e.symm : _ →ₗ[F] _)
  let f (v : V) := langFactor a v.1 v.2.1.1 v.2.1.2
  have hL (x : ∀ v : V, v.1.1.adicCompletion K) (v : V) : L x v = f v • x v := by
    change f v • (e (e.symm x) v) = f v • x v
    rw [e.apply_symm_apply]
  let b := Pi.basis (fun v : V => Module.finBasis F (v.1.1.adicCompletion K))
  have hb (j : Σ v : V, Fin (Module.finrank F (v.1.1.adicCompletion K))) :
      L (b j) = f j.1 • b j := by
    funext v
    rw [hL, Pi.smul_apply]
    by_cases h : v = j.1
    · rw [h]
    · have hzero : b j v = 0 := by
        simp [b, Pi.basis_apply, Pi.single_eq_of_ne h]
      rw [hzero, smul_zero, smul_zero]
  have hmat : LinearMap.toMatrix b b L = Matrix.diagonal fun j => f j.1 := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb, map_smul, Module.Basis.repr_self, Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h, smul_eq_mul]
  have hdeg (w : Places) : Module.finrank F (w.1.adicCompletion K) = inertiaDegree w := by
    rw [localDegree_eq, hp w, one_mul]
  calc
    _ = L.det := (LinearMap.det_conj _ _).symm
    _ = ∏ j : Σ v : V, Fin (Module.finrank F (v.1.1.adicCompletion K)), f j.1 := by
      rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
    _ = _ := by
      simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hdeg, f]
      rw [← Finset.prod_product', Finset.univ_product_univ]

private def heightEntryEquiv (n : ℕ) :
    (Σ d : Fin n, HeightEntry d) ≃ (Σ i : Fin n, {j : Fin n // i < j}) where
  toFun v := ⟨v.2.1.1, v.2.1.2, by have := v.2.2; change _ < _; omega⟩
  invFun v := ⟨⟨v.2.1.val - v.1.val - 1, by omega⟩, ⟨(v.1, v.2.1), by
    have := Fin.lt_def.mp v.2.2
    simp only
    omega⟩⟩
  left_inv := by
    rintro ⟨d, ⟨⟨i, j⟩, h⟩⟩
    apply Sigma.subtype_ext
    · apply Fin.ext
      change j.val - i.val - 1 = d.val
      change j.val = i.val + d.val + 1 at h
      omega
    · rfl
  right_inv := by rintro ⟨i, j, h⟩; rfl

private theorem prod_heightEntries {M : Type*} [CommMonoid M] (g : Fin n → Fin n → M) :
    (∏ d : Fin n, ∏ v : HeightEntry d, g v.1.1 v.1.2) = ∏ i, ∏ j ∈ Finset.Ioi i, g i j := by
  classical
  rw [← Fintype.prod_sigma']
  calc
    _ = ∏ v : Σ i : Fin n, {j : Fin n // i < j}, g v.1 v.2.1 :=
      Fintype.prod_equiv (heightEntryEquiv n) _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.prod_sigma' (fun (i : Fin n) (j : {j : Fin n // i < j}) => g i j)]
      exact Finset.prod_congr rfl fun i _ =>
        (Finset.prod_subtype (Finset.Ioi i) (fun _ => Finset.mem_Ioi) _).symm

set_option maxHeartbeats 600000 in
/-- Invertibility and the squared modulus of the regular diagonal Lang blocks. -/
theorem chartLangModulus (hp : IsUnramifiedAt p K) : ChartLangModulusStatement c hp := by
  intro t a ha hinj
  let D := langSkewEquiv c ha hinj
  refine ⟨D, fun d X => langDifference_eq c ha X.1, ?_⟩
  have h (d : Fin n) :
      (↑(distribHaarChar F (LinearEquiv.det (D d))) : ℝ) ^ 2 =
        LocalField.residueNormalizedAbsoluteValue F (langHeightMap a d).det := by
    rw [HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue, ← map_pow,
      LinearEquiv.coe_det, langHeightMap_det_eq_sq c ha]
    rfl
  change ((↑(chartBlocksModulus c D) : ℝ) ^ 2) = _
  rw [chartBlocksModulus, NNReal.coe_prod, ← Finset.prod_pow]
  simp only [h, langHeightMap_det _ hp, map_prod, map_pow]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun w _ =>
    prod_heightEntries (fun i j => LocalField.residueNormalizedAbsoluteValue F
      (langFactor a w i j) ^ inertiaDegree w)

end Langlands.Shimura.KottwitzUnramified.Satake
