import Langlands.Covering.KazhdanPatterson.KPTraceDeterminantDegree
import Langlands.Covering.KazhdanPatterson.KPTraceDualTuple
import Langlands.Covering.KazhdanPatterson.KPStandardCosetDetermination
import Langlands.Covering.KazhdanPatterson.KPTraceInsertionWord
import Langlands.Representation.Hecke.UnimodularStar

/-! # The compact Hecke letters of a spherical transfer -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Set Hecke Hecke.TestFunction Hecke.HeckeAlgebra.Corner
open GeneralLinear (scalar)
open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open scoped ComplexConjugate
attribute [local instance] trivialCoefficientAction

section Letter
variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {U : OpenSubgroup X} {hU : IsCompact (U : Set X)} {μ : Measure X} [μ.IsHaarMeasure]

/-- The function of a compact corner element or its adjoint, as indicated by the flag. -/
def kpTraceCornerLetter (B : HeckeAlgebra.Corner μ U hU) (b : Bool) : X → ℂ :=
  ⇑(if b then star B else B)

omit [IsTopologicalGroup X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private theorem mem_inv (x g : X) : x⁻¹ ∈ doubleCosetSet U g ↔ x ∈ doubleCosetSet U g⁻¹ := by
  rw [mem_doubleCosetSet, mem_doubleCosetSet]
  constructor
  · rintro ⟨u, hu, v, hv, he⟩
    exact ⟨v⁻¹, U.inv_mem hv, u⁻¹, U.inv_mem hu, by rw [← inv_inv x, he, mul_inv_rev,
      mul_inv_rev, mul_assoc]⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨v⁻¹, U.inv_mem hv, u⁻¹, U.inv_mem hu, by rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]⟩

theorem kpTraceCornerLetter.doubleCoset_apply (g : X) (b : Bool) {c : ℂ} (hc : conj c = c) :
    kpTraceCornerLetter (c • HeckeAlgebra.Corner.doubleCoset U hU μ g) b =
      fun x => c * doubleCoset U hU μ (if b then g⁻¹ else g) x := by
  cases b with
  | false => rfl
  | true =>
    funext x
    change conj (c * doubleCoset U hU μ g x⁻¹) = c * doubleCoset U hU μ g⁻¹ x
    rw [map_mul, hc, HeckeAlgebra.Corner.doubleCoset_apply, HeckeAlgebra.Corner.doubleCoset_apply]
    by_cases hx : x ∈ doubleCosetSet U g⁻¹
    · rw [indicator_of_mem hx, indicator_of_mem ((mem_inv x g).2 hx)]
      simp
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt (mem_inv x g).1 hx)]
      simp

theorem kpTraceInsert.cornerLetter {Y C A : Type} [Group Y] [Group C] [Group A]
    {L : Subgroup Y} {ζ : C →* Y} {χ : C →* ℂˣ} {d : Y →* A}
    (e : X ≃* Y) (hL : ∀ x, e x ∈ L ↔ x ∈ U)
    (hz : ∀ c y, Commute (ζ c) y) (hd : kpTraceCentralKernel L ζ χ d)
    (g : X) (b : Bool) {c : ℂ} (hc : conj c = c) (hne : c ≠ 0) {φ ψ : Y → ℂ}
    (hφ : IsSphericalCosetFunction L ζ χ (if b then (e g)⁻¹ else e g) c φ)
    (hψ : IsSphericalHeckeFunction L ζ χ ψ) :
    kpTraceInsert μ e (kpTraceCornerLetter (c • HeckeAlgebra.Corner.doubleCoset U hU μ g) b) ψ =
      sphericalConvolution L ζ φ ψ := by
  rw [kpTraceCornerLetter.doubleCoset_apply g b hc]
  apply kpTraceInsert.doubleCoset U hU μ e hL hz hd _ hne _ hψ
  rw [apply_ite e, map_inv]
  exact hφ

end Letter

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
  {χ : Fˣ →* ℂˣ} {η : Subgroup.center σ.Extension →* ℂˣ}
  {T : (GeneralLinear (r+1) F → ℂ) →ₗ[ℂ] (σ.Extension → ℂ)}
local notation "G" => GeneralLinear (r+1) F
local notation "K" => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)
local notation "Z" => Subgroup.subtype (Subgroup.center σ.Extension)
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F
local notation "δ" => kpDiagonalHalfModulus F
local notation "t" => fun a : Fin (r+1) → Fˣ => sectionMap σ (diagonalUnits (a ^ n))

/-- Matching of the two normalized Cartan functions on every dominant tuple. -/
def kpTraceCartanTransfer (D : LocalSplitData (projection σ)) (χ : Fˣ →* ℂˣ)
    (η : Subgroup.center σ.Extension →* ℂˣ) (T : (G → ℂ) →ₗ[ℂ] (σ.Extension → ℂ)) : Prop :=
  ∀ a : Fin (r+1) → Fˣ, Monotone (fun j => absF (a j : F)) → ∃ φ,
    IsSphericalCosetFunction K scalar χ (diagonalUnits a) (δ a) φ ∧
    IsSphericalCosetFunction D.lift.range Z η ((t) a) (δ (a ^ n)) (T φ)

theorem kpTraceCartanTransfer.inverse (hT : kpTraceCartanTransfer D χ η T)
    (hD : D.base.toSubgroup = K)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ a b : Fin (r+1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
    {a : Fin (r+1) → Fˣ} (ha : Monotone fun j => absF (a j : F)) (b : Bool) :
    ∃ φ, IsSphericalCosetFunction K scalar χ
      (if b then (diagonalUnits a)⁻¹ else diagonalUnits a) 1 φ ∧
      IsSphericalCosetFunction D.lift.range Z η (if b then ((t) a)⁻¹ else (t) a)
        ((δ (a ^ n) : ℂ) / (δ a : ℂ)) (T φ) := by
  obtain ⟨φ, hφ, hψ⟩ : ∃ φ, IsSphericalCosetFunction K scalar χ
      (if b then (diagonalUnits a)⁻¹ else diagonalUnits a) (δ a) φ ∧
      IsSphericalCosetFunction D.lift.range Z η (if b then ((t) a)⁻¹ else (t) a)
        (δ (a ^ n)) (T φ) := by
    cases b with
    | false => exact hT a ha
    | true =>
      obtain ⟨φ, hφ, hψ⟩ := hT _ (kpTraceDualTuple.dominant ha)
      exact ⟨φ, kpTraceDualTuple.linear hφ, kpTraceDualTuple.cover hD H c hA hσ hψ⟩
  refine ⟨(δ a : ℂ)⁻¹ • φ, ?_, ?_⟩
  · simpa only [inv_mul_cancel₀ (kpDiagonalHalfModulus_ne_zero a)] using hφ.smul K χ (δ a : ℂ)⁻¹
  · rw [map_smul, div_eq_inv_mul]
    exact hψ.smul _ η _

theorem kpTraceCartanTransfer.unit (hT : kpTraceCartanTransfer D χ η T)
    {f : G → ℂ} {u : σ.Extension → ℂ}
    (hf : IsSphericalCosetFunction K scalar χ 1 1 f)
    (hu : IsSphericalCosetFunction D.lift.range Z η 1 1 u) : T f = u := by
  obtain ⟨φ,hφ,hψ⟩ := hT 1 (fun _ _ _ => le_rfl)
  have hm : δ (1 : Fin (r+1) → Fˣ) = 1 := by simp [kpDiagonalHalfModulus]
  rw [map_one, hm, Complex.ofReal_one] at hφ
  simp only [one_pow, map_one, hm, Complex.ofReal_one] at hψ
  rw [sphericalCosetFunction_unique K χ hf hφ]
  exact sphericalCosetFunction_unique _ η hψ hu

variable {X B : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [Group B]
  [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] [T2Space σ.Extension]
  [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
  (μ : Measure X) [μ.IsHaarMeasure] (U : OpenSubgroup X) (hU : IsCompact (U : Set X))
  (e : X ≃* GeneralLinear (r+1) F) (he : ∀ x, e x ∈ GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F) ↔ x ∈ U)
  (ν : Measure σ.Extension) [ν.IsHaarMeasure] (V : OpenSubgroup σ.Extension)
  (hV : IsCompact (V : Set σ.Extension)) (hLV : V.toSubgroup = D.lift.range)
  (j : σ.Extension ≃* B)
  (hl : kpTraceCentralKernel D.lift.range (Subgroup.center σ.Extension).subtype η ((kpTraceDeterminantDegree F (r+1)).comp (projection σ)))
  (hD : D.base.toSubgroup = GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ a b : Fin (r+1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (g : Fin (r+2) → X) (hg : ∀ i, e (g i) = diagonalUnits (kpStandardTuple r ϖ i))
set_option quotPrecheck false
local notation "L" => Fin (r+2) × Bool
local notation "P" => IsSphericalHeckeFunction (K) scalar χ
local notation "R" => IsSphericalHeckeFunction D.lift.range (Z) η
local notation "lTest" => fun z : L => kpTraceCornerLetter (doubleCoset U hU μ (g z.1)) z.2
local notation "rTest" => fun z : L => kpTraceCornerLetter (kpCoverStandardTest σ ν V hV ϖ z.1) z.2

include he hLV hl hD hA hσ hϖ hg in
set_option maxHeartbeats 900000 in
theorem kpTraceCartanTransfer.letter (hT : kpTraceCartanTransfer D χ η T)
    (ht : ∀ f, (P) f → (R) (T f))
    (hm : ∀ f, (P) f → ∀ v, (P) v → T (sphericalConvolution K scalar f v) =
      sphericalConvolution D.lift.range Z (T f) (T v))
    (z : L) {f : G → ℂ} {u : B → ℂ} (hf : (P) f) (hu : T f = u ∘ j) :
    (P) (kpTraceInsert μ e ((lTest) z) f) ∧ T (kpTraceInsert μ e ((lTest) z) f) =
      kpTraceInsert ν j ((rTest) z) u ∘ j := by
  have hZ (a : Fˣ) (x : G) : Commute (scalar a) x := Matrix.GeneralLinearGroup.scalar_commute a x
  have hZ' (a : Subgroup.center σ.Extension) (x : σ.Extension) : Commute a.val x :=
    (Subgroup.mem_center_iff.mp a.property x).symm
  obtain ⟨φ, hφ, hψ⟩ := hT.inverse hD H c hA hσ (kpStandardTuple_dominant hϖ z.1) z.2
  have hs := hφ.isSphericalHeckeFunction K χ hZ
  have hφ' := hφ
  rw [← hg z.1] at hφ'
  have h1 := kpTraceInsert.cornerLetter (μ := μ) (hU := hU) e he hZ
    (kpTraceCentralKernel.linear (Nat.succ_pos r) χ) (g z.1) z.2 (map_one _) one_ne_zero hφ' hf
  rw [one_smul] at h1
  rw [h1]
  constructor
  · apply sphericalConvolution_mem K hZ _ _ hs hf
    · exact GeneralLinearGroup.isCompact_integralSubgroup _ _
        (IsNonarchimedeanLocalField.isCompact_closedBall F 1)
    · rw [← hD]
      exact D.base.isOpen
  rw [hm _ hs _ hf]
  have hL (x : σ.Extension) : MulEquiv.refl σ.Extension x ∈ D.lift.range ↔ x ∈ V := by
    rw [← hLV]; rfl
  let a := kpStandardTuple r ϖ z.1
  have hn := div_ne_zero (kpDiagonalHalfModulus_ne_zero (a ^ n)) (kpDiagonalHalfModulus_ne_zero a)
  have h2 := kpTraceInsert.cornerLetter (μ := ν) (hU := hV) (MulEquiv.refl _) hL hZ' hl
    ((t) a) z.2 (c := (δ (a ^ n) : ℂ) / (δ a : ℂ)) (by simp) hn hψ (ht f hf)
  rw [← h2, hu]
  funext y
  apply integral_congr_ae
  filter_upwards with x
  change ((rTest) z) x * u (j (x⁻¹ * y)) = ((rTest) z) x * u ((j x)⁻¹ * j y)
  rw [map_mul, map_inv]

include he hLV hl hD hA hσ hϖ hg in
set_option maxHeartbeats 900000 in
/-- An ordered word in the standard compact tests and their adjoints, applied to
the spherical units, gives a pair related by the Cartan transfer. -/
theorem kpTraceCartanTransfer.word (hT : kpTraceCartanTransfer D χ η T)
    (ht : ∀ f, (P) f → (R) (T f))
    (hm : ∀ f, (P) f → ∀ v, (P) v → T (sphericalConvolution K scalar f v) =
      sphericalConvolution D.lift.range Z (T f) (T v))
    {f : G → ℂ} {u : B → ℂ}
    (hf : IsSphericalCosetFunction K scalar χ 1 1 f)
    (hu : IsSphericalCosetFunction D.lift.range Z η 1 1 (u ∘ j)) (l : List L) :
    let v := kpTraceInsertWord (X := fun _ : L => X) (fun _ => μ) (fun _ => ⇑e) (lTest) l f
    let w := kpTraceInsertWord (X := fun _ : L => σ.Extension) (fun _ => ν) (fun _ => ⇑j) (rTest) l u
    (P) v ∧ T v = w ∘ j := by
  induction l with
  | nil => exact ⟨hf.isSphericalHeckeFunction K χ
      (fun a x => Matrix.GeneralLinearGroup.scalar_commute a x), hT.unit hf hu⟩
  | cons z l ih =>
    exact hT.letter μ U hU e he ν V hV hLV j hl hD H c hA hσ hϖ g hg ht hm z ih.1 ih.2

end Langlands.KazhdanPatterson
