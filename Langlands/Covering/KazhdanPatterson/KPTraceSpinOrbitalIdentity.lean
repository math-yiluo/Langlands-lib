import Langlands.Covering.KazhdanPatterson.KPTraceRealSignedSquare
import Langlands.Covering.KazhdanPatterson.KPTraceAbelTranslation
import Langlands.TraceFormula.CyclicInductionLocalMatching

/-! # Reduction to an orbital integral identity over the real numbers -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open GeneralLinear KTheory NumberField WeilHilbertSymbol BaseChange TraceFormula QuotientIntegration
open JacquetLanglands _root_.MeasureTheory _root_.MeasureTheory.Measure
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open scoped Classical CompactlySupported Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction realSpinKPTopology realSpinKP_isTopologicalGroup
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

/-- Matching the two Weyl-weighted integrals on the quotient by the centralizer of
`x`, in real spin coordinates. The square has distinct complex eigenvalues. -/
def RealSpinOrbitalIdentity (m : ℕ) (c : ℤ) : Prop :=
  ∀ (f : C_c(GeneralLinear m ℝ,ℂ)) (u : (realSpinKPCocycle m c).Extension → ℂ),
    (realSpinKPModel m c).IsAbelPair f u →
    ∀ (x : GeneralLinear m ℝ) (g : GeneralLinear m ℂ) (z : Fin m → ℂˣ),
      g⁻¹ * Matrix.GeneralLinearGroup.map Complex.ofRealHom x * g = diagonalUnits z →
      Function.Injective (z ^ 2) →
      ∀ ν : Measure (LeftQuotient (glCentralizer x)), ν.Regular →
        (∀ y, MeasurePreserving (rightTranslate _ y) ν ν) →
        (Real.sqrt ‖weylDiscriminant x‖ : ℂ) * orbitalIntegral x ν f =
        (Real.sqrt ‖weylDiscriminant (x ^ 2)‖ : ℂ) * orbitalIntegral x ν
          (u ∘ realSignedSquare c (kpTraceRealRootSign fun i => (z i : ℂ)))

namespace RealSpinCover
variable {m : ℕ} {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

theorem isAbelPair_of_pullback (D : RealSpinCover m G) (e : H ≃ₜ* G)
    {f : C_c(GeneralLinear m ℝ,ℂ)} {u : H → ℂ} (h : (D.pullback e).IsAbelPair f u) :
    D.IsAbelPair f (u ∘ e.symm) := by
  obtain ⟨hl,hr,hu,hk,hu',ha⟩ := h
  refine ⟨hl,hr,hu.comp e.symm.continuous, hk.comp_homeomorph e.symm.toHomeomorph,
    ⟨⟨?_,?_,?_⟩,?_⟩,ha⟩
  · intro g
    simp only [Function.comp_apply,map_mul]
    exact hu'.radial.spin (e.symm g)
  · intro s g
    simp only [Function.comp_apply,map_mul]
    exact hu'.radial.rotate s (e.symm g)
  · intro i d hd g
    simp only [Function.comp_apply,map_mul]
    apply hu'.radial.reflect i
    change D.proj (e (e.symm d)) = _
    rwa [e.apply_symm_apply]
  · intro g hg
    apply hu'.vanish
    change ¬ 0 < (D.proj (e (e.symm g))).val.det
    rw [e.apply_symm_apply]
    exact hg
end RealSpinCover

section Quotient
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
local notation "Z" => fun x => twistedCentralizer (MonoidHom.id _) x

private theorem invariant_quotientEquiv (p : G ≃ₜ* H) (x : G) (ν : Measure (LeftQuotient (Z x)))
    (hi : ∀ y, MeasurePreserving (rightTranslate _ y) ν ν) (g : H) :
    let μ := ν.map (WeightedOrbitalEquiv.quotientEquiv p x)
    MeasurePreserving (rightTranslate _ g) μ μ := by
  let j := WeightedOrbitalEquiv.quotientEquiv p x
  have he : rightTranslate (Z (p x)) g ∘ j = j ∘ rightTranslate (Z x) (p.symm g) := by
    funext q
    induction q using Quotient.inductionOn with
    | h y =>
      change leftQuotientMap (Z (p x)) (p y * g) = leftQuotientMap (Z (p x)) (p (y * p.symm g))
      rw [map_mul,p.apply_symm_apply]
  refine ⟨(rightTranslate _ g).measurable, ?_⟩
  rw [Measure.map_map (rightTranslate _ g).measurable j.measurable,he,
    ← Measure.map_map j.measurable (hi _).measurable,(hi _).map_eq]
end Quotient

namespace KPTraceCoverData
open NumberField.InfinitePlace.Completion
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {c : ℤ}
    {hζ : (primitiveRoots 2 K).Nonempty} (C : KPTraceCoverData hζ (r+1) c)
    {v : NumberField.InfinitePlace K} (hv : v.IsReal)
local notation "w" => (Sum.inr v : KTheory.NumberFieldPlace K)
local notation "F" => (placeCompletion K w)
local notation "B" => (baseChange K F (r+1))
local notation "S" => (C.datum.localCocycle w)
local notation "A" => (NormalizedTwoCocycle.Extension S)
local notation "e" => (C.realPlaceSpinIso hv)
local notation "p" => (realLinearModel hv (r+1))
private local instance : TopologicalSpace A := C.topology w

theorem realLinearModel_complexify (x : GeneralLinear (r+1) K) :
    Matrix.GeneralLinearGroup.map Complex.ofRealHom (p (B x)) =
      Matrix.GeneralLinearGroup.map v.embedding x := by
  apply Units.ext
  ext i j
  change ((ringEquivRealOfIsReal hv (algebraMap K v.Completion (x.val i j)) : ℝ) : ℂ) =
    v.embedding (x.val i j)
  rw [ringEquivRealOfIsReal_apply, extensionEmbeddingOfIsReal_apply]
  exact (extensionEmbedding_coe v ((WithAbs.equiv v.1).symm (x.val i j))).trans
    (congrArg v.embedding ((WithAbs.equiv v.1).apply_symm_apply _))

theorem realLinearModel_weyl (x : GeneralLinear (r+1) K) :
    kpTracePlaceWeyl x w = Real.sqrt ‖weylDiscriminant (p (B x))‖ := by
  let φ := ringEquivRealOfIsReal hv
  have hi : Isometry φ := isometry_extensionEmbeddingOfIsReal hv
  have hn (a : K) : ‖φ (algebraMap K v.Completion a)‖ = v a := by
    rw [hi.norm_map_of_map_zero (map_zero φ), InfinitePlace.Completion.algebraMap_apply,
      ← (WithAbs.equiv v.1).apply_symm_apply a]
    exact InfinitePlace.Completion.norm_coe (v := v) _
  change Real.sqrt (v (weylDiscriminant x) ^ v.mult) =
    Real.sqrt ‖weylDiscriminant (Matrix.GeneralLinearGroup.map φ.toRingHom (B x))‖
  rw [hv.mult_eq_one,pow_one,← map_weylDiscriminant,← hn]
  change _ = Real.sqrt ‖φ (weylDiscriminant
    (Matrix.GeneralLinearGroup.map (algebraMap K v.Completion) x))‖
  rw [← map_weylDiscriminant]

omit [NumberField K] in
private theorem square_injective (x : GeneralLinear (r+1) K) (hx : IsRegularSemisimple (x ^ 2))
    (g : GeneralLinear (r+1) ℂ) (z : Fin (r+1) → ℂˣ)
    (hz : g⁻¹ * Matrix.GeneralLinearGroup.map v.embedding x * g = diagonalUnits z) :
    Function.Injective (z ^ 2) := by
  have he : g⁻¹ * Matrix.GeneralLinearGroup.map v.embedding (x ^ 2) * g = diagonalUnits (z ^ 2) := by
    rw [map_pow, map_pow, ← hz, sq, sq]; group
  have hs : ((x ^ 2).val.charpoly.map v.embedding).Separable :=
    (show (x ^ 2).val.charpoly.Separable from hx).map
  rw [← Matrix.charpoly_map] at hs
  change (Matrix.GeneralLinearGroup.map v.embedding (x ^ 2)).val.charpoly.Separable at hs
  rw [← BaseChange.charpoly_conj g,he,diagonalUnits_val,Matrix.charpoly_diagonal,
    Polynomial.separable_prod_X_sub_C_iff] at hs
  exact fun _ _ h => hs (congrArg Units.val h)

theorem realAbelTransfer_of_spinOrbitalIdentity (h : RealSpinOrbitalIdentity (r+1) c) :
    C.RealAbelTransfer hv := by
  apply C.realAbelTransfer_of_match hv
  intro f u hu x hx g z hz ν hν hi
  have ha := (realSpinKPModel (r+1) c).isAbelPair_of_pullback e hu
  let j := WeightedOrbitalEquiv.quotientEquiv p (B x)
  have hreg : (ν.map j).Regular := Measure.Regular.map j
  have hdiag := hz
  rw [← realLinearModel_complexify hv] at hdiag
  have he := h f _ ha (p (B x)) g z hdiag (square_injective x hx.1 g z hz)
    (ν.map j) hreg (invariant_quotientEquiv p (B x) ν hi)
  dsimp only [j] at he
  rw [orbitalIntegral_map_quotientEquiv, orbitalIntegral_map_quotientEquiv] at he
  rw [realLinearModel_weyl hv,realLinearModel_weyl hv,map_pow,map_pow,
    kpTraceArchStarSign, ite_eq_left hv, C.coverOrbitalIntegral_realSignedSquare hv]
  exact he

end KPTraceCoverData

theorem kpTraceArchPowers_of_spinOrbitalIdentity
    (h : ∀ (r : ℕ), 0 < r → ∀ c : ℤ, RealSpinOrbitalIdentity (r+1) c) :
    KPTraceArchPowersStatement := by
  apply kpTraceArchPowers_of_real
  intro K _ _ hζ r hr c C v hv
  exact C.admitsDoubleMatch_of_abelTransfer hv (C.realAbelTransfer_of_spinOrbitalIdentity hv (h r hr c))

end Langlands.KazhdanPatterson
