import Langlands.Covering.KazhdanPatterson.KPAdelicPowerCharacter
import Langlands.KTheory.NumberFieldIdelicHilbert

/-! # The multiplicative defect of the adelic coroot lift -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open NumberField KTheory Langlands.KTheory Langlands.Global
open NormalizedTwoCocycle.Extension (inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

private theorem unitsAt_eq_idelePlaceComponent (v : NumberFieldPlace K) (a : IdeleGroup K) :
    Units.map ((RestrictedProduct.evalRingHom (placeCompletion K) v).comp
        (kpNumberFieldAdeleEquiv (K := K)).symm.toRingHom).toMonoidHom
        (IdeleGroup.equivAdeleRingUnits a) = idelePlaceComponent v a := by
  apply Units.ext
  cases v <;> rfl

omit [NumberField K] [NeZero n] in
private theorem rootsOfUnity_pow_degree (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ v : NumberFieldPlace K, ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "L" => fun hij a => kpAdelicCorootLift D₀ hij (IdeleGroup.equivAdeleRingUnits a)

include hcoeff in
/-- In the Hilbert-symbol cover the defect of the canonical coroot lift is the
arithmetic idelic Hilbert pairing. -/
theorem kpAdelicCorootLift_mul {i j : Fin r} (hij : i ≠ j) (a b : IdeleGroup K) :
    L hij a * L hij b = inl (D₀).cocycle (ideleHilbertPairing hζ a b) * L hij (a * b) := by
  have hrep (t : IdeleGroup K) :
      ∃ x : (D₀).RestrictedLocalCovers, (D₀).coverMap x = L hij t ∧
        ∀ v : NumberFieldPlace K, x v =
          kpLocalCorootLift ((D₀).localCocycle v) n hij (idelePlaceComponent v t) := by
    obtain ⟨x, hx, h⟩ := exists_kpAdelicCorootLift_family D₀ rootsOfUnity_pow_degree hij
      (IdeleGroup.equivAdeleRingUnits t)
    exact ⟨x, hx, fun v => (h v).trans (congrArg _ (unitsAt_eq_idelePlaceComponent v t))⟩
  obtain ⟨x, hx, hxv⟩ := hrep a
  obtain ⟨y, hy, hyv⟩ := hrep b
  obtain ⟨z, hz, hzv⟩ := hrep (a * b)
  let d := x * y * z⁻¹
  have hd (v : NumberFieldPlace K) :
      d v = inl ((D₀).localCocycle v) (ideleHilbertFactor hζ a b v) := by
    change x v * y v * (z v)⁻¹ = _
    rw [hxv, hyv, hzv, map_mul]
    have hn : (n : placeCompletion K v) ≠ 0 := by
      let f := (RestrictedProduct.evalRingHom (placeCompletion K) v).comp
        ((kpNumberFieldAdeleEquiv (K := K)).symm.toRingHom.comp (algebraMap K (Adeles K)))
      rw [← map_natCast f]
      exact (map_ne_zero f).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
    have h := kpLevelNormalizedCorootLift_defect (hc v) (ρ v) (s v)
      (kpNumberFieldPlacePairing hζ v) c hn rootsOfUnity_pow_degree hij
      (idelePlaceComponent v a) (idelePlaceComponent v b)
    rw [hcoeff] at h
    have hsymbol : (kpNumberFieldPlacePairing hζ v
          (idelePlaceComponent v a) (idelePlaceComponent v b))⁻¹ =
        ideleHilbertFactor hζ a b v := by
      change (ideleHilbertFactor hζ a b v)⁻¹⁻¹ = _
      exact inv_inv _
    rw [hsymbol] at h
    exact h
  apply mul_inv_eq_iff_eq_mul.mp
  rw [← hx, ← hy, ← hz, ← map_mul, ← map_inv, ← map_mul]
  change (D₀).coverMap d = _
  apply NormalizedTwoCocycle.Extension.ext
  · rw [(D₀).coverMap_left]
    exact finprod_congr fun v => congrArg NormalizedTwoCocycle.Extension.left (hd v)
  · apply RestrictedProduct.ext
    intro v
    rw [(D₀).coverMap_right_apply, hd]
    rfl

/-- Principal translation of a coroot coefficient of a genuine function that
is left invariant under the split rational torus. -/
def KPCorootPrincipalTranslationStatement : Prop :=
  (∀ v : NumberFieldPlace K, ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹) →
  ∀ (σ : RationalGL K r →* (D₀).cocycle.Extension),
    (∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ) →
  ∀ (ε : rootsOfUnity n K →* ℂˣ) (f : (D₀).cocycle.Extension → ℂ),
    (∀ a g, f (inl (D₀).cocycle a * g) = (ε a : ℂ) * f g) →
    (∀ (t : Fin r → Kˣ) g, f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * g) = f g) →
  ∀ {i j : Fin r} (hij : i ≠ j) (a : IdeleGroup K) (b : Kˣ) (g : (D₀).cocycle.Extension),
    f (L hij (IdeleGroup.principalIdele K b * a) * g) =
      (ε (ideleHilbertPairing hζ a (IdeleGroup.principalIdele K b)) : ℂ) * f (L hij a * g)

theorem kpCorootPrincipalTranslation : KPCorootPrincipalTranslationStatement hζ c hc ρ hJ s hs := by
  intro hcoeff σ hσ ε f hε hf i j hij a b g
  let t := IdeleGroup.principalIdele K b
  let B := ideleHilbertPairing hζ t a
  have ht : IdeleGroup.equivAdeleRingUnits t = diagonalUnits K b :=
    IdeleGroup.equivAdeleRingUnits.apply_symm_apply _
  have hp : L hij t = σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (fun k =>
      if k = i then b else if k = j then b⁻¹ else 1)) := by
    change kpAdelicCorootLift D₀ hij (IdeleGroup.equivAdeleRingUnits t) = _
    rw [ht]
    exact kpAdelicCorootLift_rational D₀ rootsOfUnity_pow_degree σ hσ hij b
  have hm := kpAdelicCorootLift_mul hζ c hc ρ hJ s hs hcoeff hij t a
  have hvalue : (ε B : ℂ) * f (L hij (t * a) * g) = f (L hij a * g) := by
    rw [← hε, ← mul_assoc, ← hm, mul_assoc, hp, hf]
  change f (L hij (t * a) * g) = (ε (ideleHilbertPairing hζ a t) : ℂ) * f (L hij a * g)
  rw [ideleHilbertPairing_swap hζ t a]
  change _ = (ε B⁻¹ : ℂ) * _
  rw [← hvalue, ← mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
    Units.val_one, one_mul]

end Langlands.KazhdanPatterson.WeilHilbertSymbol
