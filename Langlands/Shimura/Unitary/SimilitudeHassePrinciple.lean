import Langlands.Shimura.Unitary.NumberFieldSimilitudeHassePrinciple
import Langlands.Algebra.CentralSimple.LandherrDeterminantCriterion
import Langlands.Algebra.CentralSimple.LandherrEichlerStep
import Langlands.Algebra.CentralSimple.UnitaryRegularSplit
import Langlands.Global.SimilitudeNormMultiplier
import Langlands.Global.RealCompletionWeakApproximation
import Langlands.GroupScheme.Rational.NumberFieldQuaternionEllipticNorm

/-! # Gram equations for the similitude Hasse principle -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPoint
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

universe u

section DescendedGram

variable {k A I E : Type u} [Field k] [Ring A] [Algebra k A] [Fintype I]
  (b : Module.Basis I k A) (σ : AlgebraInvolution k A)
  [Field E] [Algebra k E] [FiniteDimensional k E] [IsGalois k E]

local notation "G" => groupScheme b σ
local notation "σE" => σ.baseChange E

private def gramPointInProduct : (G).affinePoints (CommAlgCat.of k E) →*
    ((E ⊗[k] A)ˣ × Eˣ) :=
  (σE).similitudes.subtype.comp (affinePointsEquiv b σ (CommAlgCat.of k E)).toMonoidHom

set_option maxHeartbeats 650000 in
/-- A rational similitude of the descended Gram form gives a coboundary in the
original similitude group. -/
theorem SimilitudeGramDescent.isTrivial_of_gram
    {ξ : Cocycle G (GaloisCocycle.cover k E)} (d : SimilitudeGramDescent b σ ξ)
    (x : Aˣ) (a : kˣ) (hx : d.gram = x * σ.units x * scalarUnits a) : ξ.IsTrivial := by
  let j : Aˣ →* (E ⊗[k] A)ˣ :=
    Units.map (Algebra.TensorProduct.includeRight : A →ₐ[k] E ⊗[k] A).toMonoidHom
  let c : Eˣ := Units.map (algebraMap k E).toMonoidHom a
  let p := d.primitive
  let v := d.multiplierPrimitive
  let w := p * j x
  let m := v * c⁻¹
  have hscalar : j (scalarUnits a) = scalarUnits c := by
    apply Units.ext
    exact (Algebra.TensorProduct.algebraMap_apply' (A := E) (B := A) (a : k)).symm
  have hstar : j (σ.units x) = (σE).units (j x) := rfl
  have hg : j x * (σE).units (j x) * scalarUnits c = p⁻¹ * (σE).units p⁻¹ * scalarUnits v := by
    rw [← hstar, ← hscalar, ← _root_.map_mul, ← _root_.map_mul, ← hx]
    exact Units.ext d.tensor_gram
  have hw : w * (σE).units w = scalarUnits m := by
    rw [← eq_mul_inv_iff_mul_eq] at hg
    change (p * j x) * (σE).units (p * j x) = scalarUnits (v * c⁻¹)
    rw [units_mul, _root_.map_mul, _root_.map_inv]
    calc
      _ = p * (j x * (σE).units (j x)) * (σE).units p := by simp only [mul_assoc]
      _ = _ := by
        rw [hg]
        simp only [mul_assoc, ← _root_.map_mul, ← _root_.map_inv]
        rw [(scalarUnits_commute (v * c⁻¹) ((σE).units p)).eq,
          ← mul_assoc ((σE).units p⁻¹), units_inv, inv_mul_cancel, one_mul, ← mul_assoc p,
          mul_inv_cancel, one_mul]
  let e := affinePointsEquiv b σ (CommAlgCat.of k E)
  let t : (σE).similitudes := ⟨(w, m), ((σE).mem_similitudes_iff_units _).mpr hw⟩
  let q := e.symm t
  have hq : gramPointInProduct (E := E) b σ q = (w, m) :=
    congrArg Subtype.val (e.apply_symm_apply t)
  have he : Function.Injective (gramPointInProduct (E := E) b σ) :=
    Subtype.val_injective.comp e.injective
  refine (GaloisCocycle.isTrivial_iff ξ).mpr ⟨q, fun s => he ?_⟩
  rw [_root_.map_mul, _root_.map_inv, hq]
  let f := Units.map (changeCoefficients (A := A) s.toAlgHom).toMonoidHom
  let g := Units.map s.toMonoidHom
  have hf : f (j x) = j x := Units.ext (by
    change changeCoefficients (A := A) s.toAlgHom (1 ⊗ₜ[k] (x : A)) = _
    simp [j])
  have hc : g c = c := Units.ext (s.commutes (a : k))
  have hsq : gramPointInProduct (E := E) b σ (conjugate k E G s q) = (f w, g m) := by
    let s' := CommAlgCat.ofHom s.toAlgHom
    have hn : e ((G).affinePointMap s' q) = σ.baseChangeMap s' (e q) :=
      affinePointsEquiv_naturality b σ s' q
    change ((e ((G).affinePointMap (CommAlgCat.ofHom s.toAlgHom) q) : (σE).similitudes) :
      (E ⊗[k] A)ˣ × Eˣ) = _
    rw [hn, show e q = t from e.apply_symm_apply t]
    rfl
  rw [hsq]
  apply Prod.ext
  · change (gramPointInProduct (E := E) b σ (GaloisCocycle.value ξ s)).1 = w * (f w)⁻¹
    rw [show (gramPointInProduct (E := E) b σ (GaloisCocycle.value ξ s)).1 =
      p * (f p)⁻¹ from d.unit_coboundary s]
    change p * (f p)⁻¹ = (p * j x) * (f (p * j x))⁻¹
    rw [_root_.map_mul, hf]
    group
  · change (gramPointInProduct (E := E) b σ (GaloisCocycle.value ξ s)).2 = m * (g m)⁻¹
    rw [show (gramPointInProduct (E := E) b σ (GaloisCocycle.value ξ s)).2 =
      v * (g v)⁻¹ from d.multiplier_coboundary s]
    change v * (g v)⁻¹ = (v * c⁻¹) * (g (v * c⁻¹))⁻¹
    rw [_root_.map_mul, _root_.map_inv, hc]
    group

end DescendedGram

section NumberFieldGram

open NumberField IsDedekindDomain
open Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints
open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root

variable {k M B : Type u} [Field k] [NumberField k] [Field M] [Algebra k M]
  [Algebra.IsQuadraticExtension k M] [Ring B] [Algebra M B] [Algebra k B]
  [IsScalarTower k M B] [FiniteDimensional M B] [Algebra.IsCentral M B] [IsSimpleRing B]

variable (σ : AlgebraInvolution k B)
  (hσ : ∀ a : M, σ (algebraMap M B a) = algebraMap M B (conjugation k M a))

private def extendGram (R : Type u) [CommRing R] [Algebra k R] : Bˣ →* (R ⊗[k] B)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : B →ₐ[k] R ⊗[k] B).toMonoidHom

private def extendScalar (R : Type u) [CommRing R] [Algebra k R] : kˣ →* Rˣ :=
  Units.map (algebraMap k R).toMonoidHom

local notation "scalarAt(" R ")" => extendScalar (k := k) R

omit [NumberField k] [IsSimpleRing B] in
private theorem extendGram_scalar (R : Type u) [CommRing R] [Algebra k R] (a : kˣ) :
    extendGram (k := k) R (scalarUnits (A := B) a) =
      scalarUnits (A := R ⊗[k] B) (scalarAt(R) a) :=
  Units.ext (Algebra.TensorProduct.algebraMap_apply' (A := R) (B := B) (a : k)).symm

omit [NumberField k] [IsSimpleRing B] in
private theorem extendGram_scaled (R : Type u) [CommRing R] [Algebra k R]
    (y : Bˣ) (c : kˣ) (x : (R ⊗[k] B)ˣ) (a : Rˣ)
    (hy : extendGram R y = x * (σ.baseChange R).units x * scalarUnits a) :
    extendGram R (y * scalarUnits c⁻¹) =
      x * (σ.baseChange R).units x * scalarUnits (a * (scalarAt(R) c)⁻¹) := by
  rw [_root_.map_mul, extendGram_scalar, _root_.map_inv (scalarAt(R)), hy,
    mul_assoc, _root_.map_mul (scalarUnits (A := R ⊗[k] B))]

private def coefficientNorm (R : Type u) [CommRing R] [Algebra k R] :
    (M ⊗[k] R)ˣ →* (M ⊗[k] R)ˣ :=
  MonoidHom.id _ * conjugateCoefficientUnit k M R

local notation "N[" R "]" => coefficientNorm (k := k) (M := M) R
local notation "i[" R "]" => scalarCoefficientUnit k M R

private theorem coefficientConj_scalar (R : Type u) [CommRing R] [Algebra k R] (a : Rˣ) :
    conjugateCoefficientUnit k M R (i[R] a) = i[R] a := by
  apply Units.ext
  change Landherr.tensorConj k M R ((1 : M) ⊗ₜ[k] (a : R)) = (1 : M) ⊗ₜ[k] (a : R)
  rw [Landherr.tensorConj_tmul, _root_.map_one]

private theorem coefficientNorm_scalar (R : Type u) [CommRing R] [Algebra k R] (a : Rˣ) :
    N[R] (i[R] a) = i[R] a ^ 2 := by
  change i[R] a * conjugateCoefficientUnit k M R (i[R] a) = _
  rw [coefficientConj_scalar, pow_two]

include hσ in
private theorem relativeNorm_of_gram (R : Type u) [CommRing R] [Algebra k R]
    (y x : (R ⊗[k] B)ˣ) (a : Rˣ)
    (hy : y = x * (σ.baseChange R).units x * scalarUnits a) :
    relativeNorm k M B R y = N[R] (relativeNorm k M B R x) * i[R] a ^ reducedDegree M B := by
  rw [hy, _root_.map_mul, _root_.map_mul, relativeNorm_involution σ hσ, relativeNorm_scalar]
  rfl

include hσ in
private theorem exists_relativeNorm_scalar (y : Bˣ) (hy : σ (y : B) = y) :
    ∃ c : kˣ, ∀ (R : Type u) [CommRing R] [Algebra k R],
      relativeNorm k M B R (extendGram R y) = i[R] (scalarAt(R) c) := by
  obtain ⟨c, hc⟩ := Landherr.exists_relNorm_eq_qm k M B (asFirstKind σ) hσ (y : B) hy
  have hc₀ : c ≠ 0 := by
    intro h
    have hu := Landherr.isUnit_relNorm k M B k (extendGram k y)
    change IsUnit (Landherr.relNorm k M B k ((1 : k) ⊗ₜ[k] (y : B))) at hu
    rw [hc, h] at hu
    simp [Landherr.qm] at hu
  refine ⟨Units.mk0 c hc₀, fun R _ _ => Units.ext ?_⟩
  change Landherr.relNorm k M B R ((1 : R) ⊗ₜ[k] (y : B)) =
    (1 : M) ⊗ₜ[k] algebraMap k R c
  have h := Landherr.relNorm_naturality k M B (Algebra.ofId k R) ((1 : k) ⊗ₜ[k] (y : B))
  rw [Algebra.TensorProduct.map_tmul, _root_.map_one, AlgHom.id_apply, hc,
    Landherr.map_qm, _root_.map_zero] at h
  simpa only [Landherr.qm, TensorProduct.tmul_zero, add_zero, Algebra.ofId_apply] using h

omit [FiniteDimensional M B] [Algebra.IsCentral M B] [IsSimpleRing B] in
include hσ in
private theorem factor_of_coefficientNorm (R : Type u) [CommRing R] [Algebra k R]
    (y x : (R ⊗[k] B)ˣ) (a : Rˣ)
    (hy : y = x * (σ.baseChange R).units x * scalarUnits a)
    (z : (M ⊗[k] R)ˣ) (hz : N[R] z = i[R] a) :
    ∃ t : (R ⊗[k] B)ˣ, y = t * (σ.baseChange R).units t := by
  let e := Algebra.TensorProduct.comm k M R
  let j := Units.map (((centerMap k M B R).restrictScalars k).comp e.toAlgHom).toMonoidHom
  have hconj : (σ.baseChange R).units (j z) = j (conjugateCoefficientUnit k M R z) := by
    apply Units.ext
    change (asFirstKind σ).baseChange R (centerMap k M B R (e (z : M ⊗[k] R))) =
      centerMap k M B R (e (Landherr.tensorConj k M R (z : M ⊗[k] R)))
    rw [baseChange_centerMap R (asFirstKind σ) hσ]
    apply congrArg (centerMap k M B R)
    generalize (z : M ⊗[k] R) = t
    induction t using TensorProduct.inductionOn with
    | tmul m r => rfl
    | add x₁ x₂ hx₁ hx₂ => simp only [_root_.map_add, hx₁, hx₂]
  have hscalar : j (i[R] a) = scalarUnits a := Units.ext (by
    change (a : R) ⊗ₜ[k] algebraMap M B (1 : M) = (a : R) ⊗ₜ[k] (1 : B)
    rw [_root_.map_one])
  refine ⟨x * j z, ?_⟩
  rw [hy, units_mul, hconj]
  symm
  calc
    _ = x * (j z * j (conjugateCoefficientUnit k M R z)) * (σ.baseChange R).units x := by
      simp only [mul_assoc]
    _ = _ := by
      rw [← _root_.map_mul]
      change x * j (N[R] z) * (σ.baseChange R).units x = _
      rw [hz, hscalar, mul_assoc x, (scalarUnits_commute _ _).eq, ← mul_assoc x]

private theorem exists_scalar_matching_infinitePlaces
    (a : ∀ v : InfinitePlace k, v.Completionˣ) :
    ∃ c : kˣ, ∀ v : InfinitePlace k, IsSquare
      ((a v : v.Completion) * (algebraMap k v.Completion (c : k))⁻¹) := by
  classical
  let negative : Set {v : InfinitePlace k // v.IsReal} :=
    {v | InfinitePlace.Completion.extensionEmbeddingOfIsReal v.2 (a v.1 : v.1.Completion) < 0}
  obtain ⟨c, hc, hneg, hpos⟩ := Global.exists_realPlace_signs k negative
  refine ⟨Units.mk0 c hc, fun v => ?_⟩
  by_cases hv : v.IsReal
  · let e := InfinitePlace.Completion.extensionEmbeddingOfIsReal hv
    apply Global.realCompletion_isSquare_of_nonneg hv
    have he : e (algebraMap k v.Completion c) = InfinitePlace.embedding_of_isReal hv c := by
      change e (((WithAbs.equiv v.1).symm c : WithAbs v.1) : v.Completion) = _
      rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe, RingEquiv.apply_symm_apply]
    change 0 ≤ e ((a v : v.Completion) * (algebraMap k v.Completion c)⁻¹)
    rw [_root_.map_mul, map_inv₀, he]
    by_cases h : (⟨v, hv⟩ : {v : InfinitePlace k // v.IsReal}) ∈ negative
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt h)
        (inv_nonpos.mpr (le_of_lt (hneg ⟨v, hv⟩ h)))
    · exact mul_nonneg (le_of_not_gt h) (inv_nonneg.mpr (le_of_lt (hpos ⟨v, hv⟩ h)))
  · exact Global.complexCompletion_isSquare (InfinitePlace.not_isReal_iff_isComplex.mp hv) _

include hσ in
set_option maxHeartbeats 900000 in
/-- A symmetric algebra unit which factors locally as a Gram times a scalar
factors in the same form over the number field. -/
theorem exists_similitudeGramFactor
    (y : Bˣ) (hy : σ (y : B) = y)
    (hlocal : ∀ v : Global.Place k,
      ∃ (x : (Global.placeCompletion k v ⊗[k] B)ˣ) (a : (Global.placeCompletion k v)ˣ),
        extendGram (Global.placeCompletion k v) y =
          x * (σ.baseChange (Global.placeCompletion k v)).units x * scalarUnits a) :
    ∃ (x : Bˣ) (c : kˣ), y = x * σ.units x * scalarUnits c := by
  let R := Global.placeCompletion k
  let scaled (c : kˣ) := y * scalarUnits c⁻¹
  have hsym (c : kˣ) : (asFirstKind σ) (scaled c : B) = (scaled c : B) := by
    change σ ((y : B) * algebraMap k B (↑c⁻¹ : k)) = (y : B) * algebraMap k B (↑c⁻¹ : k)
    rw [σ.apply_mul, σ.apply_algebraMap, hy]
    exact Algebra.commutes _ _
  have unscale (c : kˣ) (x : Bˣ) (hx : (scaled c : B) = x * (asFirstKind σ) x) :
      y = x * σ.units x * scalarUnits c := by
    have h : y * (scalarUnits c)⁻¹ = x * σ.units x := by
      rw [← _root_.map_inv]
      exact Units.ext hx
    exact (mul_inv_eq_iff_eq_mul.mp h)
  choose x a hx using hlocal
  have hscaled (v : Global.Place k) (c : kˣ) :
      extendGram (R v) (scaled c) =
        x v * (σ.baseChange (R v)).units (x v) * scalarUnits (a v * (scalarAt(R v) c)⁻¹) :=
    extendGram_scaled σ (R v) y c (x v) (a v) (hx v)
  rcases Nat.even_or_odd (reducedDegree M B) with ⟨m, hm⟩ | ⟨m, hm⟩
  · obtain ⟨c, hc⟩ := exists_scalar_matching_infinitePlaces (fun v => a (.inl v))
    have hinf (v : InfinitePlace k) : ∃ t : (v.Completion ⊗[k] B)ˣ,
        (1 : v.Completion) ⊗ₜ[k] (scaled c : B) = t * (asFirstKind σ).baseChange v.Completion t := by
      let a₀ : v.Completionˣ := a (.inl v)
      let a' : v.Completionˣ := a₀ * (scalarAt(v.Completion) c)⁻¹
      obtain ⟨r, hr⟩ := hc v
      have hr' : (a' : v.Completion) = r * r := by
        change (a₀ : v.Completion) * (↑((scalarAt(v.Completion) c)⁻¹) : v.Completion) = _
        rw [Units.val_inv_eq_inv_val]
        exact hr
      have hr₀ : r ≠ 0 := by
        intro h
        exact a'.ne_zero (by simp [hr', h])
      let t := Units.mk0 r hr₀
      have ht : N[v.Completion] (i[v.Completion] t) = i[v.Completion] a' := by
        rw [coefficientNorm_scalar, pow_two, ← _root_.map_mul]
        exact congrArg (i[v.Completion]) (Units.ext hr'.symm)
      let x' : (v.Completion ⊗[k] B)ˣ := x (.inl v)
      have hl' : extendGram v.Completion (scaled c) =
          x' * (σ.baseChange v.Completion).units x' * scalarUnits a' := hscaled (.inl v) c
      obtain ⟨z, hz⟩ := factor_of_coefficientNorm σ hσ v.Completion _ _ _ hl'
        (i[v.Completion] t) ht
      exact ⟨z, congrArg Units.val hz⟩
    have hfin (v : HeightOneSpectrum (𝓞 k)) :
        ∃ z : M ⊗[k] v.adicCompletion k,
          Landherr.relNorm k M B (v.adicCompletion k)
              ((1 : v.adicCompletion k) ⊗ₜ[k] (scaled c : B)) =
            z * Landherr.centerConj k M (v.adicCompletion k) z := by
      let K := v.adicCompletion k
      let a₀ : Kˣ := a (.inr v)
      let a' : Kˣ := a₀ * (scalarAt(K) c)⁻¹
      let x' : (K ⊗[k] B)ˣ := x (.inr v)
      let q := relativeNorm k M B K x'
      let z := q * i[K] a' ^ m
      have hl' : extendGram K (scaled c) = x' * (σ.baseChange K).units x' * scalarUnits a' :=
        hscaled (.inr v) c
      have hz : relativeNorm k M B K (extendGram K (scaled c)) = N[K] z := by
        rw [relativeNorm_of_gram σ hσ K _ _ _ hl']
        change N[K] q * i[K] a' ^ reducedDegree M B = N[K] (q * i[K] a' ^ m)
        rw [_root_.map_mul (N[K]), _root_.map_pow (N[K]), coefficientNorm_scalar, ← pow_mul,
          hm, two_mul]
      exact ⟨z, congrArg Units.val hz⟩
    obtain ⟨t, ht⟩ := Landherr.numberFieldLandherr_of_finiteNorm k M B (asFirstKind σ) hσ
      (scaled c) (hsym c) hinf hfin
    exact ⟨t, c, unscale c t ht⟩
  · obtain ⟨c, hc⟩ := exists_relativeNorm_scalar σ hσ y hy
    have hfactor (v : Global.Place k) : ∃ t : (R v ⊗[k] B)ˣ,
        (1 : R v) ⊗ₜ[k] (scaled c : B) = t * (asFirstKind σ).baseChange (R v) t := by
      let q := relativeNorm k M B (R v) (x v)
      let b := scalarAt(R v) c
      let z := q * i[R v] (a v) ^ m
      have hn : i[R v] b = N[R v] q * i[R v] (a v) ^ (2 * m + 1) := by
        have h := relativeNorm_of_gram σ hσ (R v) _ _ _ (hx v)
        rw [hc, hm] at h
        exact h
      have hz : N[R v] z * i[R v] (a v) = i[R v] b := by
        change N[R v] (q * i[R v] (a v) ^ m) * i[R v] (a v) = _
        rw [_root_.map_mul, _root_.map_pow, coefficientNorm_scalar, ← pow_mul, mul_assoc,
          ← pow_succ]
        exact hn.symm
      have hz' : N[R v] z⁻¹ = i[R v] (a v * b⁻¹) := by
        rw [_root_.map_inv (N[R v]), eq_mul_inv_iff_mul_eq.mpr hz,
          mul_inv_rev, inv_inv, _root_.map_mul, _root_.map_inv]
      obtain ⟨t, ht⟩ := factor_of_coefficientNorm σ hσ (R v) _ _ _ (hscaled v c) z⁻¹ hz'
      exact ⟨t, congrArg Units.val ht⟩
    obtain ⟨t, ht⟩ := numberFieldLandherr k M B (asFirstKind σ) hσ (scaled c) (hsym c) hfactor
    exact ⟨t, c, unscale c t ht⟩

set_option maxHeartbeats 700000 in
/-- The local similitudes of a descended Gram form admit a single global scalar
for Landherr's congruence theorem. The resulting Gram solution trivializes the cocycle. -/
theorem numberFieldSimilitudeHassePrinciple : NumberFieldSimilitudeHassePrinciple.{u} := by
  intro k M B E I _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b σ hσ ξ hξ
  obtain ⟨d⟩ := exists_similitudeGramDescent b σ ξ
  have hlocal (v : Global.Place k) :
      ∃ (x : (Global.placeCompletion k v ⊗[k] B)ˣ) (a : (Global.placeCompletion k v)ˣ),
        extendGram (Global.placeCompletion k v) d.gram =
          x * (σ.baseChange (Global.placeCompletion k v)).units x * scalarUnits a := by
    rcases v with v | v
    · let : CharZero v.Completion :=
        charZero_of_injective_algebraMap (algebraMap k v.Completion).injective
      obtain ⟨x, a, h⟩ := d.gramAt_of_trivialPullback b σ (K := v.Completion) (hξ (.inl v))
      exact ⟨x, a, Units.ext h⟩
    · let K := Global.FiniteCompletion k v
      let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
      obtain ⟨x, a, h⟩ := d.gramAt_of_trivialPullback b σ (K := K) (hξ (.inr v))
      exact ⟨x, a, Units.ext h⟩
  obtain ⟨x, a, hx⟩ := exists_similitudeGramFactor σ hσ d.gram d.gram_symmetric hlocal
  exact d.isTrivial_of_gram b σ x a hx

end NumberFieldGram

end Langlands.Shimura.AlgebraInvolution.SchemeModel
