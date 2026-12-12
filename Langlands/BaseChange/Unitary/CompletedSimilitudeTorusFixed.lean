import Langlands.BaseChange.Unitary.CompletedQuadraticEvaluations
import Langlands.BaseChange.Unitary.CyclicLangShift
import Langlands.BaseChange.Unitary.SimilitudeTorusEvaluations
import Langlands.BaseChange.Unitary.SimilitudeTorusFrobeniusLang

/-!
# Frobenius-fixed diagonal similitude groups

The split diagonal coordinates retain the first quadratic evaluation and
the multiplier. Frobenius applies the coefficient automorphism, with the
diagonal reversal when it exchanges the two quadratic evaluations.
-/

open Topology ValuativeRel Langlands.LocalGalois.Separable.UnramifiedCompletion

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- Frobenius in the split diagonal coordinates. -/
def similitudeTorusFrobenius {n : ℕ} {U : Type*} [CommGroup U]
    (φ : MulAut U) (exchanges : Bool) : MulAut ((Fin n → U) × U) :=
  if exchanges then similitudeTorusReversal Fin.rev Fin.rev_rev * similitudeTorusCoefficients φ
  else similitudeTorusCoefficients φ

namespace QuadraticEvaluationFamily

variable {K : Type*} [Field K] {I : Type*} {n : ℕ}
  (σ : K ≃+* K) (exchanges : Bool)

local notation "φ" => similitudeTorusFrobenius (n := n) (Units.mapEquiv σ.toMulEquiv) exchanges

private theorem multiplier_frobenius (x : (Fin n → Kˣ) × Kˣ) :
    ((φ x).2 : K) = σ (x.2 : K) := by
  cases exchanges <;> rfl

private theorem torusPairs_frobenius (x : I → (Fin n → Kˣ) × Kˣ) (i : I) (k : Fin n) :
    (torusPairs k (fun j => φ (x j)) : I → K × K) i =
      quadraticFrobenius σ exchanges ((torusPairs k x : I → K × K) i) := by
  let ψ := Units.mapEquiv σ.toMulEquiv
  simp only [torusPairs_val]
  cases exchanges
  · change ((ψ ((x i).1 k) : K), ((ψ (x i).2 * (ψ ((x i).1 k.rev))⁻¹ : Kˣ) : K)) =
      (σ ((x i).1 k : K), σ (((x i).2 * ((x i).1 k.rev)⁻¹ : Kˣ) : K))
    apply Prod.ext
    · rfl
    · change _ = (ψ ((x i).2 * ((x i).1 k.rev)⁻¹) : K)
      rw [map_mul, map_inv]
  · change (((ψ (x i).2 * (ψ ((x i).1 k.rev))⁻¹ : Kˣ) : K),
        ((ψ (x i).2 * (ψ (x i).2 * (ψ ((x i).1 k.rev.rev))⁻¹)⁻¹ : Kˣ) : K)) =
      (σ (((x i).2 * ((x i).1 k.rev)⁻¹ : Kˣ) : K), σ ((x i).1 k : K))
    rw [Fin.rev_rev]
    apply Prod.ext
    · change _ = (ψ ((x i).2 * ((x i).1 k.rev)⁻¹) : K)
      rw [map_mul, map_inv]
    · change ((ψ (x i).2 * (ψ (x i).2 * (ψ ((x i).1 k))⁻¹)⁻¹ : Kˣ) : K) =
        (ψ ((x i).1 k) : K)
      simp [mul_inv_rev]

/-- The multiplier projection intertwines every power with scalar Frobenius. -/
theorem multiplier_frobenius_pow (d : ℕ) (x : (Fin n → Kˣ) × Kˣ) :
    (((φ ^ d) x).2 : K) = (σ ^ d) (x.2 : K) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ', pow_succ', MulAut.mul_apply, RingAut.mul_apply,
      multiplier_frobenius, ih]

/-- Reconstructing the paired entries intertwines every power with paired Frobenius. -/
theorem torusPairs_frobenius_pow (d : ℕ) (x : I → (Fin n → Kˣ) × Kˣ) (i : I) (k : Fin n) :
    (torusPairs k (fun j => (φ ^ d) (x j)) : I → K × K) i =
      (quadraticFrobenius σ exchanges ^ d) ((torusPairs k x : I → K × K) i) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [pow_succ', MulAut.mul_apply, RingAut.mul_apply]
    rw [torusPairs_frobenius, ih]

variable {S : Type*} [CommRing S] [TopologicalSpace S] {C : SimilitudeModel S n}
  (E : QuadraticEvaluationFamily (K := K) (I := I) C)

/-- The scalar and paired fixed-image criteria give the fixed image on torus units. -/
theorem fixed_evalTorus (d : ℕ) (hs : Function.Injective E.scalar)
    (he : Function.Injective (fun b : C.M => fun i => E.pair i b))
    (hscalar : ∀ a : I → K,
      (∀ i, (σ ^ d) (a i) = a i) ↔ a ∈ Set.range E.scalar)
    (hpair : ∀ b : I → K × K, (∀ i, (quadraticFrobenius σ exchanges ^ d) (b i) = b i) ↔
      b ∈ Set.range (fun b : C.M => fun i => E.pair i b))
    (x : I → (Fin n → Kˣ) × Kˣ) :
    (∀ i, (φ ^ d) (x i) = x i) ↔ x ∈ Set.range E.evalTorus := by
  rw [E.evalTorus_mem_range hs he]
  constructor
  · intro hx y hy
    have hf (i : I) : (φ ^ d) (y i) = y i := by
      rcases hy with hy | hy
      · rw [Set.mem_singleton_iff.mp hy, hx]
      · rw [Set.mem_singleton_iff.mp hy]
        change (φ ^ d) ((x i)⁻¹) = (x i)⁻¹
        rw [map_inv, hx]
    refine ⟨(hscalar _).mp fun i => ?_, fun k => (hpair _).mp fun i => ?_⟩
    · rw [← multiplier_frobenius_pow σ exchanges d (y i), hf]
    · rw [← torusPairs_frobenius_pow σ exchanges d y i k]
      have h := funext hf
      rw [h]
  · intro h i
    obtain ⟨ha, hb⟩ := h x (Set.mem_insert _ _)
    apply Prod.ext
    · funext k
      apply Units.ext
      have hk := congrArg Prod.fst ((hpair _).mpr (hb k) i)
      rw [← torusPairs_frobenius_pow σ exchanges d x i k, torusPairs_val, torusPairs_val] at hk
      exact hk
    · exact Units.ext ((multiplier_frobenius_pow σ exchanges d (x i)).trans ((hscalar _).mpr ha i))

end QuadraticEvaluationFamily

section Completed

variable {F : Type*} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)
  (P : CompletedUnramifiedFieldChart F F)

local notation "Kc" => FractionRing (Integers F)

namespace CompletedQuadraticCoefficientChart

variable (Q : CompletedQuadraticCoefficientChart D.base P)
  (A : CompletedScalarCycle D.extension D.generator D.degree)

local notation "Φ" =>
  similitudeTorusFrobenius (n := n) (Units.mapEquiv (RingEquiv.toMulEquiv (fractionArithmeticFrobenius F)))
    Q.exchanges
local notation "T" => (Fin n → Kcˣ) × Kcˣ

private theorem fixed_baseScalar (y : Unit → Kc) :
    letI := P.embedding.isDomain
    (∀ i, (fractionArithmeticFrobenius F ^ 1) (y i) = y i) ↔
      y ∈ Set.range (Q.baseEvaluations D P).scalar := by
  let := P.embedding.isDomain
  have h : y () ∈ Set.range P.embedding.fieldMap ↔
      y ∈ Set.range (Q.baseEvaluations D P).scalar := by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, funext fun i => by cases i; exact ha⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  rw [← h, ← P.embedding.fixedField]
  rw [show Module.finrank F F = 1 from Module.finrank_self F]
  exact ⟨fun h => h (), fun h i => by cases i; exact h⟩

variable [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]

local instance fixedTorusCompletionTopology : TopologicalSpace Kc := frobeniusCompletionTopology F

/-- The base torus consists of the coordinates fixed at the wrap. -/
theorem fixed_baseTorus (x : Unit → T) :
    (∀ i, Φ (x i) = x i) ↔ x ∈ Set.range (Q.baseEvaluations D P).evalTorus := by
  have hs : Function.Injective (Q.baseEvaluations D P).scalar :=
    fun _ _ h => P.embedding.fieldMap.injective (congrFun h ())
  simpa only [pow_one] using (Q.baseEvaluations D P).fixed_evalTorus
    (fractionArithmeticFrobenius F) Q.exchanges 1 hs (Q.isEmbedding_baseEvaluations D P).injective
    (Q.fixed_baseScalar D P) (fun b => by simpa only [pow_one] using Q.fixed_baseEvaluations D P b) x

/-- The upper torus consists of the coordinates fixed by the field-degree power at the wrap. -/
theorem fixed_upperTorus (x : Fin (A.cycle.lengthPred + 1) → T) :
    (∀ i, (Φ ^ A.cycle.fieldDegree) (x i) = x i) ↔
      x ∈ Set.range (Q.upperEvaluations D P A).evalTorus := by
  apply (Q.upperEvaluations D P A).fixed_evalTorus (fractionArithmeticFrobenius F) Q.exchanges
    A.cycle.fieldDegree A.isEmbedding_coordinates.injective (Q.isEmbedding_upperEvaluations D P A).injective
  · intro y
    exact (A.fixed_coordinates y).trans
      ⟨fun ⟨a, ha⟩ => ⟨a, funext ha⟩, fun ⟨a, ha⟩ => ⟨a, congrFun ha⟩⟩
  · exact Q.fixed_upperEvaluations D P A

/-- The base torus maps to the diagonal of the completed product. -/
def evalBaseTorus : D.base.T →* (Fin (A.cycle.lengthPred + 1) → T) :=
  MonoidHom.pi fun _ => (Pi.evalMonoidHom _ ()).comp (Q.baseEvaluations D P).evalTorus

/-- Fixed points of the arithmetic shift are the constant base torus tuples. -/
theorem fixed_cyclicBaseTorus (x : Fin (A.cycle.lengthPred + 1) → T) :
    cyclicLangShift Φ x = x ↔ x ∈ Set.range (Q.evalBaseTorus D P A) := by
  constructor
  · intro hx
    have hf (d : ℕ) : (cyclicLangShift Φ ^ d) x = x := by
      induction d with
      | zero => rfl
      | succ d ih => rw [pow_succ', MulAut.mul_apply, ih, hx]
    have hc (i : Fin (A.cycle.lengthPred + 1)) : x i = x 0 :=
      (cyclicLangShift_pow_zero Φ i x).symm.trans (congrFun (hf i.val) 0)
    have hw : Φ (x 0) = x 0 :=
      (cyclicLangShift_last Φ x).symm.trans
        ((congrFun hx (Fin.last A.cycle.lengthPred)).trans (hc _))
    obtain ⟨b, hb⟩ := (Q.fixed_baseTorus D P (fun _ => x 0)).mp (fun _ => hw)
    exact ⟨b, funext fun i => (congrFun hb ()).trans (hc i).symm⟩
  · rintro ⟨b, rfl⟩
    have hw := (Q.fixed_baseTorus D P _).mpr ⟨b, rfl⟩ ()
    funext i
    induction i using Fin.lastCases with
    | last => rw [cyclicLangShift_last]; exact hw
    | cast j => rw [cyclicLangShift_castSucc]; rfl

/-- Fixed points of the degree power of the arithmetic shift form the upper torus. -/
theorem fixed_cyclicUpperTorus (x : Fin (A.cycle.lengthPred + 1) → T) :
    (cyclicLangShift Φ ^ D.degree) x = x ↔
      x ∈ Set.range (Q.upperEvaluations D P A).evalTorus := by
  have hturn (i : Fin (A.cycle.lengthPred + 1)) :
      (cyclicLangShift Φ ^ D.degree) x i = (Φ ^ A.cycle.fieldDegree) (x i) := by
    calc
      (cyclicLangShift Φ ^ D.degree) x i =
          (cyclicLangShift Φ ^ ((A.cycle.lengthPred + 1) * A.cycle.fieldDegree)) x i :=
        congrArg (fun d : ℕ => (cyclicLangShift Φ ^ d) x i) A.cycle.degree_eq.symm
      _ = _ := cyclicLangShift_pow_full_turn Φ A.cycle.fieldDegree x i
  exact ⟨fun h => (Q.fixed_upperTorus D P A x).mp fun i => (hturn i).symm.trans (congrFun h i),
    fun h => funext fun i => (hturn i).trans ((Q.fixed_upperTorus D P A x).mpr h i)⟩

end CompletedQuadraticCoefficientChart

end Completed

end Langlands.BaseChange.Unitary
