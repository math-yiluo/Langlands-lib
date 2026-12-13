import Langlands.BaseChange.Unitary.SimilitudeTwistedGramBoundary
import Langlands.BaseChange.Unitary.SimilitudeGramNormConjugator

/-! # The geometric stabilizer invariant in the algebra model -/

noncomputable section

open Langlands.CentralSimple Langlands.Shimura Langlands.GroupScheme.TensorGaloisPoint
open Langlands.Algebra (tensorNormUnits tensorNormUnits_naturality)
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k K P B F E L : Type} [Field k] [Field K] [Field P] [Field F] [Field E] [Field L]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Ring B] [Algebra k B] [Algebra k L] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] {σ : L ≃ₐ[k] L} {l : ℕ}
  {s : AlgebraInvolution k B} {g : s.similitudes}
  {e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g}

local notation "ι" => IsScalarTower.toAlgHom k F E
local notation "act[" ρ "]" => AlgHom.restrictScalars k (AlgEquiv.toAlgHom ρ)
local notation "φ" => tensorMap k L ι
local notation "T[" ρ "]" => tensorMap k L act[ρ]
local notation "ιL" => cyclicInclusion k L E
local notation "FE" => L ⊗[k] E
local notation "invAlg" => s.baseChange (FE)
local notation "under" => (invAlg).underlyingUnit
local notation "mult" => (invAlg).multiplier
local notation "θ" => coefficientConjugate k L E σ
local notation "sE" => s.baseChange E
local notation "NE" => tensorNormUnits K P (FixedAlgebra k K E)

/-- The cocycle and centralizer equations after passing from scheme points
 to the algebra model, for a given lift of the norm class. -/
def HasGeometricGramInvariant (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    (e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g) (σ : L ≃ₐ[k] L) (l : ℕ)
    (y z : s.Points (FE)) (b : (CentralizerAlgebra k K P E)ˣ) : Prop :=
  ∃ c h : s.Points (FE),
    c⁻¹ * s.diagonalPoints (FE) g * c = similitudeOrderedNorm
      (s.pointsMap (coefficientConjugate k L E σ)) l y ∧
    h⁻¹ * y * s.pointsMap (coefficientConjugate k L E σ) h = z ∧
    ∀ ρ : E ≃ₐ[F] E, ∃ t : s.Points E,
      t⁻¹ * s.diagonalPoints E g * t = s.diagonalPoints E g ∧
      (sE).underlyingUnit t = gramCentralizerMap e
        (b / Units.map (centralizerMap K P act[ρ]).toMonoidHom b) ∧
      (sE).multiplier t = 1 ∧ h * (s.pointsMap T[ρ] h)⁻¹ = c⁻¹ * s.pointsMap ιL t * c

variable [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P]
  (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)

include hn in
theorem exists_gramCentralizerPoint (p : (CentralizerAlgebra k K P E)ˣ) (hp : NE p = 1) :
    ∃ t : s.Points E, t⁻¹ * s.diagonalPoints E g * t = s.diagonalPoints E g ∧
      (sE).underlyingUnit t = gramCentralizerMap e p ∧ (sE).multiplier t = 1 := by
  let u := gramCentralizerUnits (K := K) (R := E) e p
  have hu : (sE).leftGram u.val = AlgebraInvolution.scalarUnits (1 : Eˣ) := by
    rw [gramCentralizerUnits_gram e hn, hp, map_one, map_one]
  let t : s.Points E := ⟨(u.val, 1), ((sE).mem_similitudes_iff_units _).mpr hu⟩
  refine ⟨t, ?_, gramCentralizerUnits_val e p, rfl⟩
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact (Subgroup.mem_centralizer_singleton_iff.mp u.property).symm
  · exact mul_comm _ _

include hn in
theorem gramCentralizerPoint_iff (c x : s.Points (FE)) (p : (CentralizerAlgebra k K P E)ˣ)
    (hp : NE p = 1) :
    (∃ t : s.Points E, t⁻¹ * s.diagonalPoints E g * t = s.diagonalPoints E g ∧
      (sE).underlyingUnit t = gramCentralizerMap e p ∧ (sE).multiplier t = 1 ∧
      x = c⁻¹ * s.pointsMap ιL t * c) ↔
    under x = (under c)⁻¹ * coefficientUnits ιL (gramCentralizerMap e p) * under c ∧ mult x = 1 := by
  have he (t : s.Points E) (hu : (sE).underlyingUnit t = gramCentralizerMap e p)
      (hm : (sE).multiplier t = 1) :
      under (c⁻¹ * s.pointsMap ιL t * c) = (under c)⁻¹ * coefficientUnits ιL (gramCentralizerMap e p) * under c ∧
        mult (c⁻¹ * s.pointsMap ιL t * c) = 1 := by
    constructor
    · rw [← hu]; rfl
    · change (mult c)⁻¹ * Units.map (ιL).toMonoidHom ((sE).multiplier t) * mult c = 1
      rw [hm, map_one, mul_one, inv_mul_cancel]
  constructor
  · rintro ⟨t, -, hu, hm, rfl⟩
    exact he t hu hm
  · rintro ⟨hu, hm⟩
    obtain ⟨t, ht, ht₁, ht₂⟩ := exists_gramCentralizerPoint hn p hp
    obtain ⟨h₁, h₂⟩ := he t ht₁ ht₂
    exact ⟨t, ht, ht₁, ht₂, Subtype.ext (Prod.ext (hu.trans h₁.symm) (hm.trans h₂.symm))⟩

omit [Algebra k P] [IsScalarTower k K P] [Algebra.IsQuadraticExtension K P]
  [Algebra.IsSeparable K P] in
theorem norm_boundary_eq_one [FiniteDimensional K P] {b : (CentralizerAlgebra k K P E)ˣ}
    {u : (FixedAlgebra k K F)ˣ} (hb : NE b = fixedUnitMap K ι u) (ρ : E ≃ₐ[F] E) :
    NE (b / Units.map (centralizerMap K P act[ρ]).toMonoidHom b) = 1 := by
  rw [map_div, tensorNormUnits_naturality, hb, div_eq_one]
  apply Units.ext
  change fixedMap K ι u.val = fixedMap K act[ρ] (fixedMap K ι u.val)
  rw [← AlgHom.comp_apply, ← fixedMap_comp, show (act[ρ]).comp ι = ι by ext a; exact ρ.commutes a]

variable [FiniteDimensional K P] {y z : (s.baseChange (L ⊗[k] F)).similitudes}

include hn in
theorem TwistedGramWitness.geometricGramInvariant_iff (h : IsCyclicAlgebra σ l)
    (hs : Function.Surjective (tensorNormUnits K P (FixedAlgebra k K (FE))))
    (w : TwistedGramWitness (R := F) (K := K) e σ l y)
    (v : TwistedGramWitness (R := F) (K := K) e σ l z)
    {b : (CentralizerAlgebra k K P E)ˣ} {u : (FixedAlgebra k K F)ˣ} (hb : NE b = fixedUnitMap K ι u) :
    HasGeometricGramInvariant F e σ l (s.pointsMap φ y) (s.pointsMap φ z) b ↔
      HasGramBoundary σ (w.ambient / v.ambient) (w.parameter / v.parameter) (b, (1 : Eˣ)) := by
  rw [TwistedGramWitness.hasGramBoundary_iff hn h w v b]
  have htr (c : s.Points (FE)) (hc : c⁻¹ * s.diagonalPoints (FE) g * c =
      similitudeOrderedNorm (s.pointsMap θ) l (s.pointsMap φ y)) (x : s.Points (FE))
      (p : (CentralizerAlgebra k K P E)ˣ) :
      under x = (under c)⁻¹ * coefficientUnits ιL (gramCentralizerMap e p) * under c ↔
      coefficientUnits φ w.conjugator * under x * (coefficientUnits φ w.conjugator)⁻¹ =
        coefficientUnits ιL (gramCentralizerMap e p) := by
    rw [← gramCentralizerMap_naturality]
    exact (w.map ι).transport_iff c hc (under x) _
  have he (c : s.Points (FE)) (hc : c⁻¹ * s.diagonalPoints (FE) g * c =
      similitudeOrderedNorm (s.pointsMap θ) l (s.pointsMap φ y)) (x : s.Points (FE))
      (ρ : E ≃ₐ[F] E) :=
    (gramCentralizerPoint_iff hn c x _ (norm_boundary_eq_one hb ρ)).trans
      (and_congr (htr c hc x _) Iff.rfl)
  constructor
  · rintro ⟨c, r, hc, hr, ht⟩
    exact ⟨r, hr, fun ρ => (he c hc _ ρ).mp (ht ρ)⟩
  · rintro ⟨r, hr, ht⟩
    obtain ⟨c, hc⟩ := (w.map ι).exists_normConjugator hn hs
    exact ⟨c, r, hc, hr, fun ρ => (he c hc _ ρ).mpr (ht ρ)⟩

end Langlands.BaseChange.Unitary.SimilitudeTorus
