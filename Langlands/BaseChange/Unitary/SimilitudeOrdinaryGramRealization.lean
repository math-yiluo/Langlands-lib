import Langlands.BaseChange.Unitary.SimilitudeGramNormCoordinates
import Langlands.BaseChange.Unitary.SimilitudeNormFibreCohomologyCoordinates
import Langlands.Shimura.Unitary.SimilitudeHassePrinciple

/-! # Rational realization of ordinary Gram parameters -/

noncomputable section

open NumberField
open Langlands.CentralSimple Langlands.Global Langlands.Shimura
open Langlands.Algebra (tensorNormUnits)
open Langlands.GroupScheme.SU3Root (conjugation)
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k B : Type} [Field k] [Ring B] [Algebra k B]

/-- Coefficient change on units of the similitude algebra. -/
def coefficientUnits {R S : Type} [CommRing R] [CommRing S] [Algebra k R]
    [Algebra k S] (f : R →ₐ[k] S) : (R ⊗[k] B)ˣ →* (S ⊗[k] B)ˣ :=
  Units.map (AlgebraInvolution.changeCoefficients f).toMonoidHom

theorem coefficientUnits_leftGram {R S : Type} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (s : AlgebraInvolution k B)
    (x : (R ⊗[k] B)ˣ) :
    coefficientUnits f ((s.baseChange R).leftGram x) =
      (s.baseChange S).leftGram (coefficientUnits f x) := by
  simp only [AlgebraInvolution.leftGram, map_mul]
  congr 1
  exact Units.ext (s.changeCoefficients_involution f x.val)

private theorem coefficientUnits_extendUnit {R S : Type} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (x : Bˣ) :
    coefficientUnits f (extendUnit R x) = extendUnit S x := by
  apply Units.ext
  change f 1 ⊗ₜ[k] (x : B) = 1 ⊗ₜ[k] (x : B)
  rw [map_one]

private theorem extendUnit_lid (x : (k ⊗[k] B)ˣ) :
    extendUnit k (Units.map (Algebra.TensorProduct.lid k B).toMonoidHom x) = x :=
  Units.ext ((Algebra.TensorProduct.lid k B).symm_apply_apply x.val)

variable {M K P : Type} [NumberField k]
  [Field M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Algebra M B] [IsScalarTower k M B] [FiniteDimensional M B]
  [Algebra.IsCentral M B] [IsSimpleRing B]
  [Field K] [Field P] [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P] [FiniteDimensional K P]
  {s : AlgebraInvolution k B} {g : s.similitudes}
  (e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g)

set_option maxHeartbeats 1000000 in
/-- Every rational norm coordinate above an adelic Gram coordinate admits a
rational Gram representative. -/
theorem exists_rationalGram_of_normQuotient_eq
    (hs : ∀ a : M, s (algebraMap M B a) = algebraMap M B (conjugation k M a))
    (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)
    (w : (Adeles k ⊗[k] B)ˣ) {a : (FixedAlgebra k K (Adeles k))ˣ}
    (ha : gramFixedUnits e a = (s.baseChange (Adeles k)).leftGram w)
    (b : (FixedAlgebra k K k)ˣ)
    (hb : normQuotientMap (P := P) (Algebra.ofId k (Adeles k))
      (QuotientGroup.mk b) = QuotientGroup.mk a) :
    ∃ (x : Bˣ) (b' : (FixedAlgebra k K k)ˣ),
      (QuotientGroup.mk b' : NormQuotient k K P k) = QuotientGroup.mk b ∧
      gramFixedUnits e b' = extendUnit k (s.leftGram x) ∧
      Commute (s.leftGram x) (s.underlyingUnit g) := by
  let lid := Units.map (Algebra.TensorProduct.lid k B).toMonoidHom
  let y := lid (gramFixedUnits e b)
  have hy : extendUnit k y = gramFixedUnits e b := extendUnit_lid _
  have hsym : s (y : B) = y := by
    apply (Algebra.TensorProduct.lid k B).symm.injective
    change (1 : k) ⊗ₜ[k] s (y : B) = (1 : k) ⊗ₜ[k] (y : B)
    have h := congrArg Units.val (gramFixedUnits_symmetric e hn b)
    rw [← hy] at h
    change (s.baseChange k) ((1 : k) ⊗ₜ[k] (y : B)) = (1 : k) ⊗ₜ[k] (y : B) at h
    simpa only [s.baseChange_tmul] using h
  have hlocal (v : Place k) :
      ∃ (x : (placeCompletion k v ⊗[k] B)ˣ) (c : (placeCompletion k v)ˣ),
        extendUnit (placeCompletion k v) y =
          (s.baseChange (placeCompletion k v)).leftGram x *
            AlgebraInvolution.scalarUnits c := by
    let f := adeleProjection k v
    let j := Algebra.ofId k (Adeles k)
    let aᵥ := Units.map (fixedMap K f).toMonoidHom a
    let bᵥ := Units.map (fixedMap K (f.comp j)).toMonoidHom b
    have hq : (QuotientGroup.mk bᵥ : NormQuotient k K P (placeCompletion k v)) =
        QuotientGroup.mk aᵥ := by
      have h := congrArg (normQuotientMap (P := P) f) hb
      change QuotientGroup.mk (Units.map (fixedMap K f).toMonoidHom
        (Units.map (fixedMap K j).toMonoidHom b)) = QuotientGroup.mk aᵥ at h
      dsimp only [bᵥ]
      rw [fixedMap_comp]
      exact h
    have hGram : gramFixedUnits e aᵥ =
        (s.baseChange (placeCompletion k v)).leftGram (coefficientUnits f w) := by
      rw [← gramFixedUnits_naturality e f a]
      exact (congrArg (coefficientUnits f) ha).trans (coefficientUnits_leftGram f s w)
    obtain ⟨x, c, hc⟩ := exists_scaledGram_of_normQuotient_eq e hn
      (coefficientUnits f w) hGram hq
    refine ⟨x, c, ?_⟩
    dsimp only [bᵥ] at hc
    rw [← gramFixedUnits_naturality, ← hy] at hc
    change coefficientUnits (f.comp j) (extendUnit k y) = _ at hc
    rwa [coefficientUnits_extendUnit] at hc
  obtain ⟨x, c, hc⟩ :=
    AlgebraInvolution.SchemeModel.exists_similitudeGramFactor s hs y hsym hlocal
  let b' := b * scalarUnits c⁻¹
  have hclass : (QuotientGroup.mk b' : NormQuotient k K P k) = QuotientGroup.mk b := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    refine ⟨(1, c), ?_⟩
    simp [b', mul_comm b, div_eq_mul_inv]
  have hscalar (d : kˣ) :
      extendUnit k (AlgebraInvolution.scalarUnits (A := B) d) =
        AlgebraInvolution.scalarUnits (A := k ⊗[k] B) d := by
    apply Units.ext
    exact (Algebra.TensorProduct.algebraMap_apply' (A := k) (B := B) (d : k)).symm
  have hGram : gramFixedUnits e b' = extendUnit k (s.leftGram x) := by
    let E := Units.map (Algebra.TensorProduct.includeRight : B →ₐ[k] k ⊗[k] B).toMonoidHom
    have h : gramFixedUnits e b =
        extendUnit k (s.leftGram x) * AlgebraInvolution.scalarUnits c := by
      calc
        gramFixedUnits e b = E y := hy.symm
        _ = E (s.leftGram x * AlgebraInvolution.scalarUnits c) := congrArg E hc
        _ = _ := by
          rw [map_mul]
          exact congrArg (extendUnit k (s.leftGram x) * ·) (hscalar c)
    change gramFixedUnits e (b * scalarUnits c⁻¹) = _
    rw [map_mul, gramFixedUnits_scalar, h, mul_assoc, map_inv, mul_inv_cancel, mul_one]
  refine ⟨x, b', hclass, hGram, ?_⟩
  have hcomm := gramFixedUnits_commute e b'
  rw [hGram] at hcomm
  have hlid (z : Bˣ) : lid (extendUnit k z) = z :=
    Units.ext ((Algebra.TensorProduct.lid k B).apply_symm_apply z.val)
  simpa only [hlid] using hcomm.map lid

end Langlands.BaseChange.Unitary.SimilitudeTorus
