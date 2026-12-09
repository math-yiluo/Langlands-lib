import Langlands.BaseChange.Unitary.LangIntegralPointsStatement
import Langlands.BaseChange.Unitary.LangGeneralLinear
import Langlands.GroupScheme.Dynamic.BaseConnectedProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.LangGroupScheme
import Langlands.GroupScheme.Lie.AdicLangLifting
import Langlands.GroupScheme.Lie.BaseChange
import Mathlib.FieldTheory.Finite.Extension

/-! # The Lang equation on smooth affine integral points -/

noncomputable section

universe u

open AlgebraicGeometry IsLocalRing ValuativeRel
open Langlands.GroupScheme Langlands.GroupTheory
open Langlands.LocalGalois.Separable Langlands.LocalGalois.Separable.UnramifiedCompletion
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

set_option backward.isDefEq.respectTransparency false in
private theorem langSurjective_finiteFieldPow {k K : Type u} [Field k] [Finite k]
    [Field K] [IsAlgClosed K] [Algebra k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [Smooth G.X.hom] [IsAffineHom G.X.hom]
    [ConnectedSpace G.X.left] (m : ℕ) (hm : 0 < m) (σ : K →ₐ[k] K)
    (hσ : ∀ x, σ x = x ^ (Nat.card k ^ m)) :
    LangSurjective (Lie.affineMap G σ) := by
  obtain ⟨p, hp⟩ := CharP.exists k
  let : CharP k p := hp
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let : NeZero m := ⟨hm.ne'⟩
  let k' := ULift.{u} (FiniteField.Extension k p m)
  let : Field k' := inferInstance
  let : Algebra k k' := inferInstance
  let : Fintype k' := Fintype.ofFinite k'
  let h : k' →ₐ[k] K := IsAlgClosed.lift
  let : Algebra k' K := h.toRingHom.toAlgebra
  let : IsScalarTower k k' K := IsScalarTower.of_algebraMap_eq fun x => (h.commutes x).symm
  let f := FiniteField.frobeniusAlgHom k' K
  have hf : f.restrictScalars k = σ := by
    apply AlgHom.ext
    intro x
    change x ^ Fintype.card k' = σ x
    rw [hσ, Fintype.card_eq_nat_card, Nat.card_ulift, FiniteField.natCard_extension]
  let j := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let H := (GroupScheme.baseChange j).obj G
  let : Smooth H.X.hom := DynamicBaseSmoothConnected.smooth_baseChange j
  let : IsAffineHom H.X.hom := DynamicBaseSmoothConnected.isAffineHom_baseChange j
  let : GeometricallyConnected G.X.hom := DynamicBaseConnected.geometricallyConnected_of_connected G
  let : ConnectedSpace H.X.left := DynamicBaseSmoothConnected.connectedSpace_baseChange j
  let e := Lie.affineBaseChangeEquiv k k' G K
  intro a
  obtain ⟨g, hg⟩ := FiniteFieldTorsorPoint.exists_eq_inv_mul_frobenius H K (e.symm a)
  rw [FiniteFieldTorsorPoint.ringTestMap_eq_algSpec_map] at hg
  let g' : Lie.AffinePoints H K := g
  have hg' : e.symm a = g'⁻¹ * Lie.affineMap H f g' := hg
  refine ⟨e g', ?_⟩
  rw [← hf, ← Lie.affineBaseChangeEquiv_naturality, ← map_inv, ← map_mul]
  exact (congrArg e hg'.symm).trans (e.apply_symm_apply a)

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private def pointFrobeniusPow (m : ℕ) : Integers F →ₐ[𝒪[F]] Integers F where
  __ := ((arithmeticFrobenius F).toRingEquiv ^ m).toRingHom
  commutes' := arithmeticFrobenius_pow_algebraMap F m

private theorem pointFrobeniusPow_succ (m : ℕ) :
    pointFrobeniusPow F (m + 1) =
      (arithmeticFrobenius F).toAlgHom.comp (pointFrobeniusPow F m) := by
  apply AlgHom.ext
  intro x
  let φ := (arithmeticFrobenius F).toRingEquiv
  change (φ ^ (m + 1)) x = φ ((φ ^ m) x)
  rw [pow_succ', RingAut.mul_apply]

private theorem integralPointArithmeticFrobenius_pow_apply
    (G : GroupScheme (Spec (CommRingCat.of 𝒪[F]))) (m : ℕ) (x : Lie.AffinePoints G (Integers F)) :
    (integralPointArithmeticFrobenius F G ^ m) x = Lie.affineMap G (pointFrobeniusPow F m) x := by
  induction m with
  | zero =>
    change x = Lie.affineMap G (AlgHom.id _ _) x
    rw [Lie.affineMap_id]
  | succ m ih =>
    rw [pow_succ', pointFrobeniusPow_succ, Lie.affineMap_comp]
    change integralPointArithmeticFrobenius F G
      ((integralPointArithmeticFrobenius F G ^ m) x) = _
    rw [ih]
    rfl

private def residueFrobeniusPow (m : ℕ) : Residue F →ₐ[𝓀[F]] Residue F where
  __ := (ResidueField.mapEquiv ((arithmeticFrobenius F).toRingEquiv ^ m)).toRingHom
  commutes' r := by
    obtain ⟨x, rfl⟩ := residue_surjective r
    change residue (Integers F) (pointFrobeniusPow F m (algebraMap 𝒪[F] (Integers F) x)) =
      residue (Integers F) (algebraMap 𝒪[F] (Integers F) x)
    rw [(pointFrobeniusPow F m).commutes]

set_option backward.isDefEq.respectTransparency false in
private theorem langSurjective_residuePoints
    (G : GroupScheme (Spec (CommRingCat.of 𝒪[F]))) [Smooth G.X.hom] [IsAffineHom G.X.hom]
    [ConnectedSpace (integralSpecialFibre F G).X.left] (m : ℕ) (hm : 0 < m) :
    LangSurjective (Lie.affineMap G ((residueFrobeniusPow F m).restrictScalars 𝒪[F])) := by
  let k := 𝓀[F]
  let K := Residue F
  let G₀ := integralSpecialFibre F G
  let : Finite k := inferInstance
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  let j := Spec.map (CommRingCat.ofHom (residue 𝒪[F]))
  let : Smooth G₀.X.hom := DynamicBaseSmoothConnected.smooth_baseChange j
  let : IsAffineHom G₀.X.hom := DynamicBaseSmoothConnected.isAffineHom_baseChange j
  have hσ (x : K) : residueFrobeniusPow F m x = x ^ (Nat.card k ^ m) := by
    obtain ⟨y, rfl⟩ := residue_surjective x
    exact residue_arithmeticFrobenius_pow F m y
  let e : Lie.AffinePoints G₀ K ≃* Lie.AffinePoints G K :=
    Lie.affineBaseChangeEquiv (↥𝒪[F]) k G K
  intro a
  obtain ⟨g, hg⟩ := langSurjective_finiteFieldPow G₀ m hm (residueFrobeniusPow F m) hσ (e.symm a)
  have hn : e (Lie.affineMap G₀ (residueFrobeniusPow F m) g) =
      Lie.affineMap G ((residueFrobeniusPow F m).restrictScalars 𝒪[F]) (e g) :=
    Lie.affineBaseChangeEquiv_naturality (↥𝒪[F]) k G (residueFrobeniusPow F m) g
  have h := (congrArg e hg).trans (e.apply_symm_apply a)
  rw [map_mul, map_inv, hn] at h
  exact ⟨e g, h⟩

set_option maxHeartbeats 600000 in
/-- The Lang map for every positive power of arithmetic Frobenius is onto on
completed unramified integral points of a smooth affine group with connected
special fibre. -/
theorem langSurjective_integralPoints : LangSurjectiveIntegralPointsStatement.{u} := by
  intro F _ _ _ _ G _ _ _ m hm
  let I := maximalIdeal (Integers F)
  let : IsAdicComplete I (Integers F) := integers_isAdicComplete F
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let σ := pointFrobeniusPow F m
  let σ₀ := (residueFrobeniusPow F m).restrictScalars 𝒪[F]
  have hσ₀ : σ₀.comp (Ideal.Quotient.mkₐ 𝒪[F] I) =
      (Ideal.Quotient.mkₐ 𝒪[F] I).comp σ := by
    apply AlgHom.ext
    intro x
    rfl
  have hsub : Function.Surjective (fun z : Residue F => σ₀ z - z) := by
    let : IsAlgClosed (Residue F) := IsAlgClosure.isAlgClosed 𝓀[F]
    let Q := Nat.card 𝓀[F] ^ m
    have hQ : 2 ≤ Q := one_lt_pow' Finite.one_lt_card hm.ne'
    have hpow (z : Residue F) : σ₀ z = z ^ Q := by
      obtain ⟨x, rfl⟩ := residue_surjective z
      exact residue_arithmeticFrobenius_pow F m x
    intro b
    let f : Polynomial (Residue F) := Polynomial.X ^ Q - Polynomial.X - Polynomial.C b
    have hf : 0 < f.natDegree := by
      change 0 < (Polynomial.X ^ Q - Polynomial.X -
        Polynomial.C b : Polynomial (Residue F)).natDegree
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · rw [Polynomial.natDegree_X_pow]
        omega
      · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
        omega
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root f
      (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hf))
    refine ⟨z, ?_⟩
    change σ₀ z - z = b
    rw [hpow]
    exact sub_eq_zero.mp (by simpa [f, Polynomial.IsRoot] using hz)
  have hLang := Lie.langSurjective_of_adic_principal I G
    (maximalIdeal_eq_span_uniformizer F hπ) σ (σ.commutes π) σ₀ hσ₀
    (langSurjective_residuePoints F G m hm) hsub
  intro a
  obtain ⟨x, hx⟩ := hLang a
  refine ⟨x, ?_⟩
  rw [integralPointArithmeticFrobenius_pow_apply F G m x]
  exact hx

end Langlands.BaseChange.Unitary
