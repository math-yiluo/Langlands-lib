import Langlands.BaseChange.Unitary.SimilitudeTwistedGramComparison
import Langlands.BaseChange.Unitary.SimilitudeOrdinaryGramRealization
import Langlands.BaseChange.Unitary.SimilitudeNormDeformation

/-! # Ordered norms in twisted Gram coordinates -/

noncomputable section

open Langlands.CentralSimple Langlands.Shimura Langlands.GroupScheme.TensorGaloisPoint
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

section OrderedNorm

variable {X Y : Type} [Group X] [Group Y] {T : X →* X} {S : Y →* Y} {x y w : X}

theorem similitudeOrderedNorm_map (f : X →* Y) (hf : ∀ a, f (T a) = S (f a))
    (l : ℕ) (x : X) :
    f (similitudeOrderedNorm T l x) = similitudeOrderedNorm S l (f x) := by
  rw [similitudeOrderedNorm, similitudeOrderedNorm, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun m _ => Function.Semiconj.iterate_right hf m x)

/-- The extra right factor records the end of the ordered product. -/
theorem similitudeOrderedNorm_intertwine (l : ℕ) (h : w * y = x * T w) :
    w * similitudeOrderedNorm T l y = similitudeOrderedNorm T l x * T^[l] w := by
  induction l with
  | zero => simp [similitudeOrderedNorm]
  | succ l ih =>
    rw [similitudeOrderedNorm_succ, similitudeOrderedNorm_succ, ← mul_assoc, ih,
      mul_assoc, ← iterate_map_mul, h, iterate_map_mul, Function.iterate_succ_apply, mul_assoc]

theorem similitudeOrderedNorm_rotate {l : ℕ} (hy : T^[l] y = y) :
    y * T (similitudeOrderedNorm T l y) = similitudeOrderedNorm T l y * y := by
  have he : similitudeOrderedNorm T (l+1) y = y * T (similitudeOrderedNorm T l y) := by
    simp only [similitudeOrderedNorm, List.range_succ_eq_map, map_list_prod, List.map_cons,
      List.prod_cons, List.map_map, Function.comp_def, Function.iterate_zero_apply,
      Function.iterate_succ_apply']
  rw [← he, similitudeOrderedNorm_succ, hy]

theorem similitudeOrderedNorm_commutative {U : Type} [CommGroup U] (s : U →* U)
    (l : ℕ) (b : U) : similitudeOrderedNorm s l b = cyclicOrbitProduct s l b := by
  induction l with
  | zero => simp [similitudeOrderedNorm, cyclicOrbitProduct]
  | succ l ih => rw [similitudeOrderedNorm_succ, ih, cyclicOrbitProduct, cyclicOrbitProduct,
      Finset.prod_range_succ]

end OrderedNorm

namespace SimilitudeTorus

variable {k K P B R S L : Type} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Ring B] [Algebra k B] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  [Field L] [Algebra k L] {σ : L ≃ₐ[k] L} {l : ℕ}
  {s : AlgebraInvolution k B} {g : s.similitudes}
  (e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g)

/-- The centralizer units included in the ambient algebra. -/
abbrev gramCentralizerMap : (CentralizerAlgebra k K P R)ˣ →* (R ⊗[k] B)ˣ :=
  Units.map (gramCentralizerInclusion e).toMonoidHom

theorem gramCentralizerMap_injective :
    Function.Injective (gramCentralizerMap (K := K) (R := R) e) :=
  Units.map_injective (gramCentralizerInclusion_injective e)

theorem gramCentralizerMap_naturality (f : R →ₐ[k] S) (x : (CentralizerAlgebra k K P R)ˣ) :
    gramCentralizerMap e (Units.map (centralizerMap K P f).toMonoidHom x) =
      coefficientUnits f (gramCentralizerMap e x) := by
  apply Units.ext
  change gramCentralizerInclusion e (centralizerMap K P f x.val) =
    Algebra.TensorProduct.map f (AlgHom.id k B) (gramCentralizerInclusion e x.val)
  induction x.val using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul p a =>
    induction a using TensorProduct.inductionOn with
    | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]
    | tmul b r =>
      change gramCentralizerInclusion e (p ⊗ₜ[K] (b ⊗ₜ[k] f r)) = _
      rw [gramCentralizerInclusion_tmul, gramCentralizerInclusion_tmul]
      rfl

theorem gramCentralizerMap_commute (x : (CentralizerAlgebra k K P R)ˣ)
    (a : (FixedAlgebra k K R)ˣ) : Commute (gramCentralizerMap e x) (gramFixedUnits e a) :=
  (Commute.all x (Units.map (Algebra.TensorProduct.includeRight :
    FixedAlgebra k K R →ₐ[K] CentralizerAlgebra k K P R).toMonoidHom a)).map (gramCentralizerMap e)

theorem exists_gramCentralizerMap_of_commute (u : (R ⊗[k] B)ˣ)
    (hu : Commute u (extendUnit R (s.underlyingUnit g))) :
    ∃ b : (CentralizerAlgebra k K P R)ˣ, gramCentralizerMap e b = u := by
  obtain ⟨b, hb⟩ := (gramCentralizerUnits (K := K) (R := R) e).surjective
    ⟨u, Subgroup.mem_centralizer_singleton_iff.mpr hu.eq⟩
  exact ⟨b, (gramCentralizerUnits_val e b).symm.trans (congrArg Subtype.val hb)⟩

local notation "τ" => coefficientConjugate k L R σ

theorem coefficientUnits_iterate (h : IsCyclicAlgebra σ l) (x : ((L ⊗[k] R) ⊗[k] B)ˣ) :
    (coefficientUnits τ)^[l] x = x := by
  have he (m : ℕ) : (coefficientUnits τ)^[m] x =
      coefficientUnits (coefficientConjugate k L R (σ ^ m)) x := by
    induction m with
    | zero =>
      rw [pow_zero, coefficientConjugate_one]
      apply Units.ext
      change x.val = Algebra.TensorProduct.map (AlgHom.id k (L ⊗[k] R)) (AlgHom.id k B) x.val
      rw [Algebra.TensorProduct.map_id]
      rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', coefficientConjugate_mul]
      apply Units.ext
      change Algebra.TensorProduct.map τ (AlgHom.id k B)
        (Algebra.TensorProduct.map (coefficientConjugate k L R (σ ^ m)) (AlgHom.id k B) x.val) = _
      rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
      rfl
  rw [he, h.pow_eq_one, ← pow_zero σ, ← he]
  rfl

end SimilitudeTorus

end Langlands.BaseChange.Unitary
