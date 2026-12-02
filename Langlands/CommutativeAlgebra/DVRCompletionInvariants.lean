import Langlands.CommutativeAlgebra.ValuationCompletion
import Langlands.CommutativeAlgebra.KaehlerDifferentialTruncation
import Langlands.CommutativeAlgebra.KaehlerDifferent

/-! # Residues, ramification, and differentials under dense valued embeddings -/

noncomputable section

open IsLocalRing ValuativeRel Topology UniqueFactorizationMonoid

namespace Langlands.CommutativeAlgebra.DVRCompletionInvariants

open ValuationCompletion KaehlerDifferentialTruncation

section Quotients

variable {A K F : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (i : K →+* F) (hi : ((valuation F).comap i).Integers A)
    (hd : DenseRange i)

include hd in
/-- Every nonzero ideal quotient is identified with the corresponding quotient in the
target integer ring. -/
theorem bijective_quotient_integersMap (I : Ideal A) (hI : I ≠ ⊥) :
    Function.Bijective (Ideal.quotientMap (I.map (integersMap i hi))
      (integersMap i hi) Ideal.le_comap_map) := by
  refine ⟨Ideal.quotientMap_injective' (comap_map_integersMap i hi I).le, ?_⟩
  intro z
  obtain ⟨a, ha⟩ := surjective_quotient_integersMap i hi hd I hI z
  exact ⟨Ideal.Quotient.mk I a, ha⟩

/-- The residue field is preserved by a dense embedding inducing the source valuation ring. -/
def residueEquiv : ResidueField A ≃+* ResidueField (valuation F).integer :=
  (RingEquiv.ofBijective (Ideal.quotientMap _ _ Ideal.le_comap_map)
    (bijective_quotient_integersMap i hi hd (maximalIdeal A)
      (IsDiscreteValuationRing.not_a_field A))).trans
      (Ideal.quotEquivOfEq (map_maximalIdeal i hi hd))

end Quotients

section Square

variable {A B K L F E : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field K] [Algebra A K] [Field L] [Algebra B L]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra A B] [Algebra (valuation F).integer (valuation E).integer]
    (i : K →+* F) (hi : ((valuation F).comap i).Integers A)
    (j : L →+* E) (hj : ((valuation E).comap j).Integers B)
    (hcomm : ∀ a : A, algebraMap (valuation F).integer (valuation E).integer (integersMap i hi a) =
      integersMap j hj (algebraMap A B a))
    (hdi : DenseRange i) (hdj : DenseRange j)

include hcomm hdi hdj in
/-- The exponent in the extension of the maximal ideal is preserved across a commutative
square of dense embeddings. -/
theorem ramification_eq {e e' : ℕ}
    (h : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ^ e)
    (h' : (maximalIdeal (valuation F).integer).map (algebraMap
      (valuation F).integer (valuation E).integer) = maximalIdeal (valuation E).integer ^ e') :
    e = e' := by
  have hmap : ((maximalIdeal A).map (algebraMap A B)).map (integersMap j hj) =
      ((maximalIdeal A).map (integersMap i hi)).map
        (algebraMap (valuation F).integer (valuation E).integer) := by
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    exact RingHom.ext fun a => (hcomm a).symm
  rw [h, Ideal.map_pow, map_maximalIdeal j hj hdj, map_maximalIdeal i hi hdi, h'] at hmap
  have hpow : (e : ℕ∞) = e' := by
    simpa only [IsDiscreteValuationRing.coheight_pow_maximalIdeal] using congrArg Order.coheight hmap
  exact ENat.natCast_inj.mp hpow

variable [IsLocalHom (algebraMap A B)]
    [IsLocalHom (algebraMap (valuation F).integer (valuation E).integer)]

include hcomm hdi hdj in
/-- The relative differentials of the two vertical maps in a commutative square of dense
embeddings have the same length if both have finite length. Both vertical maps are local,
and the map between the source rings is injective. -/
theorem length_kaehler_eq (hinj : Function.Injective (algebraMap A B))
    (hlenB : Module.length B Ω[B⁄A] ≠ ⊤)
    (hlenW : Module.length (valuation E).integer Ω[(valuation E).integer⁄(valuation F).integer] ≠ ⊤) :
    Module.length B Ω[B⁄A] =
      Module.length (valuation E).integer Ω[(valuation E).integer⁄(valuation F).integer] := by
  let V := (valuation F).integer
  let W := (valuation E).integer
  let : Algebra A V := (integersMap i hi).toAlgebra
  let : Algebra B W := (integersMap j hj).toAlgebra
  let : Algebra A W := ((algebraMap V W).comp (integersMap i hi)).toAlgebra
  have : IsScalarTower A V W := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A B W := IsScalarTower.of_algebraMap_eq hcomm
  obtain ⟨b, hb⟩ := exists_pow_le_annihilator_of_length_ne_top hlenB
  obtain ⟨w, hw⟩ := exists_pow_le_annihilator_of_length_ne_top hlenW
  let n := max b w
  let I := maximalIdeal A ^ n
  have hI : I ≠ ⊥ := pow_ne_zero n (IsDiscreteValuationRing.not_a_field A)
  have hJ : I.map (algebraMap A B) ≠ ⊥ := fun h =>
    hI ((Ideal.map_eq_bot_iff_of_injective hinj).mp h)
  have hB : I.map (algebraMap A B) ≤ Module.annihilator B Ω[B⁄A] := by
    rw [show I = maximalIdeal A ^ n from rfl, Ideal.map_pow]
    exact (Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le (algebraMap A B)) n).trans
      ((Ideal.pow_le_pow_right (le_max_left b w)).trans hb)
  have hW : I.map (algebraMap A W) ≤ Module.annihilator W Ω[W⁄V] := by
    rw [show I = maximalIdeal A ^ n from rfl, Ideal.map_pow, IsScalarTower.algebraMap_eq A V W,
      ← Ideal.map_map, show algebraMap A V = integersMap i hi from rfl, map_maximalIdeal i hi hdi]
    exact (Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le (algebraMap V W)) n).trans
      ((Ideal.pow_le_pow_right (le_max_right b w)).trans hw)
  exact length_eq_of_truncations I hB hW
    (bijective_quotient_integersMap i hi hdi I hI)
    (bijective_quotient_integersMap j hj hdj _ hJ)

end Square

section Different

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable (V W : Type*) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Algebra V W]
    [Module.IsTorsionFree V W] [Module.Finite V W]
    [Algebra.IsSeparable (FractionRing V) (FractionRing W)]
    [(maximalIdeal W).LiesOver (maximalIdeal V)]
    [Algebra.IsSeparable (V ⧸ maximalIdeal V) (W ⧸ maximalIdeal W)]

/-- For a finite torsion-free extension of discrete valuation rings whose maximal ideals
lie over one another and whose fraction and residue field extensions are separable, the
different is the power of the upper maximal ideal given by the length of the relative
differentials. -/
theorem differentIdeal_eq_pow_length :
    ∃ n : ℕ, differentIdeal V W = maximalIdeal W ^ n ∧ Module.length W Ω[W⁄V] = n := by
  let P := maximalIdeal W
  have : P.IsMaximal := maximalIdeal.isMaximal W
  have : IsLocalization.AtPrime W P :=
    IsLocalization.of_le_isUnit fun x hx => by
      change x ∉ P at hx
      exact Classical.not_not.mp hx
  have hlen := KaehlerDifferent.length_kaehler_eq_count (O := W) (maximalIdeal V)
    (IsDiscreteValuationRing.not_a_field V) P (IsDiscreteValuationRing.not_a_field W)
  obtain ⟨Q, hQ, hdiff⟩ := Ideal.eq_prime_pow_mul_coprime (differentIdeal_ne_bot (A := V) (B := W)) P
  have htop : Q = ⊤ := by
    by_contra hne
    rw [sup_of_le_left (IsLocalRing.le_maximalIdeal hne)] at hQ
    exact (maximalIdeal.isMaximal W).ne_top hQ
  rw [htop, Ideal.mul_top] at hdiff
  exact ⟨_, hdiff, hlen⟩

end Different

end Langlands.CommutativeAlgebra.DVRCompletionInvariants
