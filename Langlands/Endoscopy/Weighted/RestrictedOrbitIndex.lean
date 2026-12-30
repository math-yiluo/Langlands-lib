import Langlands.Endoscopy.Weighted.IntegralOrbitChoice
import Langlands.Endoscopy.Weighted.RestrictedCoinvariants
import Langlands.GroupTheory.TwistCoinvariants

/-! # The signed index calculation for a restricted orbit family -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup
open Filter GroupTheory
universe u t w r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- An orbit list with coefficient Frobenius and the ordinary index convention. -/
structure IndexedOrbits {G : Type u} [Group G] (S : LangSubgroup G)
    (J : Type u) [CommGroup J] (I : Type t) (Y : Type w) [AddCommGroup Y] where
  orbits : S.LocalOrbits J I
  action : J ≃* J
  compat : ∀ a, S.frob (orbits.embed a) = orbits.embed (action a)
  value : I → Y
  compare : GroupTheory.TwistCoinvariants action ≃* Multiplicative Y
  sign : ∀ i, compare (GroupTheory.twistClass action (orbits.twist i)) =
    (Multiplicative.ofAdd (value i))⁻¹

namespace IndexedOrbits
section Single
variable {G J : Type u} [Group G] [CommGroup J] {S : LangSubgroup G} {I : Type t}
    {Y : Type w} [AddCommGroup Y] (O : S.IndexedOrbits J I Y)

abbrev localBoundary : J →* J := MonoidHom.id J / O.action.toMonoidHom

theorem boundary_eq : O.localBoundary = twistChange O.action := by
  ext a
  exact div_eq_mul_inv a (O.action a)

/-- Cocharacter comparison in the additive notation of restricted coinvariants. -/
def localIndex : Additive (J ⧸ O.localBoundary.range) ≃+ Y :=
  MulEquiv.toAdditiveLeft ((QuotientGroup.quotientMulEquivOfEq
    (congrArg MonoidHom.range O.boundary_eq)).trans O.compare)

theorem localIndex_apply (z : J) :
    O.localIndex (Additive.ofMul (QuotientGroup.mk z)) =
      (O.compare (GroupTheory.twistClass O.action z)).toAdd := rfl

theorem translated_value (a : I → J) (c : I) :
    O.localIndex (Additive.ofMul (QuotientGroup.mk
      ((O.orbits.translate O.action.toMonoidHom O.compat a).twist c))) = -O.value c := by
  have h := O.orbits.translate_twist O.action.toMonoidHom O.compat a c
  exact (congrArg (fun x => O.localIndex (Additive.ofMul x)) h).trans
    ((O.localIndex_apply _).trans (congrArg Multiplicative.toAdd (O.sign c)))

end Single

variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
    {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}
    {Y : V → Type w} [∀ i, AddCommGroup (Y i)]
    (O : ∀ i, (S i).IndexedOrbits (J i) (I i) (Y i))

/-- Normalize representatives at all places, without changing their ordinary indices. -/
def family : OrbitFamily S J I := OrbitFamily.ofLocal (fun i => (O i).orbits)
  (fun i => (O i).action.toMonoidHom) (fun i => (O i).compat)


theorem family_level (i : V) (c : I i) :
    (family O).level i c = (MulAction.stabilizer (G i) ((O i).orbits.rep c)).comap (O i).orbits.embed :=
  (O i).orbits.translate_level _ (O i).compat _ c

/-- Frobenius restricts to the preimages of the integral groups. -/
def frobenius : (family O).center →* (family O).center where
  toFun a := RestrictedProduct.mk (fun i => (O i).action (a i)) (by
    filter_upwards [a.property] with i hi
    change (O i).orbits.embed ((O i).action (a i)) ∈ (S i).integral
    rw [← (O i).compat]
    exact (S i).stable _ hi)
  map_one' := RestrictedProduct.ext _ _ fun i => map_one (O i).action
  map_mul' _ _ := RestrictedProduct.ext _ _ fun i => map_mul (O i).action _ _

theorem frobenius_embed (a : (family O).center) :
    (restricted S).frob ((family O).embed a) = (family O).embed (frobenius O a) :=
  RestrictedProduct.ext _ _ fun i => (O i).compat (a i)

variable (A : FrobeniusCentralizer (family O).center) (ha : A.frob = frobenius O)
    (hl : ∀ᶠ i in cofinite, ∀ z ∈ (family O).model i, ∃ b ∈ (family O).model i, z * (O i).action b = b)

def localAction : (family O).LocalAction A where
  F i := (O i).action.toMonoidHom
  apply t i := by rw [ha]; rfl
  lang := hl


theorem component_value (i : V) (c : I i) :
    (O i).localIndex ((localAction O A ha hl).component i (((family O).place i).twist c)) = -(O i).value c :=
  (O i).translated_value (O i).orbits.adjust c

include ha hl in
theorem almost_zero (c : (family O).Members) : ∀ᶠ i in cofinite, (O i).value (c.val i) = 0 := by
  filter_upwards [(localAction O A ha hl).almost_zero ((family O).parameter c)] with i hi
  have h := component_value O A ha hl i (c.val i)
  rw [← neg_eq_zero, ← h]
  exact (congrArg (O i).localIndex hi).trans (map_zero _)

open scoped Classical
variable {B : Type r} [AddCommGroup B] (f : ∀ i, Y i →+ B)

/-- The localization maps followed by their maps to a common additive group. -/
def localMap (i : V) : (localAction O A ha hl).Local i →+ B := (f i).comp (O i).localIndex.toAddMonoidHom


/-- The negative sign of the inverse transporter cancels the inversion of Frobenius
in the matching condition. -/
theorem matching (hex : A.principal.map (localAction O A ha hl).proj =
    (AddMonoidHom.toMultiplicative (DFinsupp.sumAddHom (localMap O A ha hl f))).ker)
    (c : (family O).Members) (D : Finset V) (hout : ∀ i, i ∉ D → (O i).value (c.val i) = 0)
    (j : (family O).center) :
    (family O).parameter c / (A.frob j)⁻¹ ∈ A.principal ⊔ A.boundary.range ↔
      ∑ i ∈ D, f i ((O i).value (c.val i)) = (localAction O A ha hl).total (localMap O A ha hl f) j := by
  have hz : ∀ i, i ∉ D → (localAction O A ha hl).component i (((family O).place i).twist (c.val i)) = 0 := by
    intro i hi
    apply (O i).localIndex.injective
    rw [component_value O A ha hl, hout i hi, neg_zero, map_zero]
  rw [(localAction O A ha hl).match_inverse_frob (localMap O A ha hl f) hex c D hz j]
  have hsum : ∑ i ∈ D, localMap O A ha hl f i ((localAction O A ha hl).component i (((family O).place i).twist (c.val i))) =
      -∑ i ∈ D, f i ((O i).value (c.val i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change f i ((O i).localIndex ((localAction O A ha hl).component i
      (((family O).place i).twist (c.val i)))) = _
    rw [component_value O A ha hl, map_neg]
  rw [hsum, neg_inj]

end IndexedOrbits
end Langlands.Endoscopy.Weighted.LangSubgroup
