import Langlands.Endoscopy.Rigid.Global.TateLatticeGlobal
import Langlands.Endoscopy.Rigid.Global.TateLatticeH2Statement

/-! # Relative degree-two Tate duality for a lattice -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois Multiplicative Langlands.Global.AdelicFunctoriality
open scoped NumberField Classical

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

namespace TateLattice

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (i : Index F) {X : Type u} [AddCommGroup X]

local notation "E" => i.field
local notation "J" => IdeleGroup (𝓞 E) E
local notation "A" => Additive J
local notation "Q" => i.level.Quot
local notation "W" => i.PlacesAbove ι
local notation "U" => IdeleGroup.unitEmbedding (𝓞 E) E

attribute [local instance] Index.quotientIdeleAction additiveAction

private def diagonal (x : Eˣ) : A := Additive.ofMul (U x)

private theorem diagonal_inj : Function.Injective (diagonal i) :=
  Additive.ofMul.injective.comp (Index.TateValue.principal_injective (i := i))

private theorem diagonal_mul (x y : Eˣ) : diagonal i (x*y) = diagonal i x + diagonal i y :=
  congrArg Additive.ofMul (map_mul U x y)

private theorem diagonal_act (q : Q) (x : Eˣ) :
    diagonal i (Units.mapEquiv (i.galEquiv q).toRingEquiv.toMulEquiv x) = q • diagonal i x :=
  congrArg Additive.ofMul (ideleEquiv_diagonal (i.galEquiv q).toRingEquiv x).symm

private def embed (f : Multiplicative X →* Eˣ) : X →+ A := ((U).comp f).toAdditiveRight

private theorem trivial_class (f : Multiplicative X →* Eˣ) (x : X) :
    i.classMap.toAdditive (embed i f x) = 0 := by
  change i.classMap (U (f (ofAdd x))) = 1
  exact (QuotientGroup.eq_one_iff _).mpr ⟨f (ofAdd x),rfl⟩

private theorem descend (b : X →+ A) (hb : ∀ x, i.classMap.toAdditive (b x) = 0) :
    ∃ t : Multiplicative X →* Eˣ, ∀ x, diagonal i (t (ofAdd x)) = b x := by
  have hex (x : X) : ∃ y : Eˣ, diagonal i y = b x := by
    change ∃ y : Eˣ, U y = (b x).toMul
    exact (QuotientGroup.eq_one_iff (N := IdeleGroup.principalSubgroup (𝓞 E) E) _).mp (hb x)
  choose a ha using hex
  let t : Multiplicative X →* Eˣ := {
    toFun x := a x.toAdd
    map_one' := by
      apply diagonal_inj i
      change diagonal i (a 0) = diagonal i 1
      rw [ha, map_zero, diagonal, map_one]
      rfl
    map_mul' x y := by
      apply diagonal_inj i
      change diagonal i (a (x.toAdd + y.toAdd)) = _
      rw [diagonal_mul, ha, ha, ha, map_add] }
  exact ⟨t,ha⟩

private theorem cancel_base {V Y : Type u} [Fintype V] [AddCommGroup Y] (d : V → ℤ)
    (hd : ∑ w, d w = 0) (y z : Y) : y - ∑ w, d w • z = y := by
  rw [← Finset.sum_smul, hd, zero_smul, sub_zero]

private theorem ratios (a : i.TateValue ι) (d : W → ℤ) (hd : ∑ w, d w = 0) (b : W) :
    diagonal i (∏ w, (a.ratio w b) ^ d w) = ∑ w, d w • Additive.ofMul (a.val w) := by
  simp only [diagonal, map_prod, map_zpow, Index.TateValue.ratio_spec,
    ofMul_prod, ofMul_zpow, ofMul_div, zsmul_sub,
    Finset.sum_sub_distrib]
  exact cancel_base d hd _ _

private theorem rearrange {Y : Type u} [AddCommGroup Y] (a b c d e : Y)
    (h : a = e + (c - b + d)) : a + b = d + c + e := by rw [h]; abel

private theorem at_index (hi : i.Admissible ι) [Module.Free ℤ X] [Module.Finite ℤ X]
    [DistribMulAction i.level.Quot X] (a : Q → Q → (Multiplicative X →* Eˣ))
    (hz : Cocycle (fun q r => embed i (a q r)))
    (hg : ∀ v, Sum.inr v ∉ i.places → Good ι i (fun q r => embed i (a q r)) v)
    (c : i.TateCocycle ι) (hc : c.IsFundamental) :
    ∃ (d : X →+ (W → ℤ)) (t : Q → (Multiplicative X →* Eˣ)),
      (∀ x, ∑ w, d x w = 0) ∧ (∀ (q : Q) x w, d (q • x) (i.shift ι q w) = d x w) ∧
      ∀ q r x b, a q r (ofAdd x) * t (q*r) (ofAdd x) = t q (ofAdd x) *
        Units.mapEquiv (i.galEquiv q).toRingEquiv.toMulEquiv (t r (ofAdd (q⁻¹ • x))) *
        ∏ w, ((c (q,r)).ratio w b) ^ d x w := by
  obtain ⟨d,b,hd,he,hb,h⟩ := principal_expression ι i _ hz (fun q r => trivial_class i (a q r))
    hi hg c hc
  choose t ht using fun q => descend i (b q) (hb q)
  refine ⟨AddMonoidHom.pi d,t,hd,fun q x w => he q w x,?_⟩
  intro q r x w₀
  apply diagonal_inj i
  rw [diagonal_mul, diagonal_mul, diagonal_mul, diagonal_act, ht, ht, ht,
    ratios ι i (c (q,r)) ((AddMonoidHom.pi d) x) (hd x) w₀]
  exact rearrange _ _ _ _ _ (h q r x)

end TateLattice

open TateLattice

attribute [local instance] Index.quotientIdeleAction additiveAction

/-- Degree-two surjectivity for the ratio component of any fundamental Tate cocycle. -/
theorem tateLatticeH2 : TateLatticeH2Statement.{u} := by
  intro F _ _ ι i hi X _ _ _ _ a _ ha
  let z := fun q r => embed i (a q r)
  have hz : Cocycle z := by
    intro q r s x
    have h := congrArg (diagonal i) (ha q r s x)
    rw [diagonal_mul, diagonal_act, diagonal_mul] at h
    exact h
  obtain ⟨S,hS,hj,hg⟩ := enlarge ι i z hi
  let : DistribMulAction (i.withPlaces S).level.Quot X :=
    inferInstanceAs (DistribMulAction i.level.Quot X)
  exact ⟨S,hS,hj,at_index ι (i.withPlaces S) hj a hz hg⟩

end Langlands.Endoscopy.Rigid.Global
