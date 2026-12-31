import Langlands.Endoscopy.Rigid.Global.TateLatticeAssembly
import Langlands.ClassFieldTheory.Global.IdeleClassFundamentalTateInput

/-! # The global correction with idèle class coefficients -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.TateLattice

open _root_.CategoryTheory NumberField Galois ClassFieldTheory.Global Tate groupCohomology
open scoped Classical NumberField

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private theorem transport {G H X : Type u} [Group G] [Group H] [Fintype G] [Fintype H]
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [DistribMulAction G X]
    (e : G ≃* H) (M : Rep.{u} IntegralScalar.{u} H) (c : cocycles₂ M)
    (hc : IsTateClass M (H2π M c)) (l : X →+ ℤ) (hl : ∀ (g : G) x, l (g⁻¹ • x) = l x)
    (b : G → X →+ M) (hb : ∀ g h x, M.ρ (e g) (b h (g⁻¹ • x)) - b (g*h) x + b g x =
      l x • c (e g,e h)) :
    ∃ (y : X →+ ℤ) (v : X →+ M), (∀ x, ∑ g : G, y (g⁻¹ • x) = l x) ∧
      ∀ g x, b g x - ∑ t : G, y ((g*t)⁻¹ • x) • c (e g,e t) = M.ρ (e g) (v (g⁻¹ • x)) - v x := by
  let := DistribMulAction.compHom X e.symm.toMonoidHom
  have heq (g : G) : e.toEquiv g = e g := rfl
  have he (g : H) (x : X) : g⁻¹ • x = (e.symm g)⁻¹ • x := by
    change e.symm g⁻¹ • x = _
    rw [map_inv]
  obtain ⟨y,v,hy,hv⟩ := sections M c hc l (fun g x => by rw [he, hl]) (fun g => b (e.symm g))
    (fun g h x => by
      rw [he, map_mul]
      simpa only [MulEquiv.apply_symm_apply] using hb (e.symm g) (e.symm h) x)
  refine ⟨y,v,fun x => ?_,fun g x => ?_⟩
  · have h := hy x
    rw [← Equiv.sum_comp e.toEquiv] at h
    simpa only [heq, he, MulEquiv.symm_apply_apply] using h
  · have h := hv (e g) x
    rw [← Equiv.sum_comp e.toEquiv] at h
    simpa only [heq, he, map_mul, MulEquiv.symm_apply_apply] using h

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (i : Index F) {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    [DistribMulAction i.level.Quot X]

local notation "E" => i.field
local notation "J" => IdeleGroup (𝓞 E) E
local notation "A" => Additive J
local notation "Q" => i.level.Quot
local notation "W" => i.PlacesAbove ι
local notation "M" => relativeIdeleClassRepresentation F E

attribute [local instance] Index.quotientIdeleAction Index.quotientClassAction additiveAction

private theorem global_tate (c : i.TateCocycle ι) (hc : c.IsFundamental) (w : W) :
    IsTateClass M (c.globalComponent w).cohomologyClass := by
  rw [hc.1 w]
  intro S
  obtain ⟨h1,h2,h3⟩ := fundamentalClass_subgroupConditions F E tateFamily
    tateFamily_spec.1 tateFamily_spec.2.1 S
  have hmem : ∀ y, y ∈ AddSubgroup.zmultiples
      ((groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype M)) 2).hom (tateFamily F E)) :=
    fun y => h3 ▸ AddSubgroup.mem_top y
  refine ⟨ModuleCat.isZero_iff_subsingleton.mpr h1, ?_, fun y => ?_⟩
  · rw [← h2]
    exact addOrderOf_eq_card_of_forall_mem_zmultiples hmem
  · obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hmem y)
    exact ⟨m,hm.symm⟩

/-- A principal cocycle is a weighted sum with degree zero plus a principal coboundary. -/
theorem principal_expression (z : Q → Q → X →+ A) (hz : Cocycle z)
    (hp : ∀ q r x, i.classMap.toAdditive (z q r x) = 0)
    (hi : i.Admissible ι) (hg : ∀ v, Sum.inr v ∉ i.places → Good ι i z v)
    (c : i.TateCocycle ι) (hc : c.IsFundamental) :
    ∃ (d : W → X →+ ℤ) (b : Q → X →+ A), (∀ x, ∑ w, d w x = 0) ∧
      (∀ (q : Q) w x, d (i.shift ι q w) (q • x) = d w x) ∧
      (∀ q x, i.classMap.toAdditive (b q x) = 0) ∧
      ∀ q r x, z q r x = (∑ w, d w x • entries ι i c q r w) +
        (q • b r (q⁻¹ • x) - b (q*r) x + b q x) := by
  obtain ⟨d,b,hd,hb⟩ := assemble ι i z hz hi hg c hc
  let w₀ := Classical.choice hi.nonempty_places
  let k := (c.globalComponent w₀).toCocycle₂
  let : MulAction Q W := {
    smul := i.shift ι
    one_smul := Index.shift_one
    mul_smul := Index.shift_mul }
  refine removeDegree (C := Additive (IdeleClassGroup (𝓞 E) E)) i.classMap.toAdditive
    ?_ (fun _ _ => rfl) w₀ (entries ι i c) ?_
    (fun q r => k (i.galEquiv q,i.galEquiv r)) ?_ ?_ z hp d hd b hb
  · exact fun x => ⟨Additive.ofMul (i.ideleRep x.toMul), congrArg Additive.ofMul
      (i.classMap_ideleRep x.toMul)⟩
  · intro q r t w
    exact congrArg (fun a : i.TateValue ι => Additive.ofMul (a.val w)) (c.cocycle q r t).symm
  · intro q r w
    exact congrArg Additive.ofMul (c.globalComponent_apply w₀ w q r).symm
  · exact transport i.galEquiv M k (global_tate ι i c hc w₀)

end Langlands.Endoscopy.Rigid.Global.TateLattice
