import Langlands.Endoscopy.Rigid.Global.TateLatticeCoordinates
import Langlands.Endoscopy.Rigid.Global.Enlargement
import Langlands.ClassFieldTheory.Global.LocalUnitVanishing

/-! # Restricted product gluing of primitives outside a finite set -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.TateLattice

open _root_.CategoryTheory
open NumberField IsDedekindDomain Galois GaloisCohomology ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality FundamentalClass
open scoped Classical NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

local notation "E" => i.field
local notation "J" => IdeleGroup (𝓞 E) E
local notation "Q" => i.level.Quot
local notation "A" => Additive J

attribute [local instance] Index.quotientIdeleAction additiveAction

variable {X : Type u} [AddCommGroup X] (z : i.level.Quot → i.level.Quot → X →+ Additive (IdeleGroup (𝓞 i.field) i.field))

/-- At a good place the extension is unramified and all entries are integral. -/
def Good (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  (i.finiteAbove ι v).val.asIdeal.ramificationIdx (𝓞 F) = 1 ∧
  ∀ q r x, (pr ι i (.inr v)).hom (z q r x) ∈ Set.range (inc ι i (.inr v)).hom

theorem enlarge [Module.Free ℤ X] [Module.Finite ℤ X] (hi : i.Admissible ι) :
    ∃ S, i.places ⊆ S ∧ (i.withPlaces S).Admissible ι ∧
      ∀ v, Sum.inr v ∉ S → Good ι i z v := by
  let B := Module.Free.chooseBasis ℤ X
  have h := restricted ι i
  have T := Set.finite_iUnion (fun q : Q => Set.finite_iUnion (fun r : Q =>
    Set.finite_iUnion (fun j => h.finite (z q r (B j)))))
  have hrams := (finite_setOf_ramified_wf (F := F) («E» := E)
    (fun v => (i.finiteAbove ι v).val)).image (Sum.inr : _ → Place F)
  obtain ⟨S,hS,hfull,_⟩ := exists_full_superset (i.places.finite_toSet.union (hrams.union T))
  have hs : i.places ⊆ S := fun _ hv => hS (Or.inl hv)
  refine ⟨S,hs,hi.enlarge hs hfull,fun v hv => ⟨?_,?_⟩⟩
  · by_contra hr
    exact hv (hS (Or.inr (Or.inl ⟨v,hr,rfl⟩)))
  intro q r x
  have H (j) : (pr ι i (.inr v)).hom (z q r (B j)) ∈ Set.range (inc ι i (.inr v)).hom := by
    by_contra hn
    exact hv (hS (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨r,
      Set.mem_iUnion.mpr ⟨j,hn⟩⟩⟩))))
  choose y hy using H
  refine ⟨∑ j, B.repr x j • y j, ?_⟩
  conv_rhs => rw [← B.sum_repr x]
  simp only [map_sum, map_zsmul, hy]

private theorem retract (v : HeightOneSpectrum (𝓞 F))
    (he : (i.finiteAbove ι v).val.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∃ r : block ι i (.inr v) ⟶ integral ι i (.inr v),
      ∀ x, r.hom ((inc ι i (.inr v)).hom x) = x := by
  let w := (i.finiteAbove ι v).val
  obtain ⟨π,hπ1,hπ⟩ := exists_fixed_uniformizer v w he
  refine ⟨Rep.coindMap (decompositionHom v w) (unitsRetraction hπ1 hπ), ?_⟩
  intro x
  apply Subtype.ext
  funext g
  have e := localUnitsInclusion_comp_unitsRetraction v w hπ1 hπ
  exact congrArg (fun f => Rep.Hom.hom f (x.1 g)) e

/-- Part of an idèle outside the chosen finite set. -/
def rest (a : A) : A := a - ∑ u : ↥i.places, component ι i u.val a

theorem pr_rest (v : Place F) (a : A) : (pr ι i v).hom (rest ι i a) =
    if v ∈ i.places then 0 else (pr ι i v).hom a := by
  simp only [rest, map_sub, map_sum, pr_component]
  split <;> rename_i h
  · rw [Finset.sum_eq_single (⟨v,h⟩ : ↥i.places)]
    · simp
    · intro u _ hu
      exact ite_eq_right (fun e => hu (Subtype.ext e.symm))
    · simp
  rw [Finset.sum_eq_zero,sub_zero]
  intro u _
  exact ite_eq_right (fun e : v = u.val => h (e.symm ▸ u.property))

variable [DistribMulAction i.level.Quot X]

/-- Glue integral primitives over all places outside the chosen set. -/
theorem glue (hi : i.Admissible ι) (hg : ∀ v, Sum.inr v ∉ i.places → Good ι i z v)
    (hb : ∀ v, Good ι i z v → ∃ b : Q → X →+ A, ∀ q r x,
      component ι i (.inr v) (z q r x) = q • b r (q⁻¹ • x) - b (q*r) x + b q x) :
    ∃ b : Q → X →+ A, ∀ q r x,
      rest ι i (z q r x) = q • b r (q⁻¹ • x) - b (q*r) x + b q x := by
  have H (v : Place F) : ∃ f : Q → X →+ integral ι i v, ∀ q r x,
      (pr ι i v).hom (rest ι i (z q r x)) = (inc ι i v).hom
        ((integral ι i v).ρ (i.galEquiv q) (f r (q⁻¹ • x)) - f (q*r) x + f q x) := by
    by_cases h : v ∈ i.places
    · exact ⟨fun _ => 0, by intros; simp [pr_rest, h]⟩
    cases v with
    | inl v => exact (h (hi.2.2.1 v)).elim
    | inr v =>
      obtain ⟨b,he⟩ := hb v (hg v h)
      obtain ⟨R,hR⟩ := retract ι i v (hg v h).1
      let p := pr ι i (.inr v)
      refine ⟨fun q => R.hom.toLinearMap.toAddMonoidHom.comp
        (p.hom.toLinearMap.toAddMonoidHom.comp (b q)), ?_⟩
      intro q r x
      rw [pr_rest, ite_eq_right h]
      have e := congrArg p.hom (he q r x)
      simp only [p, pr_component, ite_true, map_add, map_sub, pr_smul] at e
      have d := congrArg R.hom e
      rw [map_add, map_sub, Rep.hom_comm_apply] at d
      change _ = (inc ι i (.inr v)).hom ((integral ι i (.inr v)).ρ (i.galEquiv q)
        (R.hom (p.hom (b r (q⁻¹ • x)))) - R.hom (p.hom (b (q*r) x)) + R.hom (p.hom (b q x)))
      rw [← d]
      obtain ⟨u,hu⟩ := (hg v h).2 q r x
      rw [← hu,hR]
  choose f hf using H
  have L (q : Q) (x : X) := (restricted ι i).exists_eq
    (fun v => (inc ι i v).hom (f v q x)) (by
      refine Set.finite_empty.subset fun v h => ?_
      exact (h ⟨_,rfl⟩).elim)
  choose b hb' using L
  let B (q : Q) : X →+ A := {
    toFun := b q
    map_zero' := pr_ext ι i fun v => by rw [hb',map_zero,map_zero,map_zero]
    map_add' := fun x y => pr_ext ι i fun v => by rw [map_add,hb',hb',hb',map_add,map_add] }
  refine ⟨B,fun q r x => pr_ext ι i fun v => ?_⟩
  have Bp (v : Place F) (q : Q) (x : X) : (pr ι i v).hom (B q x) =
      (inc ι i v).hom (f v q x) := hb' q x v
  rw [hf, map_add, map_sub, Rep.hom_comm_apply, map_add, map_sub, pr_smul, Bp, Bp, Bp]

end Langlands.Endoscopy.Rigid.Global.TateLattice
