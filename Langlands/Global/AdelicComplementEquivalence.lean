import Langlands.Global.AdelicFiniteFactors
import Langlands.Global.AdelicIntegralSubgroups
import Langlands.Global.AdelicIwasawaAssembly

/-! # Comparing adelic complements by their local charts -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Filter Set Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Global.AdelicGroupPoints

universe u v

variable (F : Type u) [Field F] [NumberField F]
  (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffine H.X.left]
  {I : Type v} (j : I ↪ Place F)
  (e : ∀ i, i ∉ Set.range j → PlaceGroupPoints F G i ≃ₜ* PlaceGroupPoints F H i)

local notation "C" => finiteFactorComplement F G j
local notation "D" => finiteFactorComplement F H j

variable (U : ∀ p : FinitePlace F, Subgroup (PlaceGroupPoints F G (.inr p)))
  (V : ∀ p : FinitePlace F, Subgroup (PlaceGroupPoints F H (.inr p)))

attribute [local instance] Classical.propDecidable

private def transportedCoordinate (g : C) (i : Place F) : PlaceGroupPoints F H i :=
  if hi : i ∉ Set.range j then e i hi (atPlace F G i g) else 1

variable (he : ∀ (p : FinitePlace F) (hp : Sum.inr p ∉ Set.range j) (g : PlaceGroupPoints F G (.inr p)),
    e (.inr p) hp g ∈ V p ↔ g ∈ U p)

include he in
omit [IsAffine G.X.left] [IsAffine H.X.left] in
private theorem transportedCoordinate_mem (g : C) (p : FinitePlace F)
    (hg : atPlace F G (.inr p) g ∈ U p) : transportedCoordinate F G H j e g (.inr p) ∈ V p := by
  by_cases hp : Sum.inr p ∉ Set.range j
  · rw [transportedCoordinate, dite_eq_left hp]
    exact (he p hp _).mpr hg
  · rw [transportedCoordinate, dite_eq_right hp]
    exact (V p).one_mem

variable (hV : IsUniformlyIntegral F H (extendFinite F H V))
  (hUcof : ∀ g : AdelicGroupPoints F G, ∀ᶠ p in cofinite, atPlace F G (.inr p) g ∈ U p)

include he hV hUcof in
omit [IsAffine G.X.left] [IsAffine H.X.left] in
private theorem transportedCoordinate_isAdelicFamily (g : C) :
    IsAdelicFamily F H (transportedCoordinate F G H j e g) := by
  intro a
  filter_upwards [hV a, hUcof g] with p hval hg
  exact hval _ (transportedCoordinate_mem F G H j e U V he g p hg)

private def transportedPoint (g : C) : AdelicGroupPoints F H :=
  glue F H (transportedCoordinate F G H j e g)
    (transportedCoordinate_isAdelicFamily F G H j e U V he hV hUcof g)

local notation "pnt" => transportedPoint F G H j e U V he hV hUcof

omit [IsAffine G.X.left] in
private theorem atPlace_transportedPoint (g : C) (i : Place F) :
    atPlace F H i (pnt g) = transportedCoordinate F G H j e g i :=
  atPlace_glue F H _ (transportedCoordinate_isAdelicFamily F G H j e U V he hV hUcof g) i

private def transportComplement : C →* D where
  toFun g := ⟨pnt g, by
    rw [mem_finiteFactorComplement]
    intro a
    rw [atPlace_transportedPoint, transportedCoordinate, dite_eq_right (not_not_intro ⟨a, rfl⟩)]⟩
  map_one' := by
    apply Subtype.ext
    apply ext_atPlace F H
    intro i
    change atPlace F H i (pnt 1) = atPlace F H i 1
    rw [atPlace_transportedPoint]
    by_cases hi : i ∉ Set.range j <;> simp [transportedCoordinate, hi]
  map_mul' g k := by
    apply Subtype.ext
    apply ext_atPlace F H
    intro i
    change atPlace F H i (pnt (g * k)) = atPlace F H i (pnt g * pnt k)
    rw [map_mul, atPlace_transportedPoint, atPlace_transportedPoint, atPlace_transportedPoint]
    by_cases hi : i ∉ Set.range j
    · simp only [transportedCoordinate, dite_eq_left hi, Subgroup.coe_mul, map_mul]
    · simp only [transportedCoordinate, dite_eq_right hi, mul_one]

omit [IsAffine G.X.left] in
private theorem atPlace_transportComplement (g : C) (i : Place F) :
    atPlace F H i (transportComplement F G H j e U V he hV hUcof g) =
      transportedCoordinate F G H j e g i :=
  atPlace_transportedPoint F G H j e U V he hV hUcof g i

private theorem continuous_transportComplement [LocallyOfFiniteType G.X.hom]
    (hUopen : ∀ p, IsOpen (U p : Set (PlaceGroupPoints F G (.inr p)))) :
    Continuous (transportComplement F G H j e U V he hV hUcof) := by
  let W : Set C := {g | (g : AdelicGroupPoints F G) ∈ finiteIntegralSubgroup F G U ∅}
  have hW : IsOpen W :=
    (isOpen_finiteIntegralSubgroup F G U hUopen hUcof).preimage continuous_subtype_val
  have h₁ : (1 : C) ∈ W := (finiteIntegralSubgroup F G U ∅).one_mem
  apply continuous_of_continuousAt_one (transportComplement F G H j e U V he hV hUcof)
  refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt (hW.mem_nhds h₁)
  apply continuous_induced_rng.mpr
  let k (g : W) (i : Place F) : extendFinite F H V i :=
    ⟨transportedCoordinate F G H j e g i, by
      cases i with
      | inl w => exact Subgroup.mem_top _
      | inr p =>
        apply transportedCoordinate_mem F G H j e U V he
        exact (mem_finiteIntegralSubgroup F G U ∅ g.val).mp g.property p (Finset.notMem_empty p)⟩
  have hk : Continuous k := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    by_cases hi : i ∉ Set.range j
    · simp only [transportedCoordinate, dite_eq_left hi]
      exact (e i hi).continuous.comp ((atPlace F G i).continuous.comp
        (continuous_subtype_val.comp (continuous_subtype_val : Continuous ((↑) : W → C))))
    · simpa only [k, transportedCoordinate, dite_eq_right hi] using
        (continuous_const : Continuous (fun _ : W => (1 : PlaceGroupPoints F H i)))
  have heq : (fun g : W => (transportComplement F G H j e U V he hV hUcof g :
      AdelicGroupPoints F H)) = fun g => hV.compactProductLift.lift (k g) := by
    funext g
    apply ext_atPlace F H
    intro i
    rw [atPlace_transportComplement]
    exact (hV.compactProductLift.eval_lift (k g) i).symm
  change Continuous (fun g : W => (transportComplement F G H j e U V he hV hUcof g :
    AdelicGroupPoints F H))
  rw [heq]
  exact hV.compactProductLift.continuous_lift.comp hk

variable (hU : IsUniformlyIntegral F G (extendFinite F G U))
  (hVcof : ∀ g : AdelicGroupPoints F H, ∀ᶠ p in cofinite, atPlace F H (.inr p) g ∈ V p)

include he in
omit [IsAffine G.X.left] [IsAffine H.X.left] in
private theorem transportedCoordinate_symm_mem (p : FinitePlace F)
    (hp : Sum.inr p ∉ Set.range j) (g : PlaceGroupPoints F H (.inr p)) :
    (e (.inr p) hp).symm g ∈ U p ↔ g ∈ V p := by
  rw [← he p hp, ContinuousMulEquiv.apply_symm_apply]

/-- Local topological group isomorphisms away from the selected places induce a topological
group isomorphism of the two adelic complements when they respect the integral subgroups. -/
def complementEquiv [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (hUopen : ∀ p, IsOpen (U p : Set (PlaceGroupPoints F G (.inr p))))
    (hVopen : ∀ p, IsOpen (V p : Set (PlaceGroupPoints F H (.inr p)))) : C ≃ₜ* D where
  toFun := transportComplement F G H j e U V he hV hUcof
  invFun := transportComplement F H G j (fun i hi => (e i hi).symm) V U
    (transportedCoordinate_symm_mem F G H j e U V he) hU hVcof
  left_inv g := by
    apply Subtype.ext
    apply ext_atPlace F G
    intro i
    simp only [atPlace_transportComplement, transportedCoordinate]
    by_cases hi : i ∉ Set.range j
    · simp only [dite_eq_left hi, ContinuousMulEquiv.symm_apply_apply]
    · obtain ⟨a, rfl⟩ := not_not.mp hi
      rw [dite_eq_right hi, (mem_finiteFactorComplement F G j _).mp g.property a]
  right_inv g := by
    apply Subtype.ext
    apply ext_atPlace F H
    intro i
    simp only [atPlace_transportComplement, transportedCoordinate]
    by_cases hi : i ∉ Set.range j
    · simp only [dite_eq_left hi, ContinuousMulEquiv.apply_symm_apply]
    · obtain ⟨a, rfl⟩ := not_not.mp hi
      rw [dite_eq_right hi, (mem_finiteFactorComplement F H j _).mp g.property a]
  map_mul' := map_mul (transportComplement F G H j e U V he hV hUcof)
  continuous_toFun := continuous_transportComplement F G H j e U V he hV hUcof hUopen
  continuous_invFun := continuous_transportComplement F H G j (fun i hi => (e i hi).symm) V U
    (transportedCoordinate_symm_mem F G H j e U V he) hU hVcof hVopen

/-- On an unselected place, the adelic equivalence acts by the chosen local chart. -/
theorem atPlace_complementEquiv [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (hUopen : ∀ p, IsOpen (U p : Set (PlaceGroupPoints F G (.inr p))))
    (hVopen : ∀ p, IsOpen (V p : Set (PlaceGroupPoints F H (.inr p))))
    (g : C) (i : Place F) (hi : i ∉ Set.range j) :
    atPlace F H i (complementEquiv F G H j e U V he hV hUcof hU hVcof hUopen hVopen g) =
      e i hi (atPlace F G i g) := by
  rw [show atPlace F H i (complementEquiv F G H j e U V he hV hUcof hU hVcof hUopen hVopen g) =
      transportedCoordinate F G H j e g i from
    atPlace_transportComplement F G H j e U V he hV hUcof g i]
  simp only [transportedCoordinate, dite_eq_left hi]

end Langlands.Global.AdelicGroupPoints
