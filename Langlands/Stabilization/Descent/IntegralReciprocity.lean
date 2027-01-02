import Langlands.Stabilization.Descent.UnitNorm
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilUnramified
import Langlands.ClassFieldTheory.Local.WeilReciprocityProof

/-! # The integral character test via actual Weil inertia -/

noncomputable section

universe u

namespace Langlands.Stabilization.Descent.UnitNorm

open ClassFieldTheory.Global ClassFieldTheory.Global.RelativeWeilGroup
open Global.CompletionPadic Global.AdelicFunctoriality NumberField IsDedekindDomain
open LocalClassField LocalFactor.RankOne Weil.Local CategoryTheory
open scoped MonoidalCategory Global.AdelicFunctoriality.FiniteExtension TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : Global.FinitePlace F) (w : Global.FinitePlace E) [w.asIdeal.LiesOver v.asIdeal]
    (he : w.asIdeal.ramificationIdx (𝓞 F) = 1)

local notation "K" => padicField v
local notation "L" => towerPadicField v w

/-- The map of inertia groups induced by the given embedding of completions. -/
def inertiaMap : localInertia L →* localInertia K :=
  ((completionWeilMap v w).toMonoidHom.comp (localInertia L).subtype).codRestrict _
    fun i => (extensionWeilMap_mem_localInertia K L (completionPadicAlgHom v w) i.val).mpr i.property

include he in
theorem inertiaMap_bijective : Function.Bijective (inertiaMap v w) := by
  constructor
  · intro a b hab
    exact Subtype.ext (extensionWeilMap_injective K L (completionPadicAlgHom v w)
      (congrArg Subtype.val hab))
  · intro i
    have hi : localDegree K i.val = 1 := i.property
    have hd : localDegreeInt K i.val = 0 := congrArg Multiplicative.toAdd hi
    obtain ⟨t, ht⟩ := (mem_completionWeilMap_range_iff v w he i.val).mpr
      (by rw [hd]; exact dvd_zero _)
    have ht' : t ∈ localInertia L :=
      (extensionWeilMap_mem_localInertia K L (completionPadicAlgHom v w) t).mp
        (show (completionWeilMap v w).toMonoidHom t ∈ localInertia K by rw [ht]; exact i.property)
    exact ⟨⟨t, ht'⟩, Subtype.ext ht⟩

/-- The inverse identifies an inertia element over the base with its
unique lift to the unramified splitting field. -/
def inertiaEquiv : localInertia L ≃* localInertia K :=
  MulEquiv.ofBijective _ (inertiaMap_bijective v w he)

/-- The geometrically normalized reciprocity isomorphism for the upper field. -/
def geometric : ReciprocityCandidate L :=
  (weilReciprocityTheorems.1 _ L (L).canonicalTopologicalData).choose

theorem geometric_spec : GeometricWeilReciprocityRelation L (L).canonicalTopologicalData
    (geometric v w) :=
  (weilReciprocityTheorems.1 _ L (L).canonicalTopologicalData).choose_spec.1

private def artin {p : ℕ} [Fact p.Prime] (k : PadicField.{u} p) (e : ReciprocityCandidate k) :
    localWeilGroup k →* k.Carrierˣ :=
  e.toMonoidHom.comp (WeilQuotients.projection (localResidueDegree k)).toMonoidHom

private theorem artin_image {p : ℕ} [Fact p.Prime] (k : PadicField.{u} p)
    (e : ReciprocityCandidate k) (h : GeometricWeilReciprocityRelation k k.canonicalTopologicalData e) :
    (localInertia k).map (artin k e) = k.canonicalTopologicalData.unitSubgroup := by
  simpa only [WeilQuotients.inertia_eq_image, Subgroup.map_map, localInertia,
    artin] using
      weilReciprocityTheorems.2.2.1 _ k k.canonicalTopologicalData e h

private theorem image :
    (localInertia L).map (artin L (geometric v w)) = localUnits w := by
  rw [artin_image _ _ (geometric_spec v w)]
  ext a
  let T := (L).canonicalTopologicalData
  rw [mem_localUnits_iff, ← T.unitFiltration_zero, T.unitFiltration_eq_principalUnits,
    T.mem_principalUnits_zero]
  exact iff_of_eq (congrArg (fun ν : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ)) =>
    ν a.val = 1) (discreteValuation_padicFieldAt w (residuePrime_eq v w)))

/-- Geometric reciprocity to valuation units, transported along the
unramified identification of inertia groups. -/
def reciprocity : localInertia K →* localUnits w :=
  let r := artin L (geometric v w)
  ((r.comp (localInertia L).subtype).codRestrict (localUnits w)
    (fun i => (image v w).le (Subgroup.mem_map_of_mem r i.property))).comp
      (inertiaEquiv v w he).symm.toMonoidHom

theorem reciprocity_apply (i : localInertia L) :
    (reciprocity v w he (inertiaMap v w i)).val = reciprocityUnits L (geometric v w) i.val := by
  change reciprocityUnits L (geometric v w)
    ((inertiaEquiv v w he).symm (inertiaEquiv v w he i)).val = _
  rw [MulEquiv.symm_apply_apply]

theorem reciprocity_surjective : Function.Surjective (reciprocity v w he) := by
  intro u
  have hu := (image v w).ge u.property
  obtain ⟨i, hi, hiu⟩ := hu
  exact ⟨inertiaMap v w ⟨i, hi⟩, Subtype.ext ((reciprocity_apply v w he ⟨i, hi⟩).trans hiu)⟩

variable [Fintype Gal(w.adicCompletion E/v.adicCompletion F)]
    (D : Rep.{u} ClassFieldTheory.Local.IntegerScalars.{u} Gal(w.adicCompletion E/v.adicCompletion F))

local notation "T" => (localUnitsRepresentation v w ⊗ D)

/-- Evaluate an integral character on the norm of a cocharacter applied
to the reciprocity unit of an inertia element. -/
def restriction {B : Type*} [CommGroup B] :
    (Multiplicative (T).ρ.invariants →* B) →* (localInertia K →* (Multiplicative D →* B)) :=
  MonoidHom.mk' (fun χ => MonoidHom.mk' (fun i => MonoidHom.mk'
    (fun m => χ (probe v w D m.toAdd (reciprocity v w he i))) (by
      intro a b
      simp only [probe, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_mul,
        TensorProduct.tmul_add, map_add, ofAdd_add, map_mul])) (by
      intro i j
      apply MonoidHom.ext
      intro m
      change χ (probe v w D m.toAdd (reciprocity v w he (i*j))) =
        χ (probe v w D m.toAdd (reciprocity v w he i)) *
        χ (probe v w D m.toAdd (reciprocity v w he j))
      rw [map_mul, map_mul, map_mul])) (by
        intros
        exact MonoidHom.ext fun i => MonoidHom.ext fun m => rfl)

theorem restriction_apply {B : Type*} [CommGroup B] (χ : Multiplicative (T).ρ.invariants →* B)
    (i : localInertia K) (m : D) : restriction v w he D χ i (Multiplicative.ofAdd m) =
      χ (probe v w D m (reciprocity v w he i)) := rfl

variable [IsGalois F E]

theorem restriction_injective [Module.Free ClassFieldTheory.Local.IntegerScalars.{u} D]
    {B : Type*} [CommGroup B] : Function.Injective (restriction v w he D (B := B)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro χ h
  apply (character_iff v w D he χ).mpr
  intro m a
  obtain ⟨i, rfl⟩ := reciprocity_surjective v w he a
  exact DFunLike.congr_fun (DFunLike.congr_fun h i) (Multiplicative.ofAdd m)

/-- Detection on any quotient generated by the integral torus. The
coordinates of the central value need only separate points. -/
theorem detects [Module.Free ClassFieldTheory.Local.IntegerScalars.{u} D]
    {B H Z : Type*} [CommGroup B] [Group H] [Group Z]
    (q : Multiplicative (T).ρ.invariants →* H) (hq : Function.Surjective q)
    (j : Z →* (Multiplicative D →* B)) (hj : Function.Injective j)
    (χ : H →* B) (r : localInertia K →* Z)
    (hr : ∀ (i : localInertia K) (m : D),
      χ (q (probe v w D m (reciprocity v w he i))) = j (r i) (Multiplicative.ofAdd m)) :
    r = 1 ↔ χ = 1 := by
  have hh : restriction v w he D (χ.comp q) = j.comp r :=
    MonoidHom.ext fun i => MonoidHom.ext fun m => hr i m.toAdd
  constructor
  · intro h
    have hc : χ.comp q = 1 := by
      apply restriction_injective v w he D
      rw [hh, h, map_one]
      exact MonoidHom.ext fun _ => j.map_one
    apply MonoidHom.ext
    intro x
    obtain ⟨a, rfl⟩ := hq x
    exact DFunLike.congr_fun hc a
  · intro h
    apply MonoidHom.ext
    intro i
    apply hj
    rw [MonoidHom.one_apply, map_one, ← MonoidHom.comp_apply, ← hh, h]
    exact DFunLike.congr_fun (map_one (restriction v w he D (B := B))) i

end Langlands.Stabilization.Descent.UnitNorm
