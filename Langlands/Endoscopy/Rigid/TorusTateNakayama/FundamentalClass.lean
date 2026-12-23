import Langlands.Endoscopy.Rigid.TorusTateNakayama.LevelField
import Langlands.GaloisCohomology.Field.RelativeInflation
import Langlands.GaloisCohomology.Local.FiniteInvariant

/-! # A fundamental cocycle of a level as a cocycle of the finite Galois group -/

noncomputable section

universe u

open CategoryTheory IntermediateField

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Rigid

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- A unit of `K` fixed by the subgroup of a level, as a unit of the level field. -/
def Level.fieldUnit (i : Level F K) (x : Kˣ)
    (hx : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      Units.map (σ : K →* K) x = x) : i.fieldˣ where
  val := ⟨x.val, (mem_fixedField_iff _ _).mpr fun σ hσ =>
    congrArg Units.val (hx σ hσ)⟩
  inv := ⟨(x⁻¹ : Kˣ).val, (mem_fixedField_iff _ _).mpr fun σ hσ =>
    congrArg Units.val ((map_inv (Units.map (σ : K →* K)) x).trans (congrArg (·⁻¹) (hx σ hσ)))⟩
  val_inv := Subtype.ext x.mul_inv
  inv_val := Subtype.ext x.inv_mul

omit [IsSepClosure F K] in
theorem Level.map_fieldUnit (i : Level F K) (x : Kˣ)
    (hx : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      Units.map (σ : K →* K) x = x) :
    Units.map (algebraMap i.field K).toMonoidHom (i.fieldUnit x hx) = x :=
  Units.ext rfl

/-- The inverse of `Γ_{E/F} ≃ Gal(E/F)` applied to a restriction is the class of the
automorphism. -/
theorem Level.quotEquiv_symm_restrict (i : Level F K) (σ : K ≃ₐ[F] K) :
    i.quotEquiv.symm (AlgEquiv.restrictNormalHom i.field σ) = (σ : i.Quot) := by
  rw [MulEquiv.symm_apply_eq, Level.quotEquiv_mk]

/-- The function `Gal(E/F)² → Eˣ` of a `2`-cochain `c` on `Γ_{E/F}` whose values are fixed by
the subgroup of the level. -/
def Level.finiteCochain (i : Level F K) (c : i.Quot → i.Quot → Kˣ)
    (hc : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ a b, Units.map (σ : K →* K) (c a b) = c a b)
    (p : (i.field ≃ₐ[F] i.field) × (i.field ≃ₐ[F] i.field)) : Additive i.fieldˣ :=
  Additive.ofMul (i.fieldUnit (c (i.quotEquiv.symm p.1) (i.quotEquiv.symm p.2))
    fun σ hσ => hc σ hσ _ _)

theorem Level.finiteCochain_restrict (i : Level F K) (c : i.Quot → i.Quot → Kˣ)
    (hc : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ a b, Units.map (σ : K →* K) (c a b) = c a b) (σ τ : K ≃ₐ[F] K) :
    Units.map (algebraMap i.field K).toMonoidHom (i.finiteCochain c hc
      (AlgEquiv.restrictNormalHom i.field σ, AlgEquiv.restrictNormalHom i.field τ)).toMul =
      c σ τ := by
  simp only [Level.finiteCochain, toMul_ofMul, Level.quotEquiv_symm_restrict, Level.map_fieldUnit]

set_option synthInstance.maxHeartbeats 400000 in
theorem Level.finiteCochain_mem (i : Level F K) (c : i.Quot → i.Quot → Kˣ)
    (hc : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ a b, Units.map (σ : K →* K) (c a b) = c a b)
    (h2 : IsTwoCocycle (fun σ τ : K ≃ₐ[F] K => c σ τ)) :
    i.finiteCochain c hc ∈ groupCohomology.cocycles₂ (ClassFieldTheory.Local.unitsRepresentation F i.field) := by
  rw [groupCohomology.mem_cocycles₂_iff]
  intro g h j
  obtain ⟨σ, rfl⟩ := (AlgEquiv.restrictNormalHom_surjective K :
    Function.Surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := K) i.field)) g
  obtain ⟨τ, rfl⟩ := (AlgEquiv.restrictNormalHom_surjective K :
    Function.Surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := K) i.field)) h
  obtain ⟨ρ, rfl⟩ := (AlgEquiv.restrictNormalHom_surjective K :
    Function.Surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := K) i.field)) j
  rw [← map_mul, ← map_mul]
  have key := h2.2 σ τ ρ
  have hact : Units.map (algebraMap i.field K).toMonoidHom
      (AlgEquiv.restrictNormalHom i.field σ • (i.finiteCochain c hc
        (AlgEquiv.restrictNormalHom i.field τ, AlgEquiv.restrictNormalHom i.field ρ)).toMul) =
      σ • (c τ ρ) := by
    apply Units.ext
    rw [← Level.finiteCochain_restrict i c hc τ ρ]
    exact (AlgEquiv.restrictNormal_commutes σ i.field _)
  have hK : Units.map (algebraMap i.field K).toMonoidHom
      ((i.finiteCochain c hc (AlgEquiv.restrictNormalHom i.field (σ * τ),
          AlgEquiv.restrictNormalHom i.field ρ)).toMul *
        (i.finiteCochain c hc (AlgEquiv.restrictNormalHom i.field σ,
          AlgEquiv.restrictNormalHom i.field τ)).toMul) =
      Units.map (algebraMap i.field K).toMonoidHom
        ((AlgEquiv.restrictNormalHom i.field σ • (i.finiteCochain c hc
          (AlgEquiv.restrictNormalHom i.field τ, AlgEquiv.restrictNormalHom i.field ρ)).toMul) *
        (i.finiteCochain c hc (AlgEquiv.restrictNormalHom i.field σ,
          AlgEquiv.restrictNormalHom i.field (τ * ρ))).toMul) := by
    rw [map_mul (Units.map (algebraMap i.field K).toMonoidHom),
      map_mul (Units.map (algebraMap i.field K).toMonoidHom), hact,
      Level.finiteCochain_restrict i c hc (σ * τ) ρ, Level.finiteCochain_restrict i c hc σ τ,
      Level.finiteCochain_restrict i c hc σ (τ * ρ)]
    exact (mul_comm _ _).trans key.symm
  exact congrArg Additive.ofMul
    (Units.map_injective (f := (algebraMap i.field K).toMonoidHom) (algebraMap i.field K).injective hK)

/-- The `2`-cocycle of `Gal(E/F)` with values in `Eˣ` defined by a fundamental cocycle. -/
def Level.finiteCocycle (i : Level F K) (c : i.Quot → i.Quot → Kˣ)
    (hc : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ a b, Units.map (σ : K →* K) (c a b) = c a b)
    (h2 : IsTwoCocycle (fun σ τ : K ≃ₐ[F] K => c σ τ)) :
    groupCohomology.cocycles₂ (ClassFieldTheory.Local.unitsRepresentation F i.field) :=
  ⟨i.finiteCochain c hc, i.finiteCochain_mem c hc h2⟩

open GaloisCohomology ClassFieldTheory.Local ProfiniteCohomology Langlands.BrauerComparison in
/-- For a fundamental cocycle `c` of a level `(E/F, n)` with respect to any invariant `inv`, the
inflation to `Γ` of the class of the finite cocycle of `c` has invariant `1/[E : F]`. -/
theorem Level.inv_finiteCocycle (inv : cohomology (unitsModule F K) 2 → RationalModIntegers)
    (i : Level F K) (c : i.Quot → i.Quot → Kˣ) (hc : IsFundamentalCocycle inv i c) :
    inv ((unitsModuleContinuousEquiv F K 2).symm (relativeToContinuous F i.field K 2
      (groupCohomology.H2π (unitsRepresentation F i.field) (i.finiteCocycle c hc.1 hc.2.1)))) =
      rationalClass (1 / (Module.finrank F i.field : ℚ)) := by
  obtain ⟨w, hw, hwv⟩ :=
    exists_cocycle_relativeToContinuous_H2π F i.field K (i.finiteCocycle c hc.1 hc.2.1)
  obtain ⟨c', hc'f, hc'inv⟩ := hc.2.2
  have hwc : w = c' := by
    apply cocycleι_injective
    apply Subtype.ext
    funext v
    have h2 := congrFun hc'f v
    refine (hwv v).trans (Eq.trans ?_ h2.symm)
    exact congrArg Additive.ofMul (Level.finiteCochain_restrict i c hc.1 (v 0) (v 1))
  have hidx : ((i.subgroup : Subgroup (K ≃ₐ[F] K)).index : ℚ) = (Module.finrank F i.field : ℚ) := by
    have h := IntermediateField.finrank_eq_fixingSubgroup_index K i.field
    rw [Level.fixingSubgroup_field] at h
    exact_mod_cast h.symm
  rw [← hw, hwc, hc'inv, hidx]

section Invariant

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

open GaloisCohomology GaloisCohomology.Local ClassFieldTheory.Local ProfiniteCohomology in
/-- The finite cocycle of a fundamental cocycle at a level `(E/F, n)` represents the fundamental
class of `E/F`: its relative invariant is `1/[E : F]`. -/
theorem Level.isFiniteFundamentalClass (i : Level F K) (c : i.Quot → i.Quot → Kˣ)
    (hc : IsFundamentalCocycle (invariant F K) i c) :
    IsFiniteFundamentalClass F i.field K
      (groupCohomology.H2π (unitsRepresentation F i.field) (i.finiteCocycle c hc.1 hc.2.1)) :=
  Level.inv_finiteCocycle (invariant F K) i c hc

end Invariant

end Langlands.Endoscopy.Rigid
