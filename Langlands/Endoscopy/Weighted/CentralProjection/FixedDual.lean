import Langlands.Endoscopy.DualTorus

/-! # Fixed points in the dual torus under central projection -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.CentralProjection

open Nonstandard Multiplicative

universe u v w t

/-- The torus on the cover side uses the full coroot lattice of the initial group. -/
abbrev CoverTorus (D : BasedDatum) := Multiplicative (D.datum.corootSpan ℤ) →* ℂˣ

/-- Restrict to the cocharacters of the simply connected cover. -/
def restrictDual (D : BasedDatum) : DualTorus D →* CoverTorus D where
  toFun κ := κ.comp (D.datum.corootSpan ℤ).subtype.toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Fixed torus points and evaluation of the dual roots, indexed by the initial roots. -/
structure CorootSystem (I T : Type*) [CommGroup T] where
  fixed : Subgroup T
  eval : I → T →* ℂˣ

/-- Fixed centre for the subsystem `R`. -/
def CorootSystem.center {I T : Type*} [CommGroup T] (A : CorootSystem I T)
    (R : Set I) : Subgroup T where
  carrier κ := κ ∈ A.fixed ∧ ∀ i ∈ R, A.eval i κ = 1
  one_mem' := ⟨A.fixed.one_mem, fun i _ => map_one _⟩
  mul_mem' h k := ⟨A.fixed.mul_mem h.1 k.1,
    fun i hi => by rw [map_mul, h.2 i hi, k.2 i hi, one_mul]⟩
  inv_mem' h := ⟨A.fixed.inv_mem h.1, fun i hi => by rw [map_inv, h.2 i hi, inv_one]⟩

variable (D : BasedDatum) {Γ : Type*} [Group Γ] (ρ : Γ →* D.datum.Aut)

/-- Evaluation on the original cocharacter lattice with the dual Galois action. -/
def originalSystem : CorootSystem D.I (DualTorus D) where
  fixed :=
    { carrier := {κ | ∀ g, dualAction D (ρ g) κ = κ}
      one_mem' := fun _ => map_one _
      mul_mem' := fun h k g => by rw [map_mul, h g, k g]
      inv_mem' := fun h g => by rw [map_inv, h g] }
  eval i :=
    { toFun := fun κ => κ (ofAdd (D.datum.coroot i))
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

/-- On the cover, fixedness can be tested on the generating coroots. -/
def coverSystem : CorootSystem D.I (CoverTorus D) where
  fixed :=
    { carrier := {κ | ∀ g i, κ (ofAdd (D.datum.corootSpanMem ℤ ((ρ g).indexEquiv.symm i))) =
        κ (ofAdd (D.datum.corootSpanMem ℤ i))}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun h k g i => by rw [MonoidHom.mul_apply, MonoidHom.mul_apply, h g i, k g i]
      inv_mem' := fun h g i => by rw [MonoidHom.inv_apply, MonoidHom.inv_apply, h g i] }
  eval i :=
    { toFun := fun κ => κ (ofAdd (D.datum.corootSpanMem ℤ i))
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

/-- Restriction maps fixed points onto fixed points for a finite based action,
and preserves evaluation on each individual coroot. -/
def FixedDualStatement : Prop :=
  ∀ (D : BasedDatum.{u,v,w}) {Γ : Type t} [Group Γ] [Fintype Γ] (ρ : Γ →* D.datum.Aut),
    (∀ g, (ρ g).indexEquiv '' D.simple = D.simple) →
      (originalSystem D ρ).fixed.map (restrictDual D) = (coverSystem D ρ).fixed ∧
      ∀ i κ, (coverSystem D ρ).eval i (restrictDual D κ) = (originalSystem D ρ).eval i κ

end Langlands.Endoscopy.Weighted.CentralProjection
