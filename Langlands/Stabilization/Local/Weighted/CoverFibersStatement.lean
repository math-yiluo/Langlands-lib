import Langlands.Stabilization.Local.Weighted.CoverTestsStatement

/-! # Double classes and the central covering character sum -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy.SimultaneousTransfer QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

namespace CentralCoverChart

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G S : SourceSpace F} (C : CentralCoverChart G S)

/-- The full rational image of the covering. -/
def fullImage : Subgroup (rationalPoints G.G) where
  carrier := {g | ∃ z : C.Z, ∃ x, g = z.val * C.proj x}
  one_mem' := ⟨1, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨z,x,rfl⟩ ⟨w,y,rfl⟩
    refine ⟨z*w, x*y, ?_⟩
    rw [Subgroup.coe_mul, map_mul, mul_assoc, ← mul_assoc (C.proj x), ← C.central w]
    simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨z,x,rfl⟩
    refine ⟨z⁻¹, x⁻¹, ?_⟩
    rw [mul_inv_rev, map_inv, C.central, Subgroup.coe_inv]

/-- The image of the quotient map induced by `x ↦ q(x)u`. -/
def sheet (T : Subgroup (rationalPoints G.G)) (u : rationalPoints G.G) :
    Set (LeftQuotient T) :=
  Set.range fun x => leftQuotientMap T (C.proj x * u)

/-- With normal full image this counts double classes, using inversion. -/
def doubleCount (T : Subgroup (rationalPoints G.G)) : ℕ :=
  Nat.card (LeftQuotient (T ⊔ C.fullImage))

end CentralCoverChart

/-- MW III.3.1, the multiplicity and character on each clopen piece of `T \ G`. -/
def CoverFibersLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G S : SourceSpace F}
    (C : CentralCoverChart G S) (U : Finset (rationalPoints G.G)), C.Representatives U →
    C.fullImage.Normal → ∀ T : Subgroup (rationalPoints G.G), C.Z ≤ T →
    0 < C.doubleCount T ∧
    (∀ u, IsClopen (C.sheet T u)) ∧
    (∀ u g, leftQuotientMap T g ∈ C.sheet T u ↔
      leftQuotientMap (T ⊔ C.fullImage) u = leftQuotientMap (T ⊔ C.fullImage) g) ∧
    (∀ g, (C.doubleCount T : ℂ) *
      (∑ u ∈ U, if leftQuotientMap T g ∈ C.sheet T u then (G.D.ω u : ℂ) else 0) =
      (U.card : ℂ) * (if T ≤ G.D.ω.ker then (G.D.ω g : ℂ) else 0))

#check Langlands.Stabilization.Local.Weighted.CoverFibersLaws

end Langlands.Stabilization.Local.Weighted
