import Langlands.Endoscopy.StableOrbit

/-! # Abelian first cohomology on locally constant classes -/

namespace Langlands.Endoscopy.LocalDuality

open TwistedConjugacy StableOrbit

universe u v w

section ChangeOfCoefficients

variable {Γ : Type u} {G : Type v} {H : Type w} [Group Γ] [Group G] [Group H]
  [MulDistribMulAction Γ G] [MulDistribMulAction Γ H]
  (f : G →* H) (hf : ∀ (σ : Γ) (g : G), f (σ • g) = σ • f g)

/-- Apply an equivariant group homomorphism to a left cocycle. -/
def mapCocycle (z : Cocycle Γ G) : Cocycle Γ H :=
  ⟨fun σ => f (z.val σ), fun σ τ => by simp only [z.property, map_mul, hf]⟩

/-- Change coefficients in pointed first cohomology. -/
def mapH1 : H1 Γ G → H1 Γ H :=
  Quotient.lift (fun z => Quotient.mk _ (mapCocycle f hf z)) (by
    rintro z t ⟨a, ha⟩
    refine Quotient.sound ⟨f a, fun σ => ?_⟩
    change f (t.val σ) = (f a)⁻¹ * f (z.val σ) * σ • f a
    rw [ha, map_mul, map_mul, map_inv, hf])

variable [TopologicalSpace Γ]

/-- The class of a given locally constant representative. -/
def lcClass (z : Cocycle Γ G) (hz : IsLocallyConstant z.val) : LocallyConstantH1 Γ G :=
  ⟨Quotient.mk _ z, z, hz, rfl⟩

/-- Change coefficients in first cohomology with discrete coefficients. -/
def mapContinuousH1 (c : LocallyConstantH1 Γ G) : LocallyConstantH1 Γ H :=
  ⟨mapH1 f hf c.val, by
    obtain ⟨z, hz, h⟩ := c.property
    exact ⟨mapCocycle f hf z, hz.comp f, congrArg (mapH1 f hf) h⟩⟩

end ChangeOfCoefficients

section Abelian

variable {Γ : Type u} {G : Type v} [Group Γ] [CommGroup G] [MulDistribMulAction Γ G]

/-- Pointwise product of cocycles with commutative coefficients. -/
def mulCocycle (z t : Cocycle Γ G) : Cocycle Γ G :=
  ⟨fun σ => z.val σ * t.val σ, fun σ τ => by
    dsimp only
    rw [z.property, t.property, smul_mul']
    ac_rfl⟩

/-- Pointwise inverse of a cocycle with commutative coefficients. -/
def invCocycle (z : Cocycle Γ G) : Cocycle Γ G :=
  ⟨fun σ => (z.val σ)⁻¹, fun σ τ => by
    dsimp only
    rw [z.property, mul_inv, smul_inv']⟩

private def mulClass : H1 Γ G → H1 Γ G → H1 Γ G :=
  Quotient.lift₂ (fun z t => Quotient.mk _ (mulCocycle z t)) (by
    rintro z t z' t' ⟨a, ha⟩ ⟨b, hb⟩
    refine Quotient.sound ⟨a * b, fun σ => ?_⟩
    change z'.val σ * t'.val σ = (a * b)⁻¹ * (z.val σ * t.val σ) * σ • (a * b)
    rw [ha, hb, mul_inv, smul_mul']
    ac_rfl)

private def invClass : H1 Γ G → H1 Γ G :=
  Quotient.lift (fun z => Quotient.mk _ (invCocycle z)) (by
    rintro z t ⟨a, ha⟩
    refine Quotient.sound ⟨a⁻¹, fun σ => ?_⟩
    change (t.val σ)⁻¹ = a⁻¹⁻¹ * (z.val σ)⁻¹ * σ • a⁻¹
    rw [ha, mul_inv, mul_inv, smul_inv'])

instance h1CommGroup : CommGroup (H1 Γ G) where
  one := neutral Γ G
  mul := mulClass
  inv := invClass
  mul_assoc := by
    intro x y z
    induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    induction z using Quotient.inductionOn with | _ c =>
    exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ =>
      mul_assoc (a.val σ) (b.val σ) (c.val σ)))
  mul_comm := by
    intro x y
    induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => mul_comm (a.val σ) (b.val σ)))
  one_mul := by
    intro x
    induction x using Quotient.inductionOn with | _ a =>
    exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => one_mul (a.val σ)))
  mul_one := by
    intro x
    induction x using Quotient.inductionOn with | _ a =>
    exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => mul_one (a.val σ)))
  inv_mul_cancel := by
    intro x
    induction x using Quotient.inductionOn with | _ a =>
    exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => inv_mul_cancel (a.val σ)))

variable [TopologicalSpace Γ]

/-- Image in algebraic cohomology of the locally constant cocycles. -/
def continuousSubgroup (Γ : Type u) (G : Type v) [Group Γ] [TopologicalSpace Γ]
    [CommGroup G] [MulDistribMulAction Γ G] : Subgroup (H1 Γ G) where
  carrier := {c | ∃ z : Cocycle Γ G, IsLocallyConstant z.val ∧ Quotient.mk _ z = c}
  one_mem' := ⟨⟨1, fun σ τ => by simp⟩, IsLocallyConstant.one, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨mulCocycle z t, hz.mul ht, rfl⟩
  inv_mem' := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨invCocycle z, hz.inv, rfl⟩

instance continuousH1CommGroup : CommGroup (LocallyConstantH1 Γ G) :=
  inferInstanceAs (CommGroup (continuousSubgroup Γ G))

/-- Change of commutative coefficients is a group homomorphism. -/
def mapContinuousH1Hom {H : Type w} [CommGroup H] [MulDistribMulAction Γ H]
    (f : G →* H) (hf : ∀ (σ : Γ) (g : G), f (σ • g) = σ • f g) :
    LocallyConstantH1 Γ G →* LocallyConstantH1 Γ H where
  toFun := mapContinuousH1 f hf
  map_one' := Subtype.ext (congrArg (Quotient.mk _) (Subtype.ext (funext fun _ => map_one f)))
  map_mul' x y := by
    obtain ⟨a, _, ha⟩ := x.property
    obtain ⟨b, _, hb⟩ := y.property
    apply Subtype.ext
    change mapH1 f hf (x.val * y.val) = mapH1 f hf x.val * mapH1 f hf y.val
    rw [← ha, ← hb]
    exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => map_mul f (a.val σ) (b.val σ)))

end Abelian

end Langlands.Endoscopy.LocalDuality
