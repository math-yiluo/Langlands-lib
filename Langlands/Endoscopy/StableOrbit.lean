import Langlands.Endoscopy.TwistedConjugacy

/-! # Rational classes in a geometric orbit with a fixed base point

For a compatible left action the cocycle attached to `g • x` is `g⁻¹ * (σ • g)`.
The ambient cohomology convention is that of `TwistedConjugacy`.
-/

namespace Langlands.Endoscopy.StableOrbit

open TwistedConjugacy

universe u v w

/-- Classes in nonabelian cohomology with a locally constant representative.
In the Galois application the geometric points have the discrete topology. -/
abbrev LocallyConstantH1 (Γ : Type u) (G : Type v) [Group Γ] [TopologicalSpace Γ]
    [Group G] [MulDistribMulAction Γ G] :=
  {c : H1 Γ G // ∃ z : Cocycle Γ G, IsLocallyConstant z.val ∧ Quotient.mk _ z = c}

variable {Γ : Type u} (G : Type v) {X : Type w} [Group Γ] [Group G]
  [MulAction Γ X] [MulAction G X] (x : MulAction.fixedPoints Γ X)

/-- The stabilizer of the fixed base point for the geometric group action. -/
def isotropy : Subgroup G := MulAction.stabilizer G x.val

variable [MulDistribMulAction Γ G] [SMulDistribClass Γ G X]

instance isotropyAction : MulDistribMulAction Γ (isotropy G x) where
  smul σ c := ⟨σ • c.val, by
    change (σ • c.val) • x.val = x.val
    have h := congrArg (fun y : X => σ • y) (show c.val • x.val = x.val from c.property)
    simpa only [smul_distrib_smul, x.property σ] using h⟩
  one_smul c := Subtype.ext (one_smul Γ c.val)
  mul_smul σ τ c := Subtype.ext (mul_smul σ τ c.val)
  smul_one σ := Subtype.ext (show σ • (1 : G) = 1 from smul_one σ)
  smul_mul σ c d := Subtype.ext (smul_mul' σ c.val d.val)

/-- Inclusion of the stabilizer on cocycles. -/
def includeCocycle (z : Cocycle Γ (isotropy G x)) : Cocycle Γ G :=
  ⟨fun σ => (z.val σ).val, fun σ τ => congrArg Subtype.val (z.property σ τ)⟩

/-- Inclusion of the stabilizer on cohomology. -/
def includeH1 : H1 Γ (isotropy G x) → H1 Γ G :=
  Quotient.lift (fun z => Quotient.mk _ (includeCocycle G x z)) (by
    rintro z t ⟨a, ha⟩
    exact Quotient.sound ⟨a.val, fun σ => congrArg Subtype.val (ha σ)⟩)

/-- The fibre over the neutral ambient class on locally constant classes. -/
abbrev Kernel [TopologicalSpace Γ] :=
  {c : LocallyConstantH1 Γ (isotropy G x) // includeH1 G x c.val = neutral Γ G}

/-- Rational points of the geometric orbit. -/
abbrev RationalPoint := ↥(MulAction.orbit G x.val ∩ MulAction.fixedPoints Γ X)

/-- Rational orbits among these points. -/
abbrev RationalClasses := Quotient (Setoid.comap (fun y : RationalPoint G x => y.val)
  (MulAction.orbitRel (fixedGroup Γ G) X))

/-- Elements of the geometric group transporting the base to a rational point. -/
abbrev Transporter := {g : G // g • x.val ∈ MulAction.fixedPoints Γ X}

def rationalClass (g : Transporter G x) : RationalClasses G x :=
  Quotient.mk _ ⟨g.val • x.val, ⟨g.val, rfl⟩, g.property⟩

/-- Stabilizer-valued cocycle of a transporter for the left action. -/
def transporterCocycle (g : Transporter G x) : Cocycle Γ (isotropy G x) := by
  refine ⟨fun σ => ⟨g.val⁻¹ * (σ • g.val), ?_⟩, ?_⟩
  · change (g.val⁻¹ * (σ • g.val)) • x.val = x.val
    have h := g.property σ
    rw [smul_distrib_smul, x.property σ] at h
    rw [mul_smul, h, inv_smul_smul]
  · intro σ τ
    apply Subtype.ext
    change g.val⁻¹ * ((σ * τ) • g.val) =
      g.val⁻¹ * (σ • g.val) * σ • (g.val⁻¹ * (τ • g.val))
    rw [mul_smul, smul_mul', smul_inv']
    group

/-- The pointed parametrization in terms of every choice of transporter. -/
def ParametrizationStatement : Prop :=
  ∀ (Γ : Type u) (G : Type v) (X : Type w) [Group Γ] [TopologicalSpace Γ] [Group G]
    [MulDistribMulAction Γ G] [MulAction Γ X] [MulAction G X] [SMulDistribClass Γ G X]
    (x : MulAction.fixedPoints Γ X),
    (∀ g : G, IsLocallyConstant (fun σ : Γ => σ • g)) →
    ∃ e : RationalClasses G x ≃ Kernel G x,
      ∀ g : Transporter G x, (e (rationalClass G x g)).val.val =
        Quotient.mk _ (transporterCocycle G x g)

end Langlands.Endoscopy.StableOrbit
