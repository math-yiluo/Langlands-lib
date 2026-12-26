import Langlands.Stabilization.Descent.StableParameters

/-! # Ellipticity of the endoscopic image of a stable parameter -/

noncomputable section

namespace Langlands.Stabilization.Descent.StableParameters

open Field

/-- Rational cocharacters of the connected fixed torus in VII.1.1.
The fixed space of each reflection is the kernel of its restricted root. -/
structure Cocharacters {k : Type} [Field k] (C : Coordinates k) where
  Y : Type
  [add : AddCommGroup Y]
  [module : Module ℚ Y]
  [finite : FiniteDimensional ℚ Y]
  weyl : C.W →* (Y ≃ₗ[ℚ] Y)
  gal : absoluteGaloisGroup k →* (Y ≃ₗ[ℚ] Y)
  compatible : ∀ σ w z, gal σ (weyl w z) = weyl (C.gal σ w) (gal σ z)
  root : C.Root → Y →ₗ[ℚ] ℚ
  reflection : ∀ α z, weyl (C.reflection α) z = z ↔ root α z = 0
  generated : Subgroup.closure (Set.range C.reflection) = ⊤

attribute [instance] Cocharacters.add Cocharacters.module Cocharacters.finite

namespace Cocharacters

variable {k : Type} [Field k] {C B : Coordinates k} (L : Cocharacters C)

/-- Cocharacters of the connected fixed centre of the ambient group. -/
def ambient : Set L.Y :=
  {z | (∀ w, L.weyl w z = z) ∧ ∀ σ, L.gal σ z = z}

/-- Cocharacters of the connected Galois fixed centre of the group of the pair. -/
def fixedCentre (p : Pair C) : Set L.Y :=
  {z | (∀ w ∈ C.central p.mu, L.weyl w z = z) ∧ ∀ σ, L.weyl (p.omega σ) (L.gal σ z) = z}

/-- VII.1.1 on the quotient by Weyl conjugation and centralizer corrections. -/
def Elliptic (x : Stab C) : Prop :=
  ∀ p : Pair C, p.classOf = x → L.fixedCentre p = L.ambient

/-- The rational isomorphism from the original fixed torus to the endoscopic
one. The final equality is ellipticity of the datum in these coordinates. -/
structure Comparison (M : Cocharacters B) (f : Change C B) where
  project : M.Y ≃ₗ[ℚ] L.Y
  weyl : ∀ w z, project (M.weyl (f.weyl w) z) = L.weyl w (project z)
  galois : ∀ σ z, project (M.weyl (f.shift σ) (M.gal σ z)) = L.gal σ (project z)
  elliptic : project '' M.ambient = L.ambient

end Cocharacters

/-- Root descriptions, invariance under choice of representative, and the
ellipticity implication of VII.1.7 (2). -/
def ParameterEllipticityStatement : Prop :=
  ∀ (k : Type) [Field k] (C : Coordinates k) (L : Cocharacters C),
    (∀ z, z ∈ L.ambient ↔ (∀ α, L.root α z = 0) ∧ ∀ σ, L.gal σ z = z) ∧
    (∀ (p : Pair C) t e, C.present t e = p.mu → ∀ z, z ∈ L.fixedCentre p ↔
      (∀ α, ((¬ C.typeThree α ∧ C.norm α t = 1) ∨ (C.typeThree α ∧ C.norm α t = -1)) →
        L.root α z = 0) ∧ ∀ σ, L.weyl (p.omega σ) (L.gal σ z) = z) ∧
    (∀ p : Pair C, L.Elliptic p.classOf ↔ L.fixedCentre p = L.ambient) ∧
    ∀ (B : Coordinates k) (M : Cocharacters B) (f : Change C B), f.IsEndoscopic →
      L.Comparison M f → ∀ x, L.Elliptic x → M.Elliptic (f.onStab x)

end Langlands.Stabilization.Descent.StableParameters
