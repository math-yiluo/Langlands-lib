import Langlands.Stabilization.Local.Weighted.Stable

/-! # The identity Levi datum in Arthur's equations for stable weighted integrals -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Endoscopy.Data Endoscopy.Parameter
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

/-- Keep the centralizer models, tori and transport, and set all weights to one. -/
def LocalSystemB.unit (B : LocalSystemB X) : LocalSystemB X :=
  { B with
    value := fun _ _ => 1
    system := by
      constructor
      · intro s
        exact ⟨⟨fun _ _ => ⟨zero_lt_one, rfl⟩, fun _ _ _ _ => rfl,
          fun _ _ => Or.inl fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
      · exact fun _ _ _ _ _ _ _ _ => rfl }

/-- Another choice of representatives, auxiliary targets and smaller stable
rows for the proper elliptic parameters of the identity Levi datum. -/
structure ArthurStableData (S : StableInputs t L) where
  K : Type
  [finite : Fintype K]
  rep : K → parameterCenter S.D
  elliptic : ∀ j, (S.E.attached (rep j)).IsElliptic
  proper : ∀ j, S.E.placement.identify (rep j).val ∉ parameterCenter S.E.G
  covers : ∀ z, (S.E.attached z).IsElliptic →
    S.E.placement.identify z.val ∉ parameterCenter S.E.G →
    ∃! j, S.E.placement.identify (z.val * (rep j).val⁻¹) ∈ parameterCenter S.E.G
  target : ∀ j, MatchedTarget X (S.E.attached (rep j))
  smaller : ∀ j, SmallerTarget (target j).Y t.dimSC
  lower : ∀ j, stableSourceGeom M S.levi →ₗ[ℂ] Dist (target j).Y.tests
  invariant : InvariantInputs L

attribute [instance] ArthurStableData.finite

namespace ArthurStableData

variable {S : StableInputs t L} (A : ArthurStableData S)

def index (j : A.K) : ℕ := Coefficient.barredCentreOrder (S.E.attached (A.rep j))

def sameParameter (i : S.E.K) (j : A.K) : Prop :=
  S.E.placement.identify ((S.E.rep i).val * (A.rep j).val⁻¹) ∈ parameterCenter S.E.G

def properSum (δ : stableSourceGeom M S.levi) (f : X.tests.Q) : ℂ :=
  ∑ j, (A.index j : ℂ)⁻¹ * A.lower j δ ((A.target j).transfer f)

/-- Arthur (6.2) and (6.3) on `H` in the quasi-split identity case. -/
def Equations (H : Submodule ℂ (Dist M.tests))
    (I E : Dist M.tests →ₗ[ℂ] Dist X.tests) : Prop :=
  ∀ δ : stableSourceGeom M S.levi, δ.val ∈ H → ∀ f : X.tests.Q,
    I δ.val f = A.properSum δ f + E δ.val f ∧ I δ.val f = A.invariant.integral δ.val f

/-- Equivalence of attached data and compatible transport of the smaller
stable distributions on the given inputs. -/
def Matched (B : LocalSystemB X) (H : Submodule ℂ (Dist M.tests)) : Prop :=
  ∀ i j, A.sameParameter i j →
    (∃ x, (S.E.entry i).datum.IsEquivalence (S.E.attached (A.rep j)) x) ∧
    ∃ u : (S.E.target i).Y.tests.Q ≃ₗ[ℂ] (A.target j).Y.tests.Q,
      (∀ f, u ((S.E.target i).transfer f) = (A.target j).transfer f) ∧
      ∀ δ : stableSourceGeom M S.levi, δ.val ∈ H → ∀ f,
        A.lower j δ (u f) = S.lower B.unit i δ f

/-- Compatibility of the terms subtracted in the two invariant recursions.
Levis are compared by their images in the ambient group. -/
def ProperLevis (B : LocalSystemB X) (H : Submodule ℂ (Dist M.tests)) : Prop :=
  let U := S.invariant B.unit
  ∀ l k, Set.range (U.levis l).upper.L.chart.j = Set.range (A.invariant.levis k).upper.L.chart.j →
    ∀ δ : stableSourceGeom M S.levi, δ.val ∈ H → ∀ f : X.tests.Test,
      U.lower l ⟨δ.val, δ.property.1⟩ (U.φ l f) =
        A.invariant.lower k ⟨δ.val, δ.property.1⟩ (A.invariant.φ k f)

/-- The presentation using the same proper data and invariant input. -/
def common (S : StableInputs t L) (B : LocalSystemB X) : ArthurStableData S where
  K := S.E.K
  rep := S.E.rep
  elliptic := S.E.elliptic
  proper i := S.E.nonidentity rfl i
  covers z hz hp := S.E.covers z hz (fun _ => hp)
  target := S.E.target
  smaller := S.smaller
  lower := S.lower B.unit
  invariant := S.invariant B.unit

end ArthurStableData
end Langlands.Stabilization.Local.Weighted
