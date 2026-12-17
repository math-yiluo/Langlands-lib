import Langlands.Endoscopy.Weighted.ToralOrbit
import Langlands.Endoscopy.Nonstandard.LatticeCoefficient

/-! # The two toral orbit maps and a common residue label -/

noncomputable section
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted

variable {A B D : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} {K k : Type*} [Field K] [Field k]

/-- Characterization of the map on the geometric quotient by the Levi Weyl group. -/
def MapsToralOrbits (M : LeviPair ρ) (h : ToralUnits ψ K)
    (j : ToralOrbit A M.first K ≃ ToralOrbit B M.second K) : Prop :=
  ∀ X, j (toralOrbit M.first X) = toralOrbit M.second (toralTransport ψ K h X)

/-- Characterization of the label map over the common graded coefficient field. -/
def MapsLabelOrbits (M : LeviPair ρ) (h : ToralUnits ψ k)
    (j : LabelOrbit A M.first k ≃ LabelOrbit B M.second k) : Prop :=
  ∀ l, j (labelOrbit M.first l) = labelOrbit M.second (transportLabel ψ h l)

/-- Act on a representative by an automorphism of the character lattice and an
additive change of values. -/
def changePoint (a : D.X ≃ₗ[ℤ] D.X) (s : K →ₗ[ℤ] K) (X : ToralPoint D K) :
    ToralPoint D K := s.comp (weylPoint a X)

/-- The change of values on graded coefficients may depend on the depth. -/
def changeLabel (a : D.X ≃ₗ[ℤ] D.X) (s : ℚ → k →ₗ[ℤ] k) (l : ToralLabel D k) :
    ToralLabel D k := l.map fun z => (z.1, changePoint a (s z.1) z.2)

/-- Unique orbit equivalences compatible with the pinned action, graded changes
of values, and the label relation. The label map depends only on the residue data. -/
def PairedOrbitStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) (M : LeviPair ρ)
    {K k : Type*} [Field K] [Field k] (P : GradedField K k)
    (hK : ToralUnits ψ K) (hk : ToralUnits ψ k) : Prop :=
  (∃! j, MapsToralOrbits M hK j) ∧ (∃! f, MapsLabelOrbits M hk f) ∧
  ∀ j f, MapsToralOrbits M hK j → MapsLabelOrbits M hk f →
    (∀ o z, HasOrbitLabel P o z ↔ HasOrbitLabel P (j o) (f z)) ∧
    (∀ γ (s : K →ₗ[ℤ] K) X,
      j (toralOrbit M.first (changePoint (ρ.first γ).weightEquiv s X)) =
        toralOrbit M.second (changePoint (ρ.second γ).weightEquiv s (toralTransport ψ K hK X))) ∧
    (∀ γ (s : ℚ → k →ₗ[ℤ] k) l,
      f (labelOrbit M.first (changeLabel (ρ.first γ).weightEquiv s l)) =
        labelOrbit M.second (changeLabel (ρ.second γ).weightEquiv s (transportLabel ψ hk l)))

end Langlands.Endoscopy.Weighted
