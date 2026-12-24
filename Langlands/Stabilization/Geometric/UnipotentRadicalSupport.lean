import Langlands.Stabilization.Geometric.UnipotentInductionRow

/-! # Rational support from an open set of radical parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

open Descent

section

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}

/-- Apply a rational homomorphism on the coefficient points at each place and
identify the target with its chosen local component. -/
def GlobalKGroup.coefficientImage (G : GlobalKGroup F) (V : Finset (Place F))
    (i : G.Index) {U : GroupScheme (Spec (CommRingCat.of F))} (j : U ⟶ (G.component i).G)
    (z : ∀ v : V, U.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :
    G.ComponentPoints V (G.indices V i) := fun v =>
  rationalPoints.map ((G.localization v.val).component i).iso.hom
    ((GaloisPointComparison.baseChangeCoeffEquiv F (AtPlace F v.val) (G.component i).G).symm
      (U.affinePointsTarget j (CommAlgCat.of F (AtPlace F v.val)) (z v)))

/-- For some rational parabolic with the indicated Levi, the parameters in the
product of the radical groups giving a point of `c` have nonempty interior. -/
def GlobalLeviEmbedding.HasOpenRadicalIntersection (m : GlobalLeviEmbedding M G)
    (V : Finset (Place F)) (i : M.Index) (x : (M.component i).points) (c : Set (G.Points V)) : Prop :=
  ∃ (P U : GroupScheme (Spec (CommRingCat.of F))) (p : P ⟶ (G.component (m.index i)).G)
    (l : (M.component i).G ⟶ P) (j : U ⟶ P),
    IsParabolicSubgroup p ∧ IsRationalLeviSubgroup l ∧ l ≫ p = m.map i ∧
    LeviSubgroup.IsGeometricUnipotentRadical j ∧
    letI (v : ↥V) : TopologicalSpace (U.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :=
      U.affinePointsTopologicalSpace (CommAlgCat.of F (AtPlace F v.val))
    (interior {z : ∀ v : V, U.affinePoints (CommAlgCat.of F (AtPlace F v.val)) |
      (⟨G.indices V (m.index i), G.rationalAt V (m.index i) (rationalPoints.map (m.map i) x) *
        G.coefficientImage V (m.index i) (j ≫ p) z⟩ : G.Points V) ∈ c}).Nonempty

end

/-- An open radical intersection yields a rational unipotent representative.
For induction supported on such orbital classes this gives elliptic support,
and under semisimple support the unique measured constant-term matrix. -/
def UnipotentRadicalSupportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F],
    (∀ {M G : GlobalKGroup F} (m : GlobalLeviEmbedding M G) (V : Finset (Place F))
      (i : M.Index) (x : (M.component i).points), (M.component i).Unipotent x →
      ∀ c, m.HasOpenRadicalIntersection V i x c →
        ∃ g : (G.component (m.index i)).points, (G.component (m.index i)).Unipotent g ∧
          (⟨G.indices V (m.index i), G.rationalAt V (m.index i) g⟩ : G.Points V) ∈ c) ∧
    ∀ {A : CoefficientCase.{u,v,w,r} F}
      (K : ∀ i, Levels (A.G.component i).G), (∀ i, HyperspecialOutside A.V (K i)) →
      ∀ (I : LeviInduction A) {H : Type t} (Q : I.M.D.UnipotentLifts H),
      (∀ y e, e ∈ A.D.Γunip → I.resΓ e (I.M.D.orbital (Q.rep y).orbitalClass) ≠ 0 →
        ∃ c, A.D.orbital c = e ∧ I.embedding.HasOpenRadicalIntersection A.V
          (Q.rep y).i ((Q.rep y).s⁻¹ * (Q.rep y).x) c.val) →
      (∀ y e, e ∈ A.D.Γunip → I.resΓ e (I.M.D.orbital (Q.rep y).orbitalClass) ≠ 0 →
        e ∈ A.D.Γell) ∧
      (I.SemisimpleSupport → ∀ {B : Type t} [Fintype B] (P : A.D.UnipotentLifts B)
        (E : B ≃ ↥(A.G.rationalUnipotentLabels A.V)),
        (∀ x, (E x).val = (P.rep x).unipotentFactorClass) →
        let a : H → B → ℂ := fun y x => (Q.ratio y : ℂ) *
          I.resΓ (A.D.orbital (P.rep x).orbitalClass) (I.M.D.orbital (Q.rep y).orbitalClass) /
            (P.ratio x : ℂ)
        ∀ b : H → B → ℂ, (∀ f g, I.constantTerm f g → ∀ y,
          (∑ x, b y x * OrbitalLift.value (P.measure x) f) =
            OrbitalLift.value (Q.measure y) g) ↔ b = a)

end Langlands.Stabilization.Geometric
