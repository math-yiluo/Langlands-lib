import Langlands.Endoscopy.Weighted.DiagramWeylLang

/-! # Matching the two Frobenius corrections on reference tori -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

section
variable {G H C T U Γ : Type*} [Group G] [Group H] [Group C] [Group T] [Group U]

/-- Actions on the reference torus induced by the normalizer in the
cover of the pinned fixed group. -/
def diagramFixedWeyl (R : Subgroup C) (v : C →* G) (i : T →* G) : Set (MulAut T) :=
  {w | ∃ n : C, R.map (MulAut.conj n).toMonoidHom = R ∧
    ∀ x, i (w x) = MulAut.conj (v n) (i x)}

/-- The Frobenius action on the geometric quotient differs from the
reference action by a fixed-group Weyl element. The endoscopic Weyl
actions also lift to this same group. -/
structure DiagramWeylComparison [SMul Γ T] [SMul Γ U] (σ : Γ)
    (R : Subgroup C) (v : C →* G) (i : T →* G) (j : U →* H) (q : T →* U) : Prop where
  torus : R.map v ≤ i.range
  frobenius : ∃ w ∈ diagramFixedWeyl R v i, ∀ x, σ • q x = q (w (σ • x))
  lift : ∀ y : H, j.range.map (MulAut.conj y).toMonoidHom = j.range →
    ∃ w ∈ diagramFixedWeyl R v i, ∀ x, MulAut.conj y (j (q x)) = j (q (w x))

end

/-- Realize the difference of the two Weyl actions by an unramified
integral conjugator in the source of the map `v`. -/
def DiagramWeylCorrectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H C : GroupScheme (Spec (CommRingCat.of F))}, IsConnectedReductive C →
    ∀ (L : IntegralModel ↥𝒪[F] F C), IsReductive L.group →
    ∀ {R T U : CommGroupScheme (Spec (CommRingCat.of F))} (r : R.toGrp ⟶ C)
      (v : C ⟶ G) (t : T.toGrp ⟶ G) (u : U.toGrp ⟶ H),
    IsMaximalTorus r → IsMaximalTorus t →
    ∀ P : IntegralModel ↥𝒪[F] F R.toGrp, IsIntersectedModel r P L →
    let A := CommAlgCat.of F (SeparableClosure F)
    let σ := diagramFrobenius F
    let J := (affinePointsTarget R.toGrp r A).range
    let f := C.affinePointsTarget v A
    let i := affinePointsTarget T.toGrp t A
    let j := affinePointsTarget U.toGrp u A
    ∀ q : affinePoints T.toGrp A →* affinePoints U.toGrp A,
    DiagramWeylComparison σ J f i j q → ∀ h : H.affinePoints A,
    j.range.map (MulAut.conj ((σ • h) * h⁻¹)).toMonoidHom = j.range →
      ∃ a ∈ unramifiedUnit L,
        let g := f a
        let n := g * (σ • g)⁻¹
        i.range.map (MulAut.conj n).toMonoidHom = i.range ∧
        ∀ x y, i y = MulAut.conj n (i (σ • x)) →
          σ • j (q x) = MulAut.conj ((σ • h) * h⁻¹) (j (q y))

end Langlands.Endoscopy.Weighted
