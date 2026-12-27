import Langlands.Endoscopy.MW.MatrixCentre

/-! # Endoscopic conjugation in pinned and matrix coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality Parameter SemidirectProduct

attribute [local instance] geometricAffine

namespace MatrixChart
variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d : GaloisPinningData F (AlgebraicClosure F) G} {W : Type} [Group W] [TopologicalSpace W]
  {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} {θ : G ≅ G}
  (C : MatrixChart d ρ θ)

/-- The matrix and Weil coordinates of an L-group element. -/
def entry (x : LGroup d ρ.toMonoidHom) : ComplexGL C.L.n × W :=
  (C.R.rationalMatrix x.left * C.σ x.right, x.right)

/-- Matrix of the twisted dual element with left coefficient `s`. -/
def twistedEntry (s : DualPoints d) : ComplexGL C.L.n := C.R.rationalMatrix s * C.L.twist

/-- The pinned coordinates of the twisted element and the actual cocycle in a datum. -/
def Describes (A : MulAut (LGroup d ρ.toMonoidHom)) (a : WeilCocycles d ρ)
    (D : Data.EndoscopicDatum C.L (C.matrixCocycle a)) (z : DualPoints d × WeilCocycles d ρ) : Prop :=
  C.twistedEntry z.1 = D.s ∧ C.matrixCocycle z.2 = D.cocycle ∧
  centralClass _ _ a = centralClass _ _ z.2 ∧
  ∀ x, C.entry x ∈ D.group → inl z.1 * A x * (inl z.1)⁻¹ = shift d ρ z.2 x

end MatrixChart

/-- The matrix equation is the pinned equation on every element. A change of
representative preserves the actual datum and its equivalence witnesses. -/
def MatrixDatumStatement : Prop :=
  ∀ {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {d : GaloisPinningData F (AlgebraicClosure F) G} {W : Type} [Group W] [TopologicalSpace W]
    {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} {θ : G ≅ G}
    (C : MatrixChart d ρ θ),
    (∀ A : MulAut (LGroup d ρ.toMonoidHom), ExtendsTwist d ρ.toMonoidHom θ A →
      (∀ (s : DualPoints d) (a : WeilCocycles d ρ) (x : LGroup d ρ.toMonoidHom),
        inl s * A x * (inl s)⁻¹ = shift d ρ a x ↔
        (C.twistedEntry s, (1 : W)) * C.entry x * (C.twistedEntry s, (1 : W))⁻¹ =
          (C.matrixCocycle a x.right, (1 : W)) * C.entry x) ∧
      ∀ (a : WeilCocycles d ρ) (D : Data.EndoscopicDatum C.L (C.matrixCocycle a)),
        ∃! z, C.Describes A a D z) ∧
    ∀ a b : WeilCocycles d ρ, centralClass _ _ a = centralClass _ _ b →
      ∃ e : Data.EndoscopicDatum C.L (C.matrixCocycle a) ≃
          Data.EndoscopicDatum C.L (C.matrixCocycle b),
        (∀ D, (e D).group = D.group ∧ (e D).s = D.s ∧ (e D).cocycle = D.cocycle) ∧
        ∀ D E x, Data.EndoscopicDatum.IsEquivalence (e D) (e E) x ↔
          Data.EndoscopicDatum.IsEquivalence D E x

end Langlands.Endoscopy.MW
