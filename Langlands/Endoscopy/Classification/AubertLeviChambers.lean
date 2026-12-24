import Langlands.Endoscopy.Classification.AubertNormChambers
import Langlands.Endoscopy.Classification.LocalPrincipalMotion

/-! # Chamber images and central rays in rational Levi coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer
open scoped PointInstances
universe u g r m n v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G H M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine M.X.left]
    {α : G ≅ G} {β : M ≅ M}
    {U : LocalGroup.{g}} {V : LocalGroup.{r}} {θ : MulAut U.X}
    {I : LocalGroup.{m}} {τ : MulAut I.X}
    {D : Descent U θ I τ} {L : LeviCoordinates α β}
    {e : OrbitModel U θ α} {i : OrbitModel I τ β}

/-- View the rational points of a geometric set in the local group model. -/
def OrbitModel.chamber (i : OrbitModel I τ β) (X : Set (rationalPoints (geometricGroup M))) :
    Set I.X := i.e ⁻¹' LeviCoordinates.rationalPart X

theorem LeviModel.image_chamber (h : LeviModel L D e i)
    (X : Set (rationalPoints (geometricGroup M))) :
    D.chart.i '' i.chamber X = e.e ⁻¹' (L.chart.j '' LeviCoordinates.rationalPart X) := by
  have he (x : I.X) : e.e (D.chart.i x) = L.chart.j (i.e x) := by
    rw [← D.inclusion, h.point]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨i.e y,hy,(he y).symm⟩
  · rintro ⟨y,hy,heq⟩
    obtain ⟨z,rfl⟩ := i.e.surjective y
    exact ⟨z,hy,e.e.injective ((he z).trans heq)⟩

variable [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom] [LocallyOfFiniteType M.X.hom]
    {N : NormData α (Iso.refl H)}

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
/-- The same Levi models can be used for the incidence test and the
motion of measured representatives. -/
theorem PinnedChambers.ofModels {Idx : Type v} {K : Idx → GroupScheme (Spec (CommRingCat.of F))}
    [∀ b, IsAffine (K b).X.left] [∀ b, LocallyOfFiniteType (K b).X.hom]
    {J : Idx → LocalGroup.{n}} {f : OrbitModel V 1 (Iso.refl H)}
    {Q : ∀ b, LeviCoordinates (Iso.refl H) (Iso.refl (K b))}
    {D' : ∀ b, Descent V 1 (J b) 1} {j : ∀ b, OrbitModel (J b) 1 (Iso.refl (K b))}
    {X : Set (rationalPoints (geometricGroup M))}
    {Y : ∀ b, Set (rationalPoints (geometricGroup (K b)))}
    (hi : LeviModel L D e i) (hj : ∀ b, LeviModel (Q b) (D' b) f (j b))
    (hx : L.GeometricChamber X) (hy : ∀ b, (Q b).GeometricChamber (Y b))
    (unique : ∀ b c y, (Q b).enters (Y b) y → (Q c).enters (Y c) y → b = c)
    (compare : NormChambers N (L.enters X) (fun b => (Q b).enters (Y b))) :
    PinnedChambers N e f (D.chart.i '' i.chamber X)
      (fun b => (D' b).chart.i '' (j b).chamber (Y b)) := by
  rw [hi.image_chamber, funext (fun b => (hj b).image_chamber (Y b))]
  exact .ofLevis L Q X Y hx hy unique compare

theorem CentralRay.ofNormLine [CharZero F] [IsAffineHom M.X.hom]
    {K : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine K.X.left] [LocallyOfFiniteType K.X.hom] [IsAffineHom K.X.hom]
    {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {J : LocalGroup.{n}} {D' : Descent V 1 J 1} {Q : LeviCoordinates (Iso.refl H) (Iso.refl K)}
    {j : OrbitModel J 1 (Iso.refl K)}
    [SecondCountableTopology U.X] [SecondCountableTopology V.X]
    [SecondCountableTopology I.X] [SecondCountableTopology J.X]
    {C : OrbitChart (Rational.group P.dg) U (rationalPoints.mapEquiv α) θ}
    {B : OrbitChart (Rational.group S.dg) V 1 1}
    {R : Rational.MatchingData N P S} {A : CentralParameter F}
    {X : Set (rationalPoints (geometricGroup M))} {Y : Set (rationalPoints (geometricGroup K))}
    {z : Fˣ →ₜ* Subgroup.center I.X} {w : Fˣ →ₜ* Subgroup.center J.X}
    (motion : MeasuredMotionStatement.{u,g,r,m,n}) (t : Fˣ) (k : ℕ)
    (full : FullMeasures P) (torus : S.TorusMeasures)
    (hi : LeviModel L D C.sourceModel i) (hj : LeviModel Q D' B.targetModel j)
    (hx : L.GeometricChamber X) (hy : Q.GeometricChamber Y)
    (hz : ∀ a, i.e (z a).val ∈ (center M).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
    (hw : ∀ a, j.e (w a).val ∈ (center K).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))))
    (hline : NormLine N E L Q X Y (fun a => i.e (z a).val) (fun a => j.e (w a).val) (t ^ k))
    (hfactor : A.OnChambers R C B D D' (i.chamber X) (j.chamber Y) z w) :
    CentralRay R C B D D' (i.chamber X) (j.chamber Y) (z t) (w t) (A.value t) k :=
  ⟨z,w,A,t,rfl,rfl,rfl,
    motion R L Q C B D D' i j X Y z w (t ^ k) full torus hi hj hx hy hz hw hline, hfactor⟩

end Langlands.Endoscopy.Classification.PrincipalCuts
