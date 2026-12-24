import Langlands.Endoscopy.Classification.LocalPrincipalNormFamily

/-! # Rational matching rows in a family of Levi chambers -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer
open scoped PointInstances
universe u g r m n v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {N : NormData α (Iso.refl H)} (M : Rational.MatchingData N P S)
    {U : LocalGroup.{g}} {V : LocalGroup.{r}} {θ : MulAut U.X}
    [SecondCountableTopology U.X] [SecondCountableTopology V.X]
    (C : OrbitChart (Rational.group P.dg) U (rationalPoints.mapEquiv α) θ)
    (B : OrbitChart (Rational.group S.dg) V 1 1)

/-- The ambient sets are the rational parts of geometric Levi chambers.
The comparison and uniqueness of the target label are imposed geometrically. -/
inductive PinnedChambers {Idx : Type v} (N : NormData α (Iso.refl H))
    (e : OrbitModel U θ α) (f : OrbitModel V 1 (Iso.refl H)) :
    Set U.X → (Idx → Set V.X) → Prop where
  | ofLevis {L : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom] {β : L ≅ L}
      {T : Idx → GroupScheme (Spec (CommRingCat.of F))}
      [∀ i, IsAffine (T i).X.left] [∀ i, LocallyOfFiniteType (T i).X.hom]
      (D : LeviCoordinates α β) (Q : ∀ i, LeviCoordinates (Iso.refl H) (Iso.refl (T i)))
      (X : Set (rationalPoints (geometricGroup L)))
      (Y : ∀ i, Set (rationalPoints (geometricGroup (T i))))
      (hX : D.GeometricChamber X) (hY : ∀ i, (Q i).GeometricChamber (Y i))
      (unique : ∀ i j q, (Q i).enters (Y i) q → (Q j).enters (Y j) q → i = j)
      (compare : NormChambers N (D.enters X) (fun i => (Q i).enters (Y i))) :
      PinnedChambers N e f (e.e ⁻¹' (D.chart.j '' LeviCoordinates.rationalPart X))
        (fun i => f.e ⁻¹' ((Q i).chart.j '' LeviCoordinates.rationalPart (Y i)))

theorem PinnedChambers.incidence (hr : NormRowsStatement.{u,g,r})
    (hi : NormIncidenceStatement.{u,g,r,v}) {Idx : Type v} {X : Set U.X} {Y : Idx → Set V.X}
    (h : PinnedChambers N C.sourceModel B.targetModel X Y) :
    ∀ R ∈ saturation (Row.push C B '' M.fixed), R.Incidence X Y := by
  cases h with
  | ofLevis D Q X Y hX hY unique compare =>
    intro R hR
    obtain ⟨δ, hover, _⟩ := hr M C B R hR
    exact hi N D Q X Y R C.sourceModel B.targetModel δ.val.val hover hX hY unique compare

variable {I : LocalGroup.{m}} {J : LocalGroup.{n}} {τ : MulAut I.X}
    (D : Descent U θ I τ) (Q : Descent V 1 J 1)

/-- Data over the base field for the `k`-th translate of a pair of Levi tests.
The character value `c` and central elements `a` and `b` specify one step. -/
def CentralRay (X : Set I.X) (Y : Set J.X) (a : Subgroup.center I.X)
    (b : Subgroup.center J.X) (c : ℂˣ) (k : ℕ) : Prop :=
  ∃ (z : Fˣ →ₜ* Subgroup.center I.X) (w : Fˣ →ₜ* Subgroup.center J.X)
    (A : CentralParameter F) (t : Fˣ), z t = a ∧ w t = b ∧ A.value t = c ∧
    MeasuredMotion D Q (saturation (Row.push C B '' M.fixed)) X Y z w (t ^ k) ∧
    A.OnChambers M C B D Q X Y z w

theorem CentralRay.deforms (hl : FactorLineStatement.{u,g,r})
    (hf : NormFamilyStatement.{u,g,r,m,n}) {X : Set I.X} {Y : Set J.X}
    {a : Subgroup.center I.X} {b : Subgroup.center J.X} {c : ℂˣ} {k : ℕ}
    (h : CentralRay M C B D Q X Y a b c k) :
    Deforms F D Q (saturation (Row.push C B '' M.fixed)) X Y (a ^ k) (b ^ k) (c ^ k) := by
  obtain ⟨z,w,A,t,rfl,rfl,rfl,hm,hA⟩ := h
  obtain ⟨χ,_,hχ,_⟩ := hl A
  have ht := hf A M C B D Q X Y z w (t ^ k) hm hA
  rw [map_pow, map_pow, ← hχ, map_pow, hχ] at ht
  exact ht

end Langlands.Endoscopy.Classification.PrincipalCuts
