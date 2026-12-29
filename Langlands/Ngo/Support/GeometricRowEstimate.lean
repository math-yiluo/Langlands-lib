import Langlands.Ngo.Support.CharacterRowEstimate
import Langlands.Ngo.Support.ChevalleyLocalGenerators
import Langlands.Ngo.Support.ClosedInduction
import Langlands.Ngo.Support.FibrationGeometry
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.LocallyProjective

/-! # Support estimates from specialization of the geometric action -/

noncomputable section

universe u v w z

open CategoryTheory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber fieldFiber)
open scoped CategoryTheory.Obj CategoryTheory.MonObj DirectSum
open Langlands.Ngo.Nonstandard Langlands.Geometry.Perverse
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme
open Langlands.AbelianScheme (HasAffineDimensionAt)

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive
attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal

set_option maxHeartbeats 1800000

/-- Comparison at a rational point through a strictly henselian local scheme
on which pullback respects the heart and the simple boundary condition. -/
def StrictCapComparison (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [IsAlgClosed K]
    [Fact (ringChar K ≠ ℓ)] (S : Over (Spec (.of K))) [TopologicalSpace.NoetherianSpace S.left]
    (r : point K ⟶ S) : Prop :=
  let x := r.left (closedPoint K)
  ∃ (R : Type u) (_ : CommRing R) (_ : IsStrictlyHenselianLocalRing R)
    (_ : TopologicalSpace.NoetherianSpace (Spec (.of R))) (y : Spec (.of R) ⟶ S.left)
    (w : (point K).left ⟶ Spec (.of R)), w ≫ y = r.left ∧ y (closedPoint R) = x ∧
    Nonempty (fiber ℓ S.left x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) y ⋙
      fiber ℓ (Spec (.of R)) (closedPoint R)) ∧
    (IsOpenImmersion y ∨ ∃ hy : PreservesHeart ℓ y, PreservesSimpleBoundary ℓ y hy) ∧
    Nonempty (fiber ℓ (Spec (.of R)) (closedPoint R) ≅
      upperStar (Profinite.padicAlgClRingObj ℓ) w ⋙ fieldFiber K ℓ)

/-- Choose the supports, points, degree one homology spaces and compatible
module structures. The specialization test concerns these same row blocks. -/
def GeometricCharacterRows (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (S : Over (Spec (.of K)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [TopologicalSpace.NoetherianSpace S.left] (P : CommGroupScheme S.left)
    (h : HasMiddleCut ℓ S.left 0) {Γ : Type v} [CommGroup Γ] (κ : Γ →* (PadicAlgCl ℓ)ˣ)
    (A C : Db ℓ S.left) (c : Retract C A) (d : ℕ) (φ : Γ → End A)
    (ρ : ∀ n, Γ →* End ((perverseCohomology ℓ S.left h n).obj A))
    (τ : Γ →* End ((ordinary ℓ S.left (2 * (d : ℤ))).obj A)) (W : Set S.left) : Prop :=
  let I := occurringSupports ℓ h C
  let J := meetingSupports ℓ h C W
  let D := fun n => (perverseCohomology ℓ S.left h n).obj C
  let ψ : Γ ⊕ Γ → End A := Sum.elim φ (fun t => End.of (supportScalar ℓ S A (κ t).val))
  ∃ (_ : Fintype I) (B : I → ℤ → Heart ℓ S.left) (r : ∀ t n, Retract (B t n) (D n))
    (s : ∀ n, (D n).obj⟦-n⟧ ⟶ C) (q : ∀ n, C ⟶ (D n).obj⟦-n⟧)
    (x : J → S.left) (n δ : J → ℕ),
    PerversePartition ℓ r ∧ PerverseSum ℓ C D s q ∧ (∀ t m, ExactSupportSum ℓ t.val (B t m)) ∧
    (∀ i : J, IsGenericPoint (x i) i.val.val ∧ topologicalKrullDim i.val.val = (n i : ℕ∞) ∧
      HasAffineDimensionAt P (x i) (δ i) ∧ HasMinimumAffineDimension P i.val.val (δ i)) ∧
    ∀ O : J → S.left.Opens, (∀ i, x i ∈ O i) →
    ∃ r₀ : J → (point K ⟶ S),
      let y := fun i => (r₀ i).left (closedPoint K)
      (∀ i, IsClosed ({y i} : Set S.left) ∧ y i ∈ i.val.val ∩ W ∧ y i ∈ O i ∧
        HasAffineDimensionAt P (y i) (δ i) ∧ SupportRowAt ℓ h C B i.val (n i) (y i)) ∧
      ∃ (e : ∀ i, stalkTotal ℓ C (y i) ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ D (y i) (-j))
        (Q : J → AbelianScheme (Spec (.of K))),
      let F := PadicAlgCl ℓ
      let V := fun i => (fiberHomology ℓ (Q i).X (d - δ i) 1 : Type (u+1))
      let E := fun i => ExteriorAlgebra F (V i)
      let H := fun i => stalkTotal ℓ A (y i)
      let T := fun i => stalkTotal ℓ C (y i)
      let R := fun i t => supportRow ℓ (B t) (y i)
      (∀ i, StalkRowCoordinates ℓ C D s q (y i) (e i)) ∧
      (∀ i, (Q i).HasRelativeDimension (d - δ i) ∧ Module.Finite F (V i) ∧
        Module.finrank F (V i) = 2 * (d - δ i)) ∧
      ∃ (_ : ∀ i, Module (E i) (H i)) (_ : ∀ i, Module (E i) (T i))
        (_ : ∀ i t m, Module (E i) (R i t m)),
        (∀ i, IsScalarTower F (E i) (H i) ∧ Module.Finite F (H i) ∧ Module.Free (E i) (H i) ∧
          IsCapProduct ℓ A (y i) (V i) ∧ HasEquivariantCaps ℓ ψ (y i) (V i)) ∧
        (∀ i, IsScalarTower F (E i) (T i) ∧ Module.Free (E i) (T i)) ∧
        (∀ i (a : E i) (v : T i), stalkTotalMap ℓ (y i) c.i (a • v) =
          a • stalkTotalMap ℓ (y i) c.i v) ∧
        (∀ i (a : E i) (v : H i), stalkTotalMap ℓ (y i) c.r (a • v) =
          a • stalkTotalMap ℓ (y i) c.r v) ∧
        (∀ i t m, IsScalarTower F (E i) (R i t m) ∧ RowLowering ℓ (B t) (y i) m (V i)) ∧
        (∀ i t, SupportCapBlock ℓ (r t) (y i) (e i) (V i)) ∧
        ((∀ i t : J, i.val < t.val → HasRowSpecialization.{u,w,z} ℓ (B t.val) (y i) (y t)
          (-(n t : ℤ)) (V i) (V t)) →
          (∀ i : J, Module.Free (E i) (R i i.val (-(n i : ℤ)))) ∧
          CharacterRowBounds ℓ S h κ A C d ρ τ W (HasAffineDimensionAt P))

/-- For a projective pure-dimensional fibration, use the geometric action
on the compact direct image to reduce the character estimates to row
specialization at closed points of minimum affine dimension. -/
def GeometricRowEstimateStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K] [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (S : Over (Spec (.of K))) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [TopologicalSpace.NoetherianSpace S.left] [IrreducibleSpace S.left]
    (P : CommGroupScheme S.left) (Y Z : Over S.left) (a : SchemeAction P.toGrp Y)
    (p : Z ⟶ P.X) (q : Z ⟶ Y) (s d : ℕ) [QuasiCompact P.X.hom] [IsSeparated P.X.hom]
    (hg : ProjectivePureFibrationGeometry P Y a d) (hp : IsPullback p.left q.left P.X.hom Y.hom),
    topologicalKrullDim S.left = (s : ℕ∞) →
    (∀ e : ℕ, e ≤ d → ∀ B : AbelianScheme (Spec (.of K)), B.HasRelativeDimension e →
      ∀ D : LineBundle B.X.left, D.IsAmple →
        ∃ t : CupTwistIso ℓ B.X, cupChernPower ℓ B.X t D e ≠ 0) →
    (∀ r : point K ⟶ S, StrictCapComparison ℓ S r) →
    let F := Over.map S.hom
    let g := relativeStructure S P.X
    let f := relativeStructure S Y
    let m := F.map (a.act p q)
    letI : SmoothOfRelativeDimension d P.X.hom := hg.2.2.2.1
    letI : Smooth P.X.hom := SmoothOfRelativeDimension.smooth d P.X.hom
    letI : LocallyOfFiniteType (F.obj P.X).hom :=
      inferInstanceAs (LocallyOfFiniteType (P.X.hom ≫ S.hom))
    letI : QuasiCompact (F.obj P.X).hom := inferInstanceAs (QuasiCompact (P.X.hom ≫ S.hom))
    letI : IsSeparated (F.obj P.X).hom := inferInstanceAs (IsSeparated (P.X.hom ≫ S.hom))
    letI : IsProper Y.hom := hg.1.isProper
    letI : IsProper p.left := MorphismProperty.of_isPullback (P := @IsProper) hp.flip hg.1.isProper
    letI : LocallyOfFiniteType (F.obj Z).hom := by
      change LocallyOfFiniteType (Z.hom ≫ S.hom)
      rw [← Over.w p]
      infer_instance
    letI : QuasiCompact (F.obj Z).hom := by
      change QuasiCompact (Z.hom ≫ S.hom)
      rw [← Over.w p]
      infer_instance
    letI : IsSeparated (F.obj Z).hom := by
      change IsSeparated (Z.hom ≫ S.hom)
      rw [← Over.w p]
      infer_instance
    letI : LocallyOfFiniteType (F.obj Y).hom :=
      inferInstanceAs (LocallyOfFiniteType (Y.hom ≫ S.hom))
    letI : QuasiCompact (F.obj Y).hom := inferInstanceAs (QuasiCompact (Y.hom ≫ S.hom))
    letI : IsSeparated (F.obj Y).hom := inferInstanceAs (IsSeparated (Y.hom ≫ S.hom))
    letI : IsProper f.left := inferInstanceAs (IsProper Y.hom)
    let A := relativeCompact ℓ f
    let U := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g
    ∃ (sq : IsPullback (F.map p) (F.map q) g f) (sa : IsPullback (F.map p) m g f)
      (b : U.obj A ⟶ U.obj A), IsGeometricAction ℓ sq sa b ∧ IsIso b ∧
    ∀ (h : HasMiddleCut ℓ S.left 0) (Γ : Type v) [CommGroup Γ] [Finite Γ]
      (κ : Γ →* (PadicAlgCl ℓ)ˣ) (φ : Γ → End A)
      (ρ : ∀ n, Γ →* End ((perverseCohomology ℓ S.left h n).obj A))
      (τ : Γ →* End ((ordinary ℓ S.left (2 * (d : ℤ))).obj A)),
      (∀ t, b ≫ U.map (φ t).asHom = U.map (φ t).asHom ≫ b) →
      (∀ n t, (perverseCohomology ℓ S.left h n).mapEnd A (φ t) = ρ n t) →
      (∀ t, (ordinary ℓ S.left (2 * (d : ℤ))).mapEnd A (φ t) = τ t) →
      SplitPerverseDegrees ℓ h A → VanishingSteps ℓ S.left h A →
      EquivariantReflection ℓ h A s d ρ → OrdinaryCeiling ℓ A d →
      ∃ (C : Db ℓ S.left) (c : Retract C A), CharacterRealization ℓ S h κ A C d ρ τ ∧
        ∀ W : Set S.left, IsOpen W → GeometricCharacterRows.{u,v,w,z} ℓ S P h κ A C c d φ ρ τ W

end Langlands.Ngo.Support
