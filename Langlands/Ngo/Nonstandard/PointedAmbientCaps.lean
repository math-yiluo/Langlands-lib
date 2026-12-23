import Langlands.Ngo.Nonstandard.PointedCapGeometry
import Langlands.Ngo.Nonstandard.CapProduct
import Langlands.Ngo.Support.RetractCapLift
import Langlands.Ngo.Support.SplitLength

/-! # Cap lifts for the pointed stable summand -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

universe u v w z
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U B Y : Scheme.{u}}

/-- In every degree the chosen support projector splits into a finite
sum of simples, each with the exact closed support. -/
theorem IsSupportSummand.exactSupportSum [TopologicalSpace.NoetherianSpace X]
    {h : HasMiddleCut ℓ X 0} {A C : Db ℓ X} {Z : Set X} {F : ℤ → Heart ℓ X}
    {s : ∀ n, Retract (F n) ((perverseCohomology ℓ X h n).obj C)}
    (hs : IsSupportSummand h C Z F s) (split : SplitLengthStatement.{u+2,u+1})
    (len : LengthInduction (Heart ℓ X)) (degrees : SplitPerverseDegrees ℓ h A)
    (c : Retract C A) (n : ℤ) : ExactSupportSum ℓ Z (F n) := by
  let : Abelian (Heart ℓ X) := (middleTStructure ℓ X h).abelianHeartFullSubcategory
  obtain ⟨I, _, T, t, part, simple, _⟩ := split _ len _ (degrees n) _
    ((s n).trans (c.map (perverseCohomology ℓ X h n))).i inferInstance
  refine ⟨I, inferInstance, T, t, part, fun i => ⟨simple i, ?_⟩⟩
  let : Simple (T i) := simple i
  exact (hs n).of_mono (t i).i

/-- Forget the commutation identity once it has been used to descend
freeness to the character summand. -/
theorem HasEquivariantCaps.ambient {Γ : Type v} {A : Db ℓ X} {φ : Γ → End A} {x : X}
    {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    (caps : HasEquivariantCaps ℓ φ x V) : AmbientCapLift ℓ A x V := by
  intro v
  obtain ⟨T, ht, g, y, hy, θ, f, hg, act, _⟩ := caps v
  exact ⟨T, ht, g, y, hy, θ, f, hg, act⟩

/-- At generic points of the supports meeting the chart, require a product
comparison and equivariant local caps on the ambient stalk. Specialization
only needs to be checked for actions induced by the two retract maps. -/
def HasAmbientPointedCaps [TopologicalSpace.NoetherianSpace X]
    (h : HasMiddleCut ℓ X 0) {Γ : Type v} {A C : Db ℓ X} (φ : Γ → End A)
    (c : Retract C A) (d : ℕ) (p : B ⟶ Y) (Δ : GeometricDeltaFunction Y)
    (r : X ⟶ B) (j : U ⟶ X) : Prop :=
  let P := fun n => (perverseCohomology ℓ X h n).obj C
  ∀ x z δ, SupportParameters h C p Δ r j x z δ → (∀ i, IsGenericPoint (x i) i.val) →
    ∃ (V : meetingSupports h C j → Type (u+1))
      (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module (PadicAlgCl ℓ) (V i))
      (_ : ∀ i, Module.Finite (PadicAlgCl ℓ) (V i)),
      let E := fun i => ExteriorAlgebra (PadicAlgCl ℓ) (V i)
      let H := fun i => stalkTotal ℓ A (x i)
      let T := fun i => stalkTotal ℓ C (x i)
      ∃ (_ : ∀ i, Module (E i) (H i)) (_ : ∀ i, IsScalarTower (PadicAlgCl ℓ) (E i) (H i)),
        (∀ i, Module.finrank (PadicAlgCl ℓ) (V i) = 2 * (d - δ i)) ∧
        (∀ i, IsCapProduct ℓ A (x i) (V i)) ∧
        (∀ i, HasEquivariantCaps ℓ φ (x i) (V i)) ∧
        ∀ [∀ i, Module (E i) (T i)] [∀ i, IsScalarTower (PadicAlgCl ℓ) (E i) (T i)],
          (∀ i (a : E i) (y : T i), stalkTotalMap ℓ (x i) c.i (a • y) =
            a • stalkTotalMap ℓ (x i) c.i y) →
          (∀ i (a : E i) (y : H i), stalkTotalMap ℓ (x i) c.r (a • y) =
            a • stalkTotalMap ℓ (x i) c.r y) →
          ∀ (F : allSupports h C → ℤ → Heart ℓ X) (s : ∀ t n, Retract (F t n) (P n)),
            (∀ t, IsSupportSummand h C t.val (F t) (s t)) →
            PointedCapTransport.{u,w,z} h C j x z F s V

variable {K : Type u} [Field K] [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {S : Over (Spec (.of K))} [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
    [IsSeparated S.hom] [TopologicalSpace.NoetherianSpace S.left]
    {Γ : Type v} [CommGroup Γ] {A C : Db ℓ S.left} {φ : Γ → End A} {c : Retract C A}
    {h : HasMiddleCut ℓ S.left 0} {d : ℕ} {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y}
    {r : S.left ⟶ B} {j : U ⟶ S.left}

/-- Descend to the stable retract before choosing the perverse coordinates.
Each induced action works for all exact support sums simultaneously. -/
theorem HasAmbientPointedCaps.pointed (data : HasAmbientPointedCaps.{u,v,w,z} h φ c d p Δ r j)
    (prod : StalkProductActionStatement.{u}) (lift : RetractCapLiftStatement.{u,u})
    (split : SplitLengthStatement.{u+2,u+1}) (hK : IsFiniteOrGeometric K)
    (degrees : SplitPerverseDegrees ℓ h A) (free : FreeCharacterStalks ℓ S 1 φ c) :
    HasPointedCaps.{u,w,z} h C d p Δ r j := by
  intro x dim δ par gen F s hs
  let P := fun n => (perverseCohomology ℓ S.left h n).obj C
  obtain ⟨V, add, mod, fin, act, tower, rank, product, caps, transport⟩ := data x dim δ par gen
  have hne : ringChar K ≠ ℓ := Fact.out
  have len := finiteLength K hK ℓ hne S.left S.hom
  have actions := fun i => (lift K hK ℓ hne S.left S.hom A C c (x i) (V i)
    (caps i).ambient ((product i).stable prod (caps i) free)).2
  choose m hm using actions
  let towers := fun i => (hm i).1
  refine ⟨V, add, mod, fin, m, towers, fun i => (hm i).2.1, rank, ?_, ?_⟩
  · intro i
    exact (hm i).2.2.2.2 _ Subtype.val P F Subtype.val_injective
      (fun t => (hs t).exactSupportSum split len degrees c)
  · exact transport (fun i => (hm i).2.2.1) (fun i => (hm i).2.2.2.1) F s hs

end Langlands.Ngo.Nonstandard
