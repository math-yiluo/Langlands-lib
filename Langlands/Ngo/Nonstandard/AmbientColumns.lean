import Langlands.Ngo.Nonstandard.ColumnIsometry
import Langlands.Ngo.Nonstandard.PointedColumns

/-! # Local columns with just the ambient Tate polarization -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor DirectSum ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal capPullMonoidal

section Pair
open IsLocalRing
variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {x y : X} {H A C : Db ℓ X}

/-- The strict local input for a nested pair is independent of the
acting group, Tate quotients and local polarization. -/
def HasStrictColumns (B : ℤ → Heart ℓ X) (x y : X) (k : ℤ) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : IsStrictlyHenselianLocalRing R)
    (_ : TopologicalSpace.NoetherianSpace (Spec (.of R))) (t : Spec (.of R))
    (g : Spec (.of R) ⟶ X), g (closedPoint R) = x ∧ g t = y ∧
    (g.residueFieldMap (closedPoint R)).hom.IsIntegral ∧
    (g.residueFieldMap t).hom.IsIntegral ∧ HasLocalColumns B k g t

variable [TopologicalSpace.NoetherianSpace X]
variable {V W : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W]

variable {B P : ℤ → Heart ℓ X} {c : Retract C A} {s : ∀ n, Retract (B n) (P n)}
    {e : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P x (-j)}
    {e' : stalkTotal ℓ C y ≃ₗ[PadicAlgCl ℓ] ⨁ j : ℤ, supportRow ℓ P y (-j)}
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    [IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ C x)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)]
    {q : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] V}
variable [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ A y)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (stalkTotal ℓ C y)]
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y m)]
    {r : (fiber ℓ X y).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] W}
    {a : ∀ i, (P i).obj⟦-i⟧ ⟶ C} {b : ∀ i, C ⟶ (P i).obj⟦-i⟧}
    {μ : H ⊗ A ⟶ A}
    {k : ℤ}

/-- Compare the local action with the ambient Tate coordinates along
any chart admitting the indicated section specialization and cap lifts. -/
theorem HasLocalColumns.ambientCaps {Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace Y]
    {o t : Y} {g : Y ⟶ X} (cols : HasLocalColumns B k g t)
    (hx : g o = x) (hy : g t = y)
    (ho : (g.residueFieldMap o).hom.IsIntegral) (ht : (g.residueFieldMap t).hom.IsIntegral)
    (lift : derivedCap.HasCapLiftsAt ℓ Y o) (sec : ∃ f, IsSectionSpecialization Y t o f)
    {ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)} {d : ℕ}
    (hω : IsAlternatingCoefficientPairing ℓ X _ ω) (hq : IsTateCoordinate ω d x q)
    (hr : IsTateCoordinate ω d y r)
    (coord : StalkRowCoordinates ℓ C P a b x e) (coord' : StalkRowCoordinates ℓ C P a b y e')
    (lifts : ∀ v, ∃ t, q t = v ∧ ∀ z, derivedCap μ x t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • z)
    (lifts' : ∀ w, ∃ t, r t = w ∧ ∀ z, derivedCap μ y t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) w • z)
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) V) (z : stalkTotal ℓ C x),
      stalkTotalMap ℓ x c.i (a • z) = a • stalkTotalMap ℓ x c.i z)
    (inc' : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) W) (z : stalkTotal ℓ C y),
      stalkTotalMap ℓ y c.i (a • z) = a • stalkTotalMap ℓ y c.i z)
    (block : SupportCapBlock ℓ s x e V) (block' : SupportCapBlock ℓ s y e' W)
    (kill : KillsAffineBlock c s e' k r (derivedCap μ y)) :
    HasLocalTateCaps.{u,u} B x y (-k) q r := by
  obtain ⟨θ, _, hθ, _⟩ := exists_liftComparison g ℓ hx ho
  obtain ⟨θ', φ, hθ', act⟩ := exists_liftComparison g ℓ hy ht
  obtain ⟨f, α, _, hα, fixed⟩ := FiberGalois.specialize ℓ t o sec
  have fixed' := hθ.fixed hθ' act hα fixed
  refine HasLocalTateCaps.of_ambient hω hq hr fixed' ?_
  rw [← capClassTransport_eq H]
  obtain ⟨U, _, _, _, _, _, F, _, d, base, hd, j, _, h, I, T, ext, noB, lisse, w, hw, hj,
    n, deg, K, p, sum, δ⟩ := cols
  exact HasIntermediateCaps.of_pull coord coord' lifts lifts' inc inc' block block' kill
    lift hα hθ.pulls.tensors hθ'.pulls.tensors act base hd ext noB
    lisse hw hj deg sum (fun i => (δ i).some)

/-- Specialize on a strict local base and apply the ambient polarization to
the resulting fixed transport. -/
theorem HasStrictColumns.localCaps (data : HasStrictColumns B x y k)
    {ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)} {d : ℕ}
    (hω : IsAlternatingCoefficientPairing ℓ X _ ω) (hq : IsTateCoordinate ω d x q)
    (hr : IsTateCoordinate ω d y r)
    (strict : StrictLocalCapStatement.{u})
    (coord : StalkRowCoordinates ℓ C P a b x e) (coord' : StalkRowCoordinates ℓ C P a b y e')
    (lifts : ∀ v, ∃ t, q t = v ∧ ∀ z, derivedCap μ x t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • z)
    (lifts' : ∀ w, ∃ t, r t = w ∧ ∀ z, derivedCap μ y t z = ExteriorAlgebra.ι (PadicAlgCl ℓ) w • z)
    (inc : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) V) (z : stalkTotal ℓ C x),
      stalkTotalMap ℓ x c.i (a • z) = a • stalkTotalMap ℓ x c.i z)
    (inc' : ∀ (a : ExteriorAlgebra (PadicAlgCl ℓ) W) (z : stalkTotal ℓ C y),
      stalkTotalMap ℓ y c.i (a • z) = a • stalkTotalMap ℓ y c.i z)
    (block : SupportCapBlock ℓ s x e V) (block' : SupportCapBlock ℓ s y e' W)
    (kill : KillsAffineBlock c s e' k r (derivedCap μ y)) :
    HasLocalTateCaps.{u,u} B x y (-k) q r := by
  obtain ⟨R, _, _, _, t, g, hx, hy, ho, ht, cols⟩ := data
  exact cols.ambientCaps hx hy ho ht (derivedCap.HasCapLiftsAt.strict strict ℓ R)
    (FiberGalois.section_specialization R t (closedPoint R) rfl) hω hq hr coord coord'
    lifts lifts' inc inc' block block' kill

end Pair

open Hitchin
variable {ℓ : ℕ} [Fact ℓ.Prime] {X U B Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
variable {H A C : Db ℓ X} {h : HasMiddleCut ℓ X 0}
    {d : ℕ} {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y} {r : X ⟶ B} {j : U ⟶ X}

/-- Derived product models with one common pairing, geometric quotient coordinates
at the generic points, and a strict local test on the columns alone. -/
def HasAmbientColumnModels (h : HasMiddleCut ℓ X 0) (c : H ⊗ A ⟶ A) (e : Retract C A)
    (d : ℕ) (p : B ⟶ Y) (Δ : GeometricDeltaFunction Y) (r : X ⟶ B) (j : U ⟶ X) : Prop :=
  let P := fun n => (perverseCohomology ℓ X h n).obj C
  let T := (ordinary ℓ X (-1)).obj H
  ∃ ω : CondensedQbarPairing ℓ X T, IsAlternatingCoefficientPairing ℓ X T ω ∧
  ∀ x z δ, SupportParameters h C p Δ r j x z δ → (∀ i, IsGenericPoint (x i) i.val) →
    ∃ (V : meetingSupports h C j → Type (u+1))
      (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module (PadicAlgCl ℓ) (V i))
      (_ : ∀ i, Module.Finite (PadicAlgCl ℓ) (V i))
      (q : ∀ i, (fiber ℓ X (x i)).obj T →ₗ[PadicAlgCl ℓ] V i),
      (∀ i, Module.finrank (PadicAlgCl ℓ) (V i) = 2 * (d - δ i)) ∧
      (∀ i, IsTateCoordinate ω d (x i) (q i)) ∧
      (∀ i, HasCapProductModel c (x i) (q i)) ∧
      (∀ i, HasCapNeighbourhood ℓ (x i)) ∧
        ∀ i t : meetingSupports h C j, i < t →
        ∀ (F : ℤ → Heart ℓ X) (s : ∀ n, Retract (F n) (P n)),
          IsSupportSummand h C t.val F s →
          HasStrictColumns F (x i) (x t) (z t) ∧
          ∀ a b, PerverseSum ℓ C P a b →
            ∀ l : stalkTotal ℓ C (x t) ≃ₗ[PadicAlgCl ℓ] ⨁ k : ℤ, supportRow ℓ P (x t) (-k),
              StalkRowCoordinates ℓ C P a b (x t) l →
              HasWeightedAffineModel e s l (z t) (q t) (derivedCap c (x t))

/-- Obtain equivariant ambient actions and the required transport on rows. -/
theorem HasAmbientColumnModels.ambient {Γ : Type v} {K : Type u} [Field K] {c : H ⊗ A ⟶ A} {e : Retract C A}
    (data : HasAmbientColumnModels h c e d p Δ r j)
    (strict : StrictLocalCapStatement.{u})
    (hK : IsFiniteOrGeometric K) (hne : ringChar K ≠ ℓ)
    (π : X ⟶ Spec (.of K)) [LocallyOfFiniteType π] [QuasiCompact π]
    (degrees : SplitPerverseDegrees ℓ h A) (φ : Γ → End A)
    (symm : ∀ t, c ≫ (φ t).asHom = H ◁ (φ t).asHom ≫ c) :
    HasAmbientPointedCaps.{u,v,u,u} h φ e d p Δ r j := by
  intro x z δ par gen
  obtain ⟨ω, hω, data⟩ := data
  obtain ⟨V, add, mod, fin, q, rank, coord, prod, nb, comparison⟩ := data x z δ par gen
  choose act hs using fun i => (prod i).equivariant (nb i) φ symm
  let towerA := fun i => (hs i).1
  refine ⟨V, add, mod, fin, act, fun i => (hs i).1, rank, fun i => (hs i).2.1,
    fun i => (hs i).2.2.1, ?_⟩
  intro actions towers inc _ F s sums
  have models (i t : meetingSupports h C j) (hit : i < t) :=
    comparison i t hit (F (ambientSupport t)) (s (ambientSupport t)) (sums (ambientSupport t))
  refine PointedCapTransport.of_germs hK hne π degrees e gen sums V q
    (fun i => derivedCap c (x i)) (fun i => (coord i).polarized hω)
    (fun i => derivedCap.germs c (x i)) (fun i => (hs i).2.2.2) inc
    (fun a b sum i t hit => (models i t hit).2 a b sum) ?_
  intro P E R a b sum l hl rowActions rowTowers blocks lower i t hit
  exact (models i t hit).1.localCaps hω (coord i) (coord t) strict (hl i) (hl t)
    (hs i).2.2.2 (hs t).2.2.2 (inc i) (inc t)
    (blocks i (ambientSupport t)) (blocks t (ambientSupport t))
    ((models i t hit).2 a b sum (l t) (hl t)).kills


section Pointed
variable {K : Type u} [Field K] [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {S : Over (Spec (.of K))} [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
    [IsSeparated S.hom] [TopologicalSpace.NoetherianSpace S.left]
    {H A C : Db ℓ S.left} {c : H ⊗ A ⟶ A} {q : Retract C A}
    {h : HasMiddleCut ℓ S.left 0} {d : ℕ} {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y}
    {r : S.left ⟶ B} {j : U ⟶ S.left}

/-- Use the projector itself as the sole endomorphism in the local lifting
argument. No group law for the projector is used. -/
theorem HasAmbientColumnModels.pointed (data : HasAmbientColumnModels h c q d p Δ r j)
    (strict : StrictLocalCapStatement.{u})
    (prod : StalkProductActionStatement.{u}) (lift : RetractCapLiftStatement.{u,u})
    (split : SplitLengthStatement.{u+2,u+1}) (hK : IsFiniteOrGeometric K)
    (degrees : SplitPerverseDegrees ℓ h A) (comm : H ◁ (q.r ≫ q.i) ≫ c = c ≫ (q.r ≫ q.i)) :
    HasPointedCaps.{u,u,u} h C d p Δ r j := by
  let φ : Unit → End A := fun _ => End.of (q.r ≫ q.i)
  have amb := data.ambient strict hK Fact.out S.hom degrees φ (fun _ => comm.symm)
  refine amb.pointed prod lift split hK degrees ?_
  intro x V add mod fin F R T act tower finite free commutes _
  exact freeInducedAction_of_projector prod q (commutes ())

end Pointed
end Langlands.Ngo.Nonstandard
