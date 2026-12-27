import Langlands.Ngo.Nonstandard.DerivedPointed
import Langlands.Ngo.Nonstandard.CapEnd

/-! # Pointed stable supports from product models of the derived cap action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj TensorProduct ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {U B Y : Scheme.{u}}

section Stalk
variable {X : Scheme.{u}} {A C : Db ℓ X} {x : X} {V : Type (u+1)}
    [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [Module.Finite (PadicAlgCl ℓ) V]
    [act : Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    [IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]

omit [Module.Finite (PadicAlgCl ℓ) V] in
/-- A finite free stalk has a product presentation with one-dimensional
coefficient space. -/
theorem isCapProduct_of_free [Module.Finite (PadicAlgCl ℓ) (stalkTotal ℓ A x)]
    [Module.Free (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)] :
    IsCapProduct ℓ A x V := by
  let F := PadicAlgCl ℓ
  let T := stalkTotal ℓ A x
  let E := ULift.{u+1} F
  let a : F ≃ₗ[F] E := ULift.moduleEquiv.symm
  let b : T ≃ₗ[F] T ⊗[F] E := (TensorProduct.rid F T).symm.trans
    (TensorProduct.congr (LinearEquiv.refl F T) a)
  refine ⟨T, E, inferInstance, inferInstance, act, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Module.Finite.of_surjective a.toLinearMap a.surjective,
    b.toLinearMap, b.symm.toLinearMap, b.symm_apply_apply, ?_, ?_⟩
  · intro v z
    change b (b.symm _) = _ • b (b.symm z)
    rw [b.apply_symm_apply, b.apply_symm_apply]
  · intro v z
    change b (ExteriorAlgebra.ι F v • z) = ExteriorAlgebra.ι F v • b z
    simp only [b, LinearEquiv.trans_apply, TensorProduct.rid_symm_apply,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.smul_tmul']

/-- Use the descent clause of the product theorem with the specified
exterior action, recovered by injectivity of the product inclusion. -/
theorem freeInducedAction_of_projector (prod : StalkProductActionStatement.{u})
    [Module.Finite (PadicAlgCl ℓ) (stalkTotal ℓ A x)]
    [Module.Free (ExteriorAlgebra (PadicAlgCl ℓ) V) (stalkTotal ℓ A x)]
    (q : Retract C A) (comm : CommutesWithGenerators V (stalkTotalMap ℓ x (q.r ≫ q.i))) :
    FreeInducedAction V (stalkTotalMap ℓ x q.i) (stalkTotalMap ℓ x q.r) := by
  obtain ⟨P, E, _, _, _, _, _, _, _, _, _, s, p, left, symm, gen⟩ :=
    isCapProduct_of_free (A := A) (x := x) (V := V)
  have prescribed := smul_of_generator_comparison s gen
  obtain ⟨_, act', _, _, hs, _, descend⟩ := prod ℓ X x A V P E s p left symm
  have eq : act' = act := Module.ext' _ _ fun a z =>
    left.injective ((hs a z).trans (prescribed a z).symm)
  subst act'
  exact descend C q comm

/-- Semisimplicity in the form of split perverse degrees passes to a retract. -/
theorem splitPerverseDegrees_retract [TopologicalSpace.NoetherianSpace X] {h : HasMiddleCut ℓ X 0}
    (degrees : SplitPerverseDegrees ℓ h A) (q : Retract C A) : SplitPerverseDegrees ℓ h C := by
  intro n L T i p mi ep st
  let j := (q.map (perverseCohomology ℓ X h n)).i
  obtain ⟨hi, hp⟩ := degrees n L T (i ≫ j) p inferInstance ep st
  exact ⟨⟨⟨⟨j ≫ retraction (i ≫ j), by rw [← Category.assoc, IsSplitMono.id]⟩⟩⟩, hp⟩

end Stalk

section Pointed
variable {K : Type u} [Field K] [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {S : Over (Spec (.of K))} [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
    [IsSeparated S.hom] [TopologicalSpace.NoetherianSpace S.left]
    {H A C : Db ℓ S.left} {c : H ⊗ A ⟶ A} {q : Retract C A}
    {h : HasMiddleCut ℓ S.left 0} {d : ℕ} {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y}
    {r : S.left ⟶ B} {j : U ⟶ S.left}

/-- Use the projector itself as the sole endomorphism in the local lifting
argument. No group law for the projector is used. -/
theorem HasPointedProductModels.pointed (data : HasPointedProductModels h c q d p Δ r j)
    (prod : StalkProductActionStatement.{u}) (lift : RetractCapLiftStatement.{u,u})
    (split : SplitLengthStatement.{u+2,u+1}) (hK : IsFiniteOrGeometric K)
    (degrees : SplitPerverseDegrees ℓ h A) (comm : H ◁ (q.r ≫ q.i) ≫ c = c ≫ (q.r ≫ q.i)) :
    HasPointedCaps.{u,u,u} h C d p Δ r j := by
  let φ : Unit → End A := fun _ => End.of (q.r ≫ q.i)
  have amb := data.ambient hK Fact.out S.hom degrees φ (fun _ => comm.symm)
  refine amb.pointed prod lift split hK degrees ?_
  intro x V add mod fin F R T act tower finite free commutes _
  exact freeInducedAction_of_projector prod q (commutes ())

end Pointed

namespace PerverseAction
attribute [local instance] PerverseAction.group PerverseAction.finite

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

local instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

/-- One equivariant derived cap map on the geometric total, with product
and specialization comparisons for the corrected stable summands. -/
def HasStableProductModels (D : PerverseAction.{u,v} ℓ X)
    (h : HasMiddleCut ℓ (geometricFiberOver X).left 0) (d : ℕ)
    (p : B ⟶ Y) (Δ : GeometricDeltaFunction Y) (b : (geometricFiberOver X).left ⟶ B)
    (j : U ⟶ (geometricFiberOver X).left) (φ : D.Γ → End D.geometricTotal)
    (τ : D.Γ →* End ((ordinary ℓ (geometricFiberOver X).left (2 * (d : ℤ))).obj
      D.geometricTotal)) : Prop :=
  let S := geometricFiberOver X
  let A := D.geometricTotal
  let _ := Fintype.ofFinite D.Γ
  let e := characterAverage ℓ S 1 φ
  ∃ (H : Db ℓ S.left) (c : H ⊗ A ⟶ A),
    (∀ g, H ◁ (φ g).asHom ≫ c = c ≫ (φ g).asHom) ∧
    ∀ (C : Db ℓ S.left) (q : Retract C A) (m : ℕ),
      End.of (q.r ≫ q.i) = 1 - (1 - e ^ (m + 1)) ^ (m + 1) →
      CharacterRealization ℓ S h 1 A C d (D.geometricAction h) τ →
      HasPointedProductModels h c q d p Δ b j

/-- Apply the geometric support criterion using the derived action for
all the stable summands. -/
theorem hasStableSupportGeometry_of_products (D : PerverseAction.{u,v} ℓ X)
    (ceiling : ProperCeilingStatement.{u}) (split : SupportSplittingStatement.{u})
    (geom : SupportGeometryStatement.{u})
    {M : Over (Spec (.of k))} [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (dim : ℕ) [SmoothOfRelativeDimension dim M.hom]
    (f : M ⟶ X) [IsProper f.left] (r : PushStable ℓ f.left) (ι : PadicAlgCl ℓ →+* ℂ)
    {s d : ℕ} (bound : ∀ x : X.left, topologicalKrullDim (f.left.fiber x) ≤ (d : ℕ∞))
    [IrreducibleSpace (geometricFiberOver X).left]
    (hdim : topologicalKrullDim (geometricFiberOver X).left = (s : ℕ∞))
    {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y} {V : B.Opens}
    {b : (geometricFiberOver X).left ⟶ B} [Flat b]
    {j : U ⟶ (geometricFiberOver X).left} [IsOpenImmersion j]
    (good : IsGoodOpen p Δ V) (maps : Set.range (j ≫ b).base ⊆ V)
    (loci : HasDeltaLoci B (fun x => deltaAtPoint Y Δ (p x)))
    (h : HasMiddleCut ℓ (geometricFiberOver X).left 0)
    (cap : SupportCapRowsStatement.{u,u}) (filtration : SupportFiltrationStatement.{u})
    (prod : StalkProductActionStatement.{u}) (lift : RetractCapLiftStatement.{u,u})
    (len : SplitLengthStatement.{u+2,u+1}) :
    let F := (push ℓ f.left r).obj (𝟙_ (Db ℓ M.left))
    let A := (pull ℓ X.hom.geometricFiberProj).obj F
    FilteredPerverseCohomology ι X F → SplitPerverseDegrees ℓ h A →
    Nonempty (Retract D.geometricTotal A) →
    let S := geometricFiberOver X
    let H := D.geometricTotal
    let _ := Fintype.ofFinite D.Γ
    EquivariantReflection ℓ h H s d (D.geometricAction h) →
    ∀ (φ : D.Γ → End H) (τ : D.Γ →* End ((ordinary ℓ S.left (2 * (d : ℤ))).obj H)),
    (∀ n g, (perverseCohomology ℓ S.left h n).mapEnd H (φ g) = D.geometricAction h n g) →
    (∀ g, (ordinary ℓ S.left (2 * (d : ℤ))).mapEnd H (φ g) = τ g) →
    ∀ tr, HasFiberOrbitTrace τ tr → D.HasStableProductModels h d p Δ b j φ τ →
      D.HasStableSupportGeometry j := by
  intro F A filtered degrees model S H inst reflection φ τ hφ hτ tr trace data
  refine hasStableSupportGeometry_of_caps.{u,v,u,u} D ceiling split geom dim f r ι bound hdim
    good maps loci h cap filtration filtered degrees model reflection φ τ hφ hτ tr trace ?_
  intro C q m he real
  obtain ⟨a⟩ := model
  obtain ⟨T, c, symm, models⟩ := data
  have hE : IsFiniteOrGeometric (AlgebraicClosure k) :=
    .inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩
  exact (models C q m he real).pointed prod lift len hE (splitPerverseDegrees_retract degrees a)
    (corrected_capEnd S c 1 φ symm q m he)

end PerverseAction
end Langlands.Ngo.Nonstandard
