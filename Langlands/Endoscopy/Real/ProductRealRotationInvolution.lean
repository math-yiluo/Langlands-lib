import Langlands.Endoscopy.Real.ProductRealInvolution
import Langlands.Endoscopy.Real.ProductRealRotationReflection
import Langlands.Representation.RealReductive.IndexTwoExtension
import Langlands.Representation.RealReductive.HilbertRepresentationTransport

/-! # Extensions of oriented discrete series across an involution -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive _root_.InnerProductSpace

universe u v w r
variable {G : Type v} [Group G] [TopologicalSpace G]
  {α : ℤˣ →* MulAut G} {π : HilbertRepresentation.{v,w} G}

/-- A unitary extension on the actual Hilbert space of the given representation. -/
structure UnitaryLift (α : ℤˣ →* MulAut G) (π : HilbertRepresentation.{v,w} G) where
  action : (G ⋊[α] ℤˣ) →* (π.Space →L[ℂ] π.Space)
  restrict : action.comp inl = π.action
  continuous : Langlands.Archimedean.IsContinuousRepresentation action
  unitary : ∀ p x y, ⟪action p x, action p y⟫_ℂ = ⟪x, y⟫_ℂ

namespace UnitaryLift

/-- The extension as a Hilbert representation of the semidirect product. -/
abbrev rep (U : UnitaryLift α π) : HilbertRepresentation.{v,w} (G ⋊[α] ℤˣ) where
  Space := π.Space
  action := U.action
  continuous_action := U.continuous

theorem irreducible (U : UnitaryLift α π) (hi : π.IsIrreducible) : U.rep.IsIrreducible := by
  refine ⟨hi.1,fun W hc hw => hi.2 W hc ?_⟩
  intro g x hx
  rw [← U.restrict]
  exact hw (inl g) x hx

theorem nonempty [IsTopologicalGroup G] (hc : Continuous (α (-1) : G → G))
    (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (hs : ∃ U : π.Space ≃ₗᵢ[ℂ] π.Space, ∀ g x, U (π.action g x) = π.action (α (-1) g) (U x)) :
    Nonempty (UnitaryLift α π) := by
  obtain ⟨ρ,_,huρ,e,he⟩ := (indexTwoExtension.{v,0,w,w} (-1 : ℤˣ) (by decide)
    Int.units_eq_one_or α hc π hi hu hs).1
  refine ⟨(ρ.transport e.symm).action,?_,(ρ.transport e.symm).continuous_action,
    huρ.transport e.symm⟩
  apply MonoidHom.ext
  intro g
  apply ContinuousLinearMap.ext
  intro x
  change e.symm (ρ.action (inl g) (e x)) = π.action g x
  rw [← he,e.symm_apply_apply]

end UnitaryLift

namespace Frame

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum
open CM Parameter Weil.Archimedean
attribute [local instance] RotationDatum.galoisAction

variable [IsTopologicalGroup G] {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)}
  {k : s.I → ℕ} {C : Chamber s k} {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {R : RealReductiveGroup A G}
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {F : Frame R 𝔥 P s}
  {μ : Measure R.zeroGroup} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}

/-- Geometric hypotheses on the action of the nonidentity component. -/
structure MarkingAction (F : Frame R 𝔥 P s) (hn : s.NO = 2 * (m + 1)) (z : PairSigns m)
    (α : ℤˣ →* MulAut G) : Prop where
  continuous : Continuous (α (-1) : G → G)
  smooth : SmoothMap R (α (-1))
  regular : ∀ g : G, R.IsRegular g → R.IsRegular (α (-1) g)
  marked : PreservesMarking F hn z (α (-1))

theorem oriented_discreteTerm (X : F.OrientedClasses.{u,v,w} μ φ) :
    DiscreteTerm R μ X.out.val (classCharacter X) := by
  have hX := classCharacter_spec X.out
  rw [Quotient.out_eq] at hX
  exact ⟨X.out.property.series.1,X.out.property.series.2.1,hX⟩

variable (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hind : LinearIndependent ℝ F.form) [μ.IsHaarMeasure] {D : RealData.{r} s} {x : RealSum}
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (hφ : φ.Stable)
  {d : ℝˣ} {e : Chart d z} (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  (ha : MarkingAction F hn z α)

include C hP hind h hx hφ M E ha in
theorem oriented_intertwiner (X : F.OrientedClasses.{u,v,w} μ φ) :
    ∃ U : X.out.val.Space ≃ₗᵢ[ℂ] X.out.val.Space,
      ∀ g x, U (X.out.val.action g x) = X.out.val.action (α (-1) g) (U x) := by
  have hi : Function.Involutive (α (-1)) := by
    intro g
    change (α (-1) * α (-1)) g = g
    rw [← map_mul,neg_mul_neg,one_mul,map_one,MulAut.one_apply]
  let σ : G ≃ₜ* G :=
    { toFun := α (-1), invFun := α (-1), left_inv := hi, right_inv := hi,
      map_mul' := map_mul _, continuous_toFun := ha.continuous, continuous_invFun := ha.continuous }
  apply (oriented_discreteTerm X).intertwiner σ hi ha.smooth ha.regular hc ht
  intro t hr
  obtain ⟨y,p,hy,hp,hz⟩ := ha.marked t
  have he : sliceAction (compact_zeroGroup hc ht) σ t.val = y.val := Subtype.ext hy
  rw [he]
  exact classCharacter_stable (C := C) hc ht hP hind h hx hφ M E X t y hr p hp hz

include C hP hind h hx hφ M E ha in
theorem oriented_lift (X : F.OrientedClasses.{u,v,w} μ φ) : Nonempty (UnitaryLift α X.out.val) :=
  UnitaryLift.nonempty ha.continuous (oriented_discreteTerm X).irreducible
    ((oriented_discreteTerm X).unitary (compact_zeroGroup hc ht))
    (oriented_intertwiner (C := C) hc ht hP hind h hx hφ M E ha X)

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
