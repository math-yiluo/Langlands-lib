import Langlands.Endoscopy.Real.ProductRealRotationOrthogonalLift
import Langlands.Endoscopy.Real.BoundedExtensionTwistProof

/-! # Labelling all full orthogonal extensions by the determinant character -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive

namespace UnitaryLift
universe v w
variable {G : Type v} [Group G] [TopologicalSpace G] {α : ℤˣ →* MulAut G}
  {π : HilbertRepresentation.{v,w} G} (U : UnitaryLift α π)

theorem twist_eq_iff (ν : ℤˣ →* ℂˣ) (V : UnitaryLift α π) :
    U.twist ν = V ↔ ∀ p x, V.action p x = (ν p.right).val • U.action p x := by
  constructor
  · rintro rfl p x
    rfl
  · intro h
    have he : V.action = (U.twist ν).action := MonoidHom.ext fun p => ContinuousLinearMap.ext (h p)
    cases V
    unfold twist at *
    simp only at he
    subst_vars
    rfl

/-- All unitary lifts of an irreducible unitary action, with a given origin. -/
def twistEquiv (hi : π.IsIrreducible) (hu : π.IsUnitary) :
    (ℤˣ →* ℂˣ) ≃ UnitaryLift α π := by
  have h (V : UnitaryLift α π) : ∃! ν, U.twist ν = V := by
    simp only [twist_eq_iff]
    exact boundedExtensionTwist π hi hu U.action V.action U.restrict V.restrict
  exact Equiv.ofBijective U.twist ⟨fun _ _ e => (h _).unique e rfl,fun V => (h V).exists⟩

end UnitaryLift

namespace Frame.RotationModel
open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open CM Parameter Weil.Archimedean
attribute [local instance] RotationDatum.galoisAction

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {k : s.I → ℕ} {C : Chamber s k}
  {d : ℝˣ} {e : Chart d z} {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  (M : F.RotationModel hc ht hn e) (E : ComplexChart e) {π : HilbertRepresentation.{v,w} G}

open EvenOrthogonal (full)
variable (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)

/-- Twist a reference extension through the determinant to obtain all full group lifts. -/
def determinantEquiv (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)
    (V : M.OrthogonalLift π) (hi : π.IsIrreducible) (hu : π.IsUnitary) :
    (ℤˣ →* ℂˣ) ≃ M.OrthogonalLift π :=
  ((V.toLift E hm).twistEquiv hi hu).trans (M.liftEquiv E hm hm').symm

variable (V : M.OrthogonalLift π) (hi : π.IsIrreducible) (hu : π.IsUnitary)

theorem determinantEquiv_toLift (ν : ℤˣ →* ℂˣ) :
    ((M.determinantEquiv E hm hm' V hi hu) ν).toLift E hm = (V.toLift E hm).twist ν :=
  (M.liftEquiv E hm hm').apply_symm_apply _

theorem determinantEquiv_apply (ν : ℤˣ →* ℂˣ) (g : full m d) (a : ℤˣ)
    (ha : (EvenOrthogonal.det m d g).val = ((a : ℤ) : ℝ)) :
    (M.determinantEquiv E hm hm' V hi hu ν).action g = (ν a).val • V.action g := by
  obtain ⟨p,rfl⟩ := (M.mirrorEquiv E).surjective g
  have hp : p.right = a := by
    apply Units.ext
    apply Int.cast_injective (α := ℝ)
    rw [← M.det_mirrorAssemble E]
    exact ha
  change (((M.determinantEquiv E hm hm' V hi hu) ν).toLift E hm).action p = _
  rw [determinantEquiv_toLift,← hp]
  rfl

theorem determinantEquiv_independent (E' : ComplexChart e) :
    M.determinantEquiv E hm hm' V hi hu = M.determinantEquiv E' hm hm' V hi hu := by
  apply Equiv.ext
  intro ν
  apply (M.liftEquiv E hm hm').injective
  change ((M.determinantEquiv E hm hm' V hi hu) ν).toLift E hm = _
  rw [determinantEquiv_toLift,UnitaryLift.twist_eq_iff]
  intro p y
  have h := M.determinantEquiv_apply E' hm hm' V hi hu ν (M.mirrorEquiv E p) p.right
    (M.det_mirrorAssemble E p)
  exact DFunLike.congr_fun h y

variable (Y : FullSigns hn φ C) (X : F.OrientedClasses.{u,v,w} μ φ)

/-- Parametrize actual extensions of the oriented representative by its dual labels. -/
def orthogonalLabels (hm : Continuous M.iso) (hm' : Continuous M.iso.symm) (Y : FullSigns hn φ C)
    (X : F.OrientedClasses.{u,v,w} μ φ) (W : M.OrthogonalLift X.out.val) :
    ComponentExtension (parameterComponent φ.toFull) (extensionLabel Y z X) ≃ M.OrthogonalLift X.out.val :=
  ((extensionEquiv Y z X).trans (ellipticExtensions _ rfl).symm).trans
    (M.determinantEquiv E hm hm' W (oriented_discreteTerm X).irreducible
      ((oriented_discreteTerm X).unitary (compact_zeroGroup hc ht)))

variable (W : M.OrthogonalLift X.out.val) (ρ : ComponentExtension (parameterComponent φ.toFull) (extensionLabel Y z X))

theorem orthogonalLabels_apply (g : full m d) (a : ℤˣ)
    (ha : (EvenOrthogonal.det m d g).val = ((a : ℤ) : ℝ)) :
    (M.orthogonalLabels E hm hm' Y X W ρ).action g =
      ((extensionEquiv Y z X ρ).component a).val • W.action g :=
  M.determinantEquiv_apply E hm hm' W (oriented_discreteTerm X).irreducible
    ((oriented_discreteTerm X).unitary (compact_zeroGroup hc ht)) (extensionEquiv Y z X ρ).component g a ha

theorem orthogonalLabels_toLift :
    (M.orthogonalLabels E hm hm' Y X W ρ).toLift E hm =
      (W.toLift E hm).twist (extensionEquiv Y z X ρ).component :=
  M.determinantEquiv_toLift E hm hm' W (oriented_discreteTerm X).irreducible
    ((oriented_discreteTerm X).unitary (compact_zeroGroup hc ht)) (extensionEquiv Y z X ρ).component

theorem orthogonalLabels_twist (ν : ℤˣ →* ℂˣ) (g : full m d) (a : ℤˣ)
    (ha : (EvenOrthogonal.det m d g).val = ((a : ℤ) : ℝ)) :
    (M.orthogonalLabels E hm hm' Y X W (ρ.twist ν)).action g =
      (ν a).val • (M.orthogonalLabels E hm hm' Y X W ρ).action g := by
  rw [M.orthogonalLabels_apply E hm hm' Y X W _ g a ha,M.orthogonalLabels_apply E hm hm' Y X W ρ g a ha]
  have hc : (extensionEquiv Y z X (ρ.twist ν)).component a = (extensionEquiv Y z X ρ).component a * ν a :=
    extensionEquiv_twist Y X ρ ν 1 a
  rw [hc,Units.val_mul,mul_comm,mul_smul]

theorem orthogonalLabels_trace (a : ℤˣ) (f : TestFunction R 1) :
    HasTwistedTraceOn X.out.val.action R.zeroGroup μ f.val
      ((M.orthogonalLabels E hm hm' Y X W ρ).action (E.mirrorComponent a))
      (((extensionEquiv Y z X ρ).component a).val * orientedTrace X (W.toLift E hm) a f) := by
  have h := M.orthogonalTrace_spec E hm X (M.orthogonalLabels E hm hm' Y X W ρ) a f
  rwa [orthogonalLabels_toLift,orientedTrace_twist] at h

end Frame.RotationModel
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
