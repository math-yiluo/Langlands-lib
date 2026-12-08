import Langlands.AbelianScheme.Tate.PrimeIntegralLatticeReflection
import Langlands.AbelianScheme.Tate.PrimeLocalizedHom
import Langlands.AbelianScheme.Tate.RationalPrimeIso
import Langlands.AbelianScheme.Tate.WeilPrimeIntegralPerfectness

/-! # Localized isomorphisms and self-duality of the prime Tate lattice -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Langlands.AbelianScheme.Tate.PrimeAdic

variable {S : Scheme.{u}} (p : ℕ) [Fact p.Prime] {A B : AbelianScheme S}

/-- Localized invertibility preserves and reflects membership in the prime Tate lattice. -/
theorem rationalHomMap_mem_integralImage_iff (T : Over S) {f : HomP p A B}
    (hf : IsPrimeToPQuasiIsogeny p f) (x : Rational A T p) :
    rationalHomMap T p (homPToHom0 p A B f) x ∈
        GroupScheme.Tate.PrimeAdic.integralImage B.toGrp T p ↔
      x ∈ GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T p := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := homPToHom0_preserves_prime_image p T hf.invP y
    refine ⟨z, ?_⟩
    rw [← hz, hy]
    have hc := LinearMap.congr_fun (rationalHomMap_comp T p (homPToHom0 p A B f)
      (homPToHom0 p B A hf.invP)) x
    change rationalHomMap T p
        (comp0 A B A (homPToHom0 p A B f) (homPToHom0 p B A hf.invP)) x =
      rationalHomMap T p (homPToHom0 p B A hf.invP)
        (rationalHomMap T p (homPToHom0 p A B f) x) at hc
    rw [← hc, ← homPToHom0_compP, hf.compP_invP, homPToHom0_idP,
      id0, rationalHomMap_identity, LinearMap.id_apply]
  · rintro ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := homPToHom0_preserves_prime_image p T f y
    exact ⟨z, hz.symm⟩

open Langlands.AlgebraicGeometry.FiniteEtale

variable (htor : TorsionFiniteEtaleStatement.{u})
  [IsLocallyNoetherian S] [ConnectedSpace S]
  (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
  {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)

local notation "T" => Over.mk s
local notation "Lattice(" X ")" =>
  GroupScheme.Tate.PrimeAdic.integralImage
    (CommGroupScheme.toGrp (AbelianScheme.toCommGroupScheme X)) T p

/-- A rational isomorphism identifying the prime lattices at a geometric point lifts
to an isomorphism in the category localized away from the prime. -/
def primeToPIsoOfRationalIso (e : Rationalization.of A ≅ Rationalization.of B)
    (h : ∀ x : Rational A T p, rationalIso T p e x ∈ Lattice(B) ↔ x ∈ Lattice(A)) :
    (CoefficientExtension.of A : PrimeToPCategory p S) ≅ CoefficientExtension.of B := by
  have hp := hu ⟨p, (Fact.out : p.Prime).pos, trivial⟩
  have hf (x : Integral A T p) :
      ∃ y : Integral B T p, rationalHomMap T p e.hom (toRational A T p x) =
        toRational B T p y := by
    obtain ⟨y, hy⟩ := (h (toRational A T p x)).mpr ⟨x, rfl⟩
    exact ⟨y, hy.symm⟩
  have hg (x : Integral B T p) :
      ∃ y : Integral A T p, rationalHomMap T p e.inv (toRational B T p x) =
        toRational A T p y := by
    let z := (rationalIso T p e).symm (toRational B T p x)
    have hz : rationalIso T p e z ∈ Lattice(B) := by
      change rationalIso T p e ((rationalIso T p e).symm (toRational B T p x)) ∈ Lattice(B)
      rw [LinearEquiv.apply_symm_apply]
      exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := (h z).mp hz
    exact ⟨y, hy.symm⟩
  let f := homPOfPrimeImage p htor hp s e.hom hf
  let g := homPOfPrimeImage p htor hp s e.inv hg
  refine ⟨f, g, ?_, ?_⟩
  · change compP p A B A f g = idP p A
    apply homPToHom0_injective p hu
    rw [homPToHom0_compP, homPToHom0_idP]
    dsimp only [f, g]
    rw [homPToHom0_homPOfPrimeImage, homPToHom0_homPOfPrimeImage]
    exact e.hom_inv_id
  · change compP p B A B g f = idP p B
    apply homPToHom0_injective p hu
    rw [homPToHom0_compP, homPToHom0_idP]
    dsimp only [f, g]
    rw [homPToHom0_homPOfPrimeImage, homPToHom0_homPOfPrimeImage]
    exact e.inv_hom_id

@[simp]
theorem homPToHom0_primeToPIsoOfRationalIso_hom
    (e : Rationalization.of A ≅ Rationalization.of B)
    (h : ∀ x : Rational A T p, rationalIso T p e x ∈ Lattice(B) ↔ x ∈ Lattice(A)) :
    homPToHom0 p A B (primeToPIsoOfRationalIso p htor hu s e h).hom = e.hom := by
  unfold primeToPIsoOfRationalIso
  dsimp only
  rw [homPToHom0_homPOfPrimeImage]

@[simp]
theorem homPToHom0_primeToPIsoOfRationalIso_inv
    (e : Rationalization.of A ≅ Rationalization.of B)
    (h : ∀ x : Rational A T p, rationalIso T p e x ∈ Lattice(B) ↔ x ∈ Lattice(A)) :
    homPToHom0 p B A (primeToPIsoOfRationalIso p htor hu s e h).inv = e.inv := by
  unfold primeToPIsoOfRationalIso
  dsimp only
  rw [homPToHom0_homPOfPrimeImage]

end Langlands.AbelianScheme.Tate.PrimeAdic

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
  (composition : PullbackTensorCompositionStatement.{u})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
  (symmetry : PullbackTensorSymmetryStatement.{u})
  (stability : PicardZeroPullbackStatement.{u})
  {S : Scheme.{u}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  (hA : HasDualScheme A) (geometryA : DualSchemeGeometry A hA)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})
  (square : MumfordBundlePicardZeroStatement.{u})
  (universality : PicardZeroUniversalBaseChangeStatement.{u})
  (p : ℕ) [Fact p.Prime]

local notation "DA" => dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
  evaluationA stability composition unitCoherence associativity comparison symmetry
local notation "primeAlong0" => primeRationalWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility

include square universality in
/-- The prime Tate lattice is self-dual for the form of a localized isomorphism to
the dual, in particular for a prime-to-`p` polarization. -/
theorem primeRationalWeilAlongHom0BilinearMap_selfDual_of_homP
    (hu : ∀ k : GroupScheme.Tate.Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
    {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] (s : Spec (.of K) ⟶ S)
    (lam : HomP p A DA) (hlam : IsPrimeToPQuasiIsogeny p lam)
    (y : Tate.PrimeAdic.Rational A (Over.mk s) p) :
    (∀ x : Tate.PrimeAdic.Integral A (Over.mk s) p,
      primeAlong0 (Over.mk s) p (homPToHom0 p A DA lam)
          (GroupScheme.Tate.PrimeAdic.toRational A.toGrp (Over.mk s) p x) y ∈
        LinearMap.range (TateTwist.toRational Γ((Over.mk s).left, ⊤) p)) ↔
      y ∈ GroupScheme.Tate.PrimeAdic.integralImage A.toGrp (Over.mk s) p := by
  rw [primeRationalWeilAlongHom0BilinearMap_integral_iff preservation composition unitCoherence
    associativity comparison symmetry stability hA MA evaluationA compatibility p
    square universality geometryA hu s]
  exact Tate.PrimeAdic.rationalHomMap_mem_integralImage_iff p (Over.mk s) hlam y

end Langlands.AbelianScheme
