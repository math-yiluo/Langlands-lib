import Langlands.Endoscopy.Weighted.ClassQuotient
import Langlands.GroupScheme.Rational.ClassFunctionsTorusSeparationProof
import Langlands.GroupScheme.Absolute.SemisimplePointMaximalTorusProof
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! # The class quotient on an inner twisted target with a split pinning -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.LinearAlgebra.DominantTriangular

namespace Langlands.Endoscopy.Weighted

universe v
variable {K : Type v} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom H.X.hom] {Y : Type*} {Q : TwistedSpace (rationalPoints H) Y}

/-- A pinning and a central origin over the geometric field. -/
structure PinningClasses (H : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom H.X.hom]
    (Q : TwistedSpace (rationalPoints H) Y) where
  pin : SplitPinning H
  origin : Y
  central : ∀ g, Q.right origin g = Q.left g origin

namespace PinningClasses
variable (D : PinningClasses H Q)

/-- Coordinates with respect to the central origin. -/
def coord (y : Y) : rationalPoints H := (Q.chart D.origin).symm y

@[simp] theorem coord_left (g : rationalPoints H) : D.coord (Q.left g D.origin) = g :=
  (Q.chart D.origin).symm_apply_apply g

@[simp] theorem left_coord (y : Y) : Q.left (D.coord y) D.origin = y :=
  (Q.chart D.origin).apply_symm_apply y

theorem conj_left (g h : rationalPoints H) :
    Q.conj g (Q.left h D.origin) = Q.left (g⁻¹ * h * g) D.origin := by
  rw [TwistedSpace.conj, ← Q.mul_left, Q.commute, D.central, ← Q.mul_left]

/-- Class-function quotient of the group coordinate. -/
def invariant (y : Y) : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ClassFunctions.quotient H :=
  D.coord y ≫ ClassFunctions.rho H

theorem invariant_eq {x y : Y} (h : Q.IsConjugate ⊤ x y) : D.invariant x = D.invariant y := by
  obtain ⟨g, _, rfl⟩ := h
  conv_rhs => rw [← D.left_coord x, D.conj_left, invariant, D.coord_left]
  simpa only [inv_inv, invariant] using (ClassFunctions.rho_conjugation H g⁻¹ (D.coord x)).symm

/-- The reflection generators acting on the torus, contravariant to the
character action. -/
def reflections : Set (D.pin.torus.toGrp ≅ D.pin.torus.toGrp) :=
  {e | ∃ (α : D.pin.rootIndex) (σ : D.pin.torus ≅ D.pin.torus),
    characterAut σ = D.pin.rootDatum.reflection α ∧ e = CommGroupScheme.toGrpIso σ.symm}

private theorem reflection_word {w : characterLattice D.pin.torus ≃ₗ[ℤ] characterLattice D.pin.torus}
    (hw : w ∈ reflectionGroup D.pin.rootDatum) :
    ∃ u ∈ Submonoid.closure (rationalPoints.mapEquiv '' D.reflections),
      ∀ (s : rationalPoints D.pin.torus.toGrp) (χ : characterLattice D.pin.torus),
        characterValues (u s) (.ofAdd χ) = characterValues s (.ofAdd (w χ)) := by
  induction hw using Subgroup.closure_induction_right with
  | one => exact ⟨1, one_mem _, fun _ _ => rfl⟩
  | mul_right w _ v hv ih | mul_inv_cancel w _ v hv ih =>
    obtain ⟨α, rfl⟩ := hv
    obtain ⟨u, hu, he⟩ := ih
    obtain ⟨_, σ, _, hσ⟩ := D.pin.isRootDatum.2.2 α
    let e := CommGroupScheme.toGrpIso σ.symm
    have h : rationalPoints.mapEquiv e ∈ Submonoid.closure (rationalPoints.mapEquiv '' D.reflections) :=
      Submonoid.subset_closure ⟨e, ⟨α, σ, hσ, rfl⟩, rfl⟩
    refine ⟨rationalPoints.mapEquiv e * u, mul_mem h hu, fun s χ => ?_⟩
    change characterValues (u s ≫ (CommGroupScheme.groupHom σ.inv).hom.hom) (.ofAdd χ) = _
    simp only [← characterValues_characterAut, he, hσ, LinearEquiv.mul_apply,
      RootPairing.reflection_inv]

variable [IsAlgClosed K]

/-- Triangular highest-weight characters recover the target orbit. -/
theorem orbit (s t : rationalPoints D.pin.torus.toGrp)
    (h : Q.IsConjugate ⊤ (Q.left (rationalPoints.map D.pin.inclusion s) D.origin)
      (Q.left (rationalPoints.map D.pin.inclusion t) D.origin)) :
    ∃ u ∈ Submonoid.closure (rationalPoints.mapEquiv '' D.reflections), u s = t := by
  have eq := D.invariant_eq h
  rw [invariant, invariant, D.coord_left, D.coord_left] at eq
  obtain ⟨w, hw, hχ⟩ := exists_mem_reflectionGroup_of_triangular D.pin.base
    (characterValues s) (characterValues t) (D.pin.exists_isInvariant_triangular_of_rho_eq s t eq)
  obtain ⟨u, hu, he⟩ := D.reflection_word hw
  exact ⟨u, hu, D.pin.isSplitTorus.eq_of_characterValues_eq fun χ => (he s χ).trans (hχ χ).symm⟩

/-- Semisimplicity tested in all matrix representations. -/
def Semisimple (y : Y) : Prop :=
  ∀ (n : ℕ) (ρ : MatrixRepresentation H (Fin n)),
    Module.End.IsSemisimple (Matrix.toLin' (ρ.rationalMatrix (D.coord y) : Matrix (Fin n) (Fin n) K))

theorem toral {y : Y} (hy : D.Semisimple y) :
    ∃ t, Q.IsConjugate ⊤ y (Q.left (rationalPoints.map D.pin.inclusion t) D.origin) := by
  let _ := D.pin.isConnectedReductive.smooth
  let _ := D.pin.isConnectedReductive.connectedSpace
  obtain ⟨T, j, s, hm, hs⟩ := semisimplePointMaximalTorus K H (D.coord y) hy
  obtain ⟨g, φ, hg⟩ := maximalTorusConjugacy K H T D.pin.torus j D.pin.inclusion hm D.pin.isMaximalTorus
  have e := congrArg (fun f : T.toGrp ⟶ H => s ≫ f.hom.hom) hg
  simp only [Grp.comp_hom_hom, ← Category.assoc] at e
  rw [hs, comp_innerIso_hom] at e
  refine ⟨s ≫ (CommGroupScheme.groupHom φ.hom).hom.hom, g⁻¹, Subgroup.mem_top _, ?_⟩
  conv_lhs => rw [← D.left_coord y, D.conj_left, inv_inv]
  exact congrArg (fun x => Q.left x D.origin) e

/-- The canonical quotient separates geometric semisimple classes. -/
theorem separates {x y : Y} (hx : D.Semisimple x) (hy : D.Semisimple y) :
    D.invariant x = D.invariant y ↔ Q.IsConjugate ⊤ x y := by
  refine ⟨fun h => ?_, D.invariant_eq⟩
  obtain ⟨s, hs⟩ := D.toral hx
  obtain ⟨t, ht⟩ := D.toral hy
  have eq := (D.invariant_eq hs).symm.trans (h.trans (D.invariant_eq ht))
  rw [invariant, invariant, D.coord_left, D.coord_left] at eq
  obtain ⟨g, hg⟩ := D.pin.exists_conj_of_triangular s t
    (D.pin.exists_isInvariant_triangular_of_rho_eq s t eq)
  refine MatchingFibresCount.isConjugate_trans Q hs (MatchingFibresCount.isConjugate_trans Q
    ⟨g⁻¹, Subgroup.mem_top _, ?_⟩ (MatchingFibresCount.isConjugate_symm Q ht))
  rw [D.conj_left, inv_inv]
  exact congrArg (fun z => Q.left z D.origin) hg

/-- All regular functions of the quotient evaluated at a geometric point. -/
def values (y : Y) (f : Γ((ClassFunctions.quotient H).left, ⊤)) : K :=
  (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom ((D.invariant y).left.appTop.hom f)

theorem values_eq {x y : Y} (hx : D.Semisimple x) (hy : D.Semisimple y) :
    D.values x = D.values y ↔ Q.IsConjugate ⊤ x y := by
  rw [← D.separates hx hy]
  constructor
  · intro h
    apply Over.OverMorphism.ext
    let _ : IsAffine (ClassFunctions.quotient H).left := by
      unfold ClassFunctions.quotient
      infer_instance
    apply ext_of_isAffine
    ext f
    exact (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective (congrFun h f)
  · intro h
    funext f
    rw [values, values, h]

omit [IsAlgClosed K] in
theorem continuous_values [TopologicalSpace K] {X : Type*} [TopologicalSpace X] (b : X → Y)
    (h : ∀ f : Γ(H.X.left, ⊤), Continuous fun x =>
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom ((D.coord (b x)).left.appTop.hom f)) :
    Continuous fun x => D.values (b x) := by
  apply continuous_pi
  intro f
  simp only [values, invariant, Over.comp_left, Scheme.Hom.comp_appTop]
  exact h ((ClassFunctions.rho H).left.appTop.hom f)

open OrbitalTranslation TwistedTransferFactor
variable {G : GroupScheme (Spec (CommRingCat.of K))}
  {A : CommGroupScheme (Spec (CommRingCat.of K))} {θ : G ≅ G}

/-- The source side of the invariant-lattice construction relative to
the chosen pinned target. -/
structure Source (D : PinningClasses H Q) (A : CommGroupScheme (Spec (CommRingCat.of K)))
    (θ : G ≅ G) where
  T : CommGroupScheme (Spec (CommRingCat.of K))
  split : IsSplitTorus T.toGrp
  j : T.toGrp ⟶ G
  k : A.toGrp ⟶ T.toGrp
  τ : T ≅ T
  stable : j ≫ θ.hom = CommGroupScheme.groupHom τ.hom ≫ j
  fixed : k ≫ CommGroupScheme.groupHom τ.hom = k
  lattice : characterLattice D.pin.torus →+ characterLattice T
  invariants : InvariantLatticeMap τ lattice

variable {D} (V : D.Source A θ)

def Source.quotient : ClassQuotient A θ Q where
  T := V.T
  U := D.pin.torus
  split := V.split
  split' := D.pin.isSplitTorus
  j := V.j
  k := V.k
  τ := V.τ
  stable := V.stable
  fixed := V.fixed
  lattice := V.lattice
  invariants := V.invariants
  incl := rationalPoints.map D.pin.inclusion
  origin := D.origin
  generators := D.reflections
  orbit := D.orbit

variable {X C : Type*} [TopologicalSpace X] [TopologicalSpace C] {b : X → Y}

/-- Stable representatives using only semisimplicity and continuity of
regular functions on the image of the rational target. -/
theorem Source.representatives [TopologicalSpace K] [T2Space K] (E : StableProjection Q b C)
    (ss : ∀ x : E.ss, D.Semisimple (b x.val))
    (cont : ∀ f : Γ(H.X.left, ⊤), Continuous fun x =>
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom ((D.coord (b x)).left.appTop.hom f)) :
    ∃ s : C → rationalPoints V.T.toGrp, ∀ x : E.ss,
      Q.IsConjugate ⊤ (b x.val) (V.quotient.chart.param (s (E.π x))) :=
  V.quotient.representatives E (fun x => D.values (b x)) (D.continuous_values b cont)
    (fun x y => D.values_eq (ss x) (ss y)) (fun x => D.toral (ss x))

end PinningClasses
end Langlands.Endoscopy.Weighted
