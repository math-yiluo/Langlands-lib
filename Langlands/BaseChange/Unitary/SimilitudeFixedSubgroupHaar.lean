import Langlands.BaseChange.Unitary.SimilitudeFixedSpaceDeterminant
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.AffinePointClosedImmersion
import Langlands.GroupScheme.AffinePointFiniteCoordinates
import Langlands.GroupScheme.EndomorphismFixedSubgroup
import Langlands.GroupScheme.Lie.FiniteDimensional
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.Analysis.Local.ModularCharacterTriviality

/-! # Haar measure on fixed subgroups

An invariant pairing on the ambient Lie algebra controls the adjoint
determinants of the fixed subgroup, using the actual dual-number kernels.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory MeasureTheory.Measure Topology
open Langlands.Global Langlands.Global.LocalModularCharacter
open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily
open scoped NNReal CategoryTheory.MonObj

namespace Langlands.GroupScheme

universe u

set_option backward.isDefEq.respectTransparency false

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
  [IsUltrametricDist K] [ProperSpace K] [SecondCountableTopology K]

private local instance : TopologicalSpace (CommAlgCat.of K K) := inferInstanceAs (TopologicalSpace K)
private local instance : IsTopologicalRing (CommAlgCat.of K K) := inferInstanceAs (IsTopologicalRing K)
private local instance : LocallyCompactSpace (CommAlgCat.of K K) :=
  inferInstanceAs (LocallyCompactSpace K)
private local instance : SecondCountableTopology (CommAlgCat.of K K) :=
  inferInstanceAs (SecondCountableTopology K)
private local instance : T2Space (CommAlgCat.of K K) := inferInstanceAs (T2Space K)
local notation "A₀" => CommAlgCat.of K K

private local instance (G : GroupScheme (Spec (CommRingCat.of K))) :
    TopologicalSpace (G.affinePoints A₀) := G.affinePointsTopologicalSpace A₀
private local instance (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] :
    IsTopologicalGroup (G.affinePoints A₀) := G.affinePointsIsTopologicalGroup A₀
private local instance (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] :
    T2Space (G.affinePoints A₀) := G.affinePointsT2Space A₀
private local instance (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] :
    LocallyCompactSpace (G.affinePoints A₀) := G.affinePointsLocallyCompactSpace A₀
private local instance (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] :
    SecondCountableTopology (G.affinePoints A₀) := G.affinePointsSecondCountableTopology A₀

variable {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [CompleteSpace K] [SecondCountableTopology K] in
private theorem additiveHaarChar_eq_one_of_det_sq_eq_one {d : ℕ}
    [MeasurableSpace (Fin d → K)] [BorelSpace (Fin d → K)]
    (A : (Fin d → K) ≃ₗ[K] (Fin d → K))
    (hA : (LinearMap.det (A : (Fin d → K) →ₗ[K] (Fin d → K))) ^ 2 = 1) :
    addEquivAddHaarChar (linearPiContinuousAddEquiv A) = 1 := by
  have h := addEquivAddHaarChar_linearPi_eq_one_of_det (A.trans A) (by
    change (A.toLinearMap.comp A.toLinearMap).det = 1
    rwa [LinearMap.det_comp, ← sq])
  have he : linearPiContinuousAddEquiv (A.trans A) =
      (linearPiContinuousAddEquiv A).trans (linearPiContinuousAddEquiv A) := by ext; rfl
  rw [he, addEquivAddHaarChar_trans, ← sq] at h
  exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).mp h

/-- An adjoint determinant of square one at every rational point suffices
for unimodularity over a complete ultrametric field. -/
theorem modularCharacter_eq_one_of_adjoint_det_sq
    (hG : Smooth G.X.hom)
    (hdet : ∀ g : G.affinePoints A₀, (LinearMap.det (adjoint G K g)) ^ 2 = 1)
    (g : G.affinePoints A₀) : modularCharacter g = 1 := by
  borelize (G.affinePoints A₀)
  have hle (h : G.affinePoints A₀) : modularCharacter h ≤ 1 := by
    apply modularCharacter_le_of_adjoint_ultrametric G hG h 1
    intro d _ _ A hA
    exact additiveHaarChar_eq_one_of_det_sq_eq_one A (by rw [hA, hdet])
  refine le_antisymm (hle g) ?_
  calc
    (1 : ℝ≥0) = modularCharacter (g * g⁻¹) := by rw [mul_inv_cancel, map_one]
    _ = modularCharacter g * modularCharacter g⁻¹ := map_mul _ _ _
    _ ≤ modularCharacter g * 1 := mul_le_mul_right (hle g⁻¹) _
    _ = modularCharacter g := mul_one _

omit [CompleteSpace K] [IsUltrametricDist K] [ProperSpace K] [SecondCountableTopology K]
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem affinePoints_fixed_iff
    {C : GroupScheme (Spec (CommRingCat.of K))} {f : G ⟶ G} {i : C ⟶ G}
    (hi : (endomorphismFixedSubgroup f).IsRepresentedBy i)
    {R : Type u} [CommRing R] [Algebra K R] (x : G.affinePoints (CommAlgCat.of K R)) :
    G.affinePointsTarget f (CommAlgCat.of K R) x = x ↔
      ∃ y : C.affinePoints (CommAlgCat.of K R),
        C.affinePointsTarget i (CommAlgCat.of K R) y = x := by
  change x ≫ f.hom.hom = x ↔ ∃ y, y ≫ i.hom.hom = x
  rw [← mem_endomorphismFixedSubgroup, ← hi.2, SubgroupFunctor.mem_range]

private def fixedPointsEquiv
    {C : GroupScheme (Spec (CommRingCat.of K))} [IsAffine C.X.left]
    {f : G ⟶ G} {i : C ⟶ G} [IsClosedImmersion i.hom.hom.left]
    (hi : (endomorphismFixedSubgroup f).IsRepresentedBy i)
    (S : Subgroup (G.affinePoints A₀))
    (hS : ∀ x : G.affinePoints A₀, x ∈ S ↔ G.affinePointsTarget f A₀ x = x) :
    C.affinePoints A₀ ≃ₜ* S := by
  let points := C.affinePointsTarget i A₀
  have hp := isClosedEmbedding_affinePointsTarget C G A₀ i
  let toS : C.affinePoints A₀ →* S := points.codRestrict S
    fun y => (hS _).mpr ((affinePoints_fixed_iff hi _).mpr ⟨y, rfl⟩)
  let e : C.affinePoints A₀ ≃* S := MulEquiv.ofBijective toS
    ⟨fun _ _ h => hp.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨z, hz⟩ := (affinePoints_fixed_iff hi _).mp ((hS _).mp y.property)
      exact ⟨z, Subtype.ext hz⟩⟩
  exact
    { e with
      continuous_toFun := hp.continuous.subtype_mk _
      continuous_invFun := hp.isEmbedding.isInducing.continuous_iff.mpr (by
        convert continuous_subtype_val (p := (· ∈ S)) using 1
        funext y
        exact congrArg Subtype.val (e.apply_symm_apply y)) }

private def fixedLieEquiv
    {C : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom C.X.hom]
    (f : G ≅ G) (i : C ⟶ G) (hi : (endomorphismFixedSubgroup f.hom).IsRepresentedBy i) :
    Additive (lieKernel C K) ≃ₗ[K] LinearMap.ker
      ((Lie.targetEquiv f K).toLinearMap - LinearMap.id) := by
  have : Mono i.hom.hom := hi.1
  let T := Lie.targetEquiv f K
  let W := LinearMap.ker (T.toLinearMap - LinearMap.id)
  have hFix (x : Additive (lieKernel G K)) :
      x ∈ W ↔ G.affinePointsTarget f.hom (CommAlgCat.of K (DualNumber K)) x.toMul.val =
        x.toMul.val := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact ⟨fun h => congrArg (fun z => z.toMul.val) h,
      fun h => Additive.toMul.injective (Subtype.ext h)⟩
  let jW : Additive (lieKernel C K) →ₗ[K] W :=
    (Lie.targetMapLinear i K).codRestrict W fun x =>
      (hFix _).mpr ((affinePoints_fixed_iff hi _).mpr ⟨x.toMul.val, rfl⟩)
  exact LinearEquiv.ofBijective jW
    ⟨fun _ _ h => Lie.targetMapLinear_injective i K (congrArg Subtype.val h), fun x => by
      obtain ⟨y, hy⟩ := (affinePoints_fixed_iff hi _).mp ((hFix _).mp x.property)
      have hmem : y ∈ lieKernel C K := (Lie.mem_lieKernel_comp_hom_iff i y).mp (by
        change C.affinePointsTarget i (CommAlgCat.of K (DualNumber K)) y ∈ lieKernel G K
        rw [hy]
        exact x.val.toMul.property)
      exact ⟨Additive.ofMul ⟨y, hmem⟩, Subtype.ext (Additive.toMul.injective (Subtype.ext hy))⟩⟩

set_option maxHeartbeats 650000 in
private theorem det_adjoint_sq_fixedSubgroup
    {C : GroupScheme (Spec (CommRingCat.of K))} [IsAffine C.X.left]
    [IsAffineHom C.X.hom] [LocallyOfFiniteType C.X.hom]
    (f : G ≅ G) (i : C ⟶ G) (hi : (endomorphismFixedSubgroup f.hom).IsRepresentedBy i)
    {B : LinearMap.BilinForm K (Additive (lieKernel G K))} (hB : B.Nondegenerate)
    (hT : ∀ x y, B (Lie.targetEquiv f K x) (Lie.targetEquiv f K y) = B x y)
    (c : C.affinePoints A₀)
    (hAd : ∀ x y, B (adjoint G K (C.affinePointsTarget i A₀ c) x)
      (adjoint G K (C.affinePointsTarget i A₀ c) y) = B x y) :
    (LinearMap.det (adjoint C K c)) ^ 2 = 1 := by
  let T := Lie.targetEquiv f K
  let J := Lie.targetMapLinear i K
  let E := adjoint G K (C.affinePointsTarget i A₀ c)
  let u := fixedLieEquiv f i hi
  have hcomm (x : Additive (lieKernel G K)) : T (E x) = E (T x) := by
    change Lie.targetMapLinear f.hom K (adjoint G K (C.affinePointsTarget i A₀ c) x) = _
    rw [lieKernelHomLinear_adjoint]
    exact congrArg (fun z => adjoint G K z (T x)) ((affinePoints_fixed_iff hi _).mpr ⟨c, rfl⟩)
  have hu (x : Additive (lieKernel C K)) :
      (u (adjoint C K c x)).val = E (u x).val := by
    change J (adjoint C K c x) = E (J x)
    exact lieKernelHomLinear_adjoint i c x
  exact Langlands.BaseChange.Unitary.det_sq_eq_one_of_equiv_fixed
    hB T hT E hAd hcomm u (adjoint C K c) hu

/-- The rational fixed subgroup of an automorphism is unimodular if its
differential and the fixed points' adjoint actions preserve a common
nondegenerate pairing on the ambient Lie algebra. -/
theorem modularCharacter_eq_one_of_fixedSubgroup_pairing [CharZero K]
    (f : G ≅ G)
    (S : Subgroup (G.affinePoints A₀)) [LocallyCompactSpace S]
    (hS : ∀ x : G.affinePoints A₀, x ∈ S ↔ G.affinePointsTarget f.hom A₀ x = x)
    {B : LinearMap.BilinForm K (Additive (lieKernel G K))} (hB : B.Nondegenerate)
    (hT : ∀ x y, B (Lie.targetEquiv f K x) (Lie.targetEquiv f K y) = B x y)
    (hAd : ∀ g : S, ∀ x y, B (adjoint G K g.val x) (adjoint G K g.val y) = B x y)
    (s : S) : modularCharacter s = 1 := by
  obtain ⟨C, i, hi, hic⟩ := endomorphismFixedSubgroup_isClosedRepresentable f.hom
  have : IsClosedImmersion i.hom.hom.left := hic
  have : IsAffineHom C.X.hom := by rw [← Over.w i.hom.hom]; infer_instance
  have : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
  have : LocallyOfFiniteType C.X.hom := by rw [← Over.w i.hom.hom]; infer_instance
  have hC : Smooth C.X.hom := affineCartierSmooth K C inferInstance inferInstance
  let e := fixedPointsEquiv hi S hS
  have hdet (c : C.affinePoints A₀) : (LinearMap.det (adjoint C K c)) ^ 2 = 1 := by
    exact det_adjoint_sq_fixedSubgroup f i hi hB hT c (hAd (e c))
  simpa only [e.apply_symm_apply] using
    (modularCharacter_continuousMulEquiv e (e.symm s)).trans
      (modularCharacter_eq_one_of_adjoint_det_sq hC hdet (e.symm s))

end Langlands.GroupScheme
