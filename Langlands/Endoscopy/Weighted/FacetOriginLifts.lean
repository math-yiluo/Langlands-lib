import Langlands.Endoscopy.Weighted.FacetOriginReduction
import Langlands.Endoscopy.Weighted.SeparableLatticeStabilizer
import Langlands.Endoscopy.Weighted.TameStage
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction
import Langlands.GroupScheme.NormalQuotientReductiveGluing
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Mathlib.RingTheory.Nakayama

/-! # Simultaneous lifts of the tangent directions at a chart origin -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable IsLocalRing
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "κ" => ResidueField O
local notation "Ω" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

local instance affineExtension {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

namespace Chart

variable (C : Chart R P) (S : SplitChart R k)

/-- Change coefficients of a toral direction along a ring homomorphism. -/
def toralImage {L : Type*} [Field L] (f : O →+* L) (v : D.X →ₗ[ℤ] O) : ToralPoint D L :=
  f.toAddMonoidHom.toIntLinearMap.comp v

/-- View an integral tangent vector as a geometric tangent vector of the chart. -/
def genericVector (M : IntegralModel O K (extG C.G)) :
    M.LieModule →+ Additive (lieKernel C.G K) :=
  (Lie.kernelBaseChangeLinearEquiv F K C.G K).toAddEquiv.toAddMonoidHom.comp
    ((GenericLie.equiv O (extG C.G)).toAddEquiv.toAddMonoidHom.comp M.lieMap.toAddMonoidHom)

/-- A reductively descended model with a comparison on residue points and tangents.
Only the torus, its tangent directions and the individual root vectors are
required to lift with prescribed images on both fibres. -/
structure OriginLifts where
  model : IntegralModel O K (extG C.G)
  descent : HasReductiveDescent F model
  points : Lie.AffinePoints model.group κ ≃* GeometricLie.Points Ω S.G
  tangent : Additive (lieKernel model.group κ) ≃+ Additive (lieKernel S.G Ω)
  scalar (c : κ) (X) : tangent (c • X) = B.extensionIntegersResidue c • tangent X
  equivariant (g : Lie.AffinePoints model.group κ) (X) :
    tangent (adjoint model.group κ g X) = adjoint S.G Ω (points g) (tangent X)
  torus (f : D.X → O) (h0 : f 0 = 1) (hadd : ∀ χ ψ, f (χ + ψ) = f χ * f ψ) :
    ∃ (s : model.integralSections) (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
      (h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp Ω),
      model.integralPointMap s = sectionsEquiv C.G (C.point h) ∧
      (∀ χ, (Lie.characterValue (C.L.weight χ) h : K) = (f χ : K)) ∧
      points (Lie.affineMap model.group (Algebra.ofId O κ)
        (AffineWeil.sectionsCoeffEquiv O model.group s)) = S.point h' ∧
      ∀ χ, (Lie.characterValue (S.L.weight χ) h' : Ω) = B.integerResidue (f χ)
  toral (v : D.X →ₗ[ℤ] O) : ∃ Y : model.LieModule,
    C.genericVector model Y = C.expand (toralImage (D := D) (algebraMap O K) v, 0) ∧
    tangent (lieKernelMapLinear model.group (Algebra.ofId O κ) Y) =
      S.expand (toralImage (D := D) B.integerResidue v, 0)
  root (a : R) : ∃ Y : model.LieModule, C.genericVector model Y = C.root a ∧
    tangent (lieKernelMapLinear model.group (Algebra.ofId O κ) Y) = S.root a

end Chart

/-- Existence of simultaneous lifts for charts normalized by the same words. -/
def OriginLiftExistenceStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → ∀ S : SplitChart R k, S.NormalizedBy w → Nonempty (C.OriginLifts S)

namespace Chart.OriginLifts

variable {C : Chart R P} {S : SplitChart R k} (L : C.OriginLifts S)

theorem smooth : L.model.IsSmooth := by
  obtain ⟨G₀, hG₀, ⟨e⟩⟩ := L.descent
  exact (IsReductive.of_iso e.symm (hG₀.baseChange _)).smooth

/-- The reduction of an integral tangent vector in the split chart. -/
def specialVector : L.model.LieModule →+ Additive (lieKernel S.G Ω) :=
  L.tangent.toAddMonoidHom.comp
    (lieKernelMapLinear L.model.group (Algebra.ofId O κ)).toAddMonoidHom

theorem specialVector_smul (c : O) (Y : L.model.LieModule) :
    L.specialVector (c • Y) = B.integerResidue c • L.specialVector Y := by
  change L.tangent (lieKernelMapLinear L.model.group (Algebra.ofId O κ) (c • Y)) = _
  rw [map_smulₛₗ, L.scalar]
  rfl

theorem genericVector_smul (c : O) (Y : L.model.LieModule) :
    C.genericVector L.model (c • Y) = (c : K) • C.genericVector L.model Y := by
  change Lie.kernelBaseChangeLinearEquiv F K C.G K
    (GenericLie.equiv O (extG C.G) (L.model.lieMap (c • Y))) = _
  rw [map_smul, GenericLie.smul_def, map_smul, map_smul]
  rfl

theorem genericVector_injective : Function.Injective (C.genericVector L.model) :=
  (Lie.kernelBaseChangeLinearEquiv F K C.G K).injective.comp
    ((GenericLie.equiv O (extG C.G)).injective.comp L.model.lieMap_injective)

/-- The point comparison on the actual special fibre. -/
def special : rationalPoints L.model.specialFibre ≃* GeometricLie.Points Ω S.G :=
  ((AffineWeil.sectionsCoeffEquiv κ L.model.specialFibre).trans
    (Lie.affineBaseChangeEquiv O κ L.model.group κ)).trans L.points

theorem special_reduction (s : L.model.integralSections) :
    L.special (L.model.reduction s) =
      L.points (Lie.affineMap L.model.group (Algebra.ofId O κ)
        (AffineWeil.sectionsCoeffEquiv O L.model.group s)) := by
  apply congrArg L.points
  change Lie.affineBaseChangeEquiv O κ L.model.group κ
    (AffineWeil.sectionsCoeffEquiv κ L.model.specialFibre (L.model.reduction s)) = _
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left]
  refine (baseChangeSectionHom_fst (IntegralModel.residueBaseMap O) L.model.group s).trans ?_
  change algebraBaseMap O κ ≫ s.left =
    algebraBaseMap O κ ≫ (AffineWeil.sectionsCoeffEquiv O L.model.group s).left
  rw [AffineWeil.sectionsCoeffEquiv_left]

theorem specialVector_adjoint (s : L.model.integralSections) (Y : L.model.LieModule) :
    L.specialVector (adjoint L.model.group (CommRingCat.of O)
      (AffineWeil.sectionsCoeffEquiv O L.model.group s) Y) =
    adjoint S.G Ω (L.special (L.model.reduction s)) (L.specialVector Y) := by
  simp only [specialVector, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    LinearMap.toAddMonoidHom_coe, adjoint_naturality, L.equivariant, L.special_reduction]

theorem genericVector_adjoint (s : L.model.integralSections) (Y : L.model.LieModule) :
    C.genericVector L.model (adjoint L.model.group (CommRingCat.of O)
      (AffineWeil.sectionsCoeffEquiv O L.model.group s) Y) =
    adjoint C.G K ((sectionsEquiv C.G).symm (L.model.integralPointMap s))
      (C.genericVector L.model Y) := by
  change Lie.kernelBaseChangeLinearEquiv F K C.G K
    (GenericLie.equiv O (extG C.G) (L.model.lieMap (adjoint _ _ _ Y))) = _
  rw [L.model.lieMap_adjoint, GenericLie.adjoint_apply, LinearEquiv.apply_symm_apply,
    Lie.kernelBaseChangeLinearEquiv_adjoint]
  rfl

local instance rootsFinite : Fintype R := Fintype.ofFinite R

/-- Assemble the individual lifts using the same integral coefficients on both fibres. -/
theorem lift (v : D.X →ₗ[ℤ] O) (z : R → O) :
    ∃ Y : L.model.LieModule,
      C.genericVector L.model Y =
        C.expand (toralImage (D := D) (algebraMap O K) v, fun a => (z a : K)) ∧
      L.specialVector Y =
        S.expand (toralImage (D := D) B.integerResidue v, fun a => B.integerResidue (z a)) := by
  obtain ⟨T, hT, hT'⟩ := L.toral v
  choose U hU hU' using L.root
  change L.specialVector T = _ at hT'
  change ∀ a, L.specialVector (U a) = _ at hU'
  refine ⟨T + ∑ a, z a • U a, ?_, ?_⟩
  · rw [map_add, hT, map_sum]
    simp only [L.genericVector_smul, hU]
    have h := C.roots (fun a => (z a : K))
    change C.expand _ = ∑ a, (z a : K) • C.root a at h
    rw [← h, ← map_add]
    simp
  · rw [map_add, hT', map_sum]
    simp only [L.specialVector_smul, hU']
    have h := S.roots (fun a => B.integerResidue (z a))
    change S.expand _ = ∑ a, B.integerResidue (z a) • S.root a at h
    rw [← h, ← map_add]
    simp

private theorem bound_iff (X : Additive (lieKernel C.G K)) :
    C.splitBound 0 0 X ↔
      (∀ χ, (C.expand.symm X).1 χ ∈ O) ∧ ∀ a, (C.expand.symm X).2 a ∈ O := by
  simp only [splitBound, rootDepth, LinearMap.zero_apply, sub_zero, Rat.cast_zero,
    WithTop.coe_zero, mem_sepClosureIntegers_iff_addValuation]

/-- Those integral tangent vectors whose generic chart coordinates are integral. -/
private def bounded : Submodule O L.model.LieModule where
  carrier := {Y | C.splitBound 0 0 (C.genericVector L.model Y)}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, bound_iff, map_zero, map_zero]
    exact ⟨fun _ => (O).zero_mem, fun _ => (O).zero_mem⟩
  add_mem' := by
    intro Y Z hY hZ
    rw [Set.mem_ofPred_eq, bound_iff] at hY hZ ⊢
    rw [map_add, map_add]
    exact ⟨fun χ => (O).add_mem _ _ (hY.1 χ) (hZ.1 χ),
      fun a => (O).add_mem _ _ (hY.2 a) (hZ.2 a)⟩
  smul_mem' := by
    intro c Y hY
    rw [Set.mem_ofPred_eq, bound_iff] at hY ⊢
    rw [L.genericVector_smul, map_smul]
    exact ⟨fun χ => (O).mul_mem _ _ c.property (hY.1 χ),
      fun a => (O).mul_mem _ _ c.property (hY.2 a)⟩

private theorem bounded_lift (X : Additive (lieKernel S.G Ω)) :
    ∃ Y ∈ L.bounded, L.specialVector Y = X := by
  obtain ⟨⟨v, z⟩, rfl⟩ := S.expand.surjective X
  have hs : Function.Surjective B.integerResidue :=
    B.extensionIntegersResidue.surjective.comp residue_surjective
  obtain ⟨w, hw⟩ := Module.projective_lifting_property
    B.integerResidue.toAddMonoidHom.toIntLinearMap v hs
  choose t ht using fun a => hs (z a)
  obtain ⟨Y, hY, hY'⟩ := L.lift w t
  refine ⟨Y, ?_, ?_⟩
  · change C.splitBound 0 0 (C.genericVector L.model Y)
    rw [bound_iff, hY, LinearEquiv.symm_apply_apply]
    exact ⟨fun χ => (w χ).property, fun a => (t a).property⟩
  · rw [hY', show toralImage (D := D) B.integerResidue w = v from hw, funext ht]

/-- The simultaneous lifts exhaust residue tangents. Nakayama then gives
integrality of the coordinates on the whole Lie module. -/
theorem bound (Y : L.model.LieModule) :
    C.splitBound 0 0 (C.genericVector L.model Y) := by
  let : Smooth L.model.group.X.hom := L.smooth
  let : Module.Finite O L.model.LieModule := Lie.finite_lieKernel_of_smooth L.model.group
  suffices (⊤ : Submodule O L.model.LieModule) ≤ L.bounded from this (Submodule.mem_top (x := Y))
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top)
    (maximalIdeal_le_jacobson _) ?_
  intro Z _
  obtain ⟨V, hV, he⟩ := L.bounded_lift (L.specialVector Z)
  have he' : L.model.lieReduction V = L.model.lieReduction Z :=
    congrArg L.model.residueLieEquiv (L.tangent.injective he)
  refine Submodule.mem_sup.mpr ⟨V, hV, Z - V, ?_, by abel⟩
  rw [← IntegralModel.ker_lieReduction L.smooth, LinearMap.mem_ker, map_sub, he', sub_self]

private theorem lift_of_bound (X : Additive (lieKernel C.G K)) (hX : C.splitBound 0 0 X) :
    ∃ Y : L.model.LieModule, C.genericVector L.model Y = X ∧
      ∀ z, B.ReducesCoords (C.expand.symm X) z → L.specialVector Y = S.expand z := by
  rw [bound_iff] at hX
  let v : D.X →ₗ[ℤ] O :=
    { toFun := fun χ => ⟨(C.expand.symm X).1 χ, hX.1 χ⟩
      map_add' := fun χ ψ => Subtype.ext (map_add (C.expand.symm X).1 χ ψ)
      map_smul' := fun n χ => Subtype.ext (map_smul (C.expand.symm X).1 n χ) }
  let t : R → O := fun a => ⟨(C.expand.symm X).2 a, hX.2 a⟩
  obtain ⟨Y, hY, hY'⟩ := L.lift v t
  refine ⟨Y, hY.trans (C.expand.apply_symm_apply X), ?_⟩
  intro z hz
  rw [hY']
  apply congrArg S.expand
  refine Prod.ext (LinearMap.ext fun χ => ?_) (funext fun a => ?_)
  · obtain ⟨_, he⟩ := hz.1 χ
    exact he
  · obtain ⟨_, he⟩ := hz.2 a
    exact he

theorem lattice (X : Additive (lieKernel C.G K)) :
    (Lie.kernelBaseChangeLinearEquiv F K C.G K).symm X ∈ L.model.lieLattice ↔
      C.splitBound 0 0 X := by
  rw [IntegralModel.mem_lieLattice]
  constructor
  · rintro ⟨Y, hY⟩
    have he : C.genericVector L.model Y = X :=
      (Lie.kernelBaseChangeLinearEquiv F K C.G K).eq_symm_apply.mp hY
    rw [← he]
    exact L.bound Y
  · intro hX
    obtain ⟨Y, hY, _⟩ := L.lift_of_bound X hX
    exact ⟨Y, (Lie.kernelBaseChangeLinearEquiv F K C.G K).eq_symm_apply.mpr hY⟩

theorem specialVector_eq (Y : L.model.LieModule) (z : Residues R k)
    (hz : B.ReducesCoords (C.expand.symm (C.genericVector L.model Y)) z) :
    L.specialVector Y = S.expand z := by
  obtain ⟨Z, hZ, hZ'⟩ := L.lift_of_bound _ (L.bound Y)
  obtain rfl := L.genericVector_injective hZ
  exact hZ' z hz

theorem adjoint_reduction (s : L.model.integralSections)
    (X : Additive (lieKernel C.G K)) (z z' : Residues R k)
    (hz : B.ReducesCoords (C.expand.symm X) z)
    (hz' : B.ReducesCoords (C.expand.symm
      (adjoint C.G K ((sectionsEquiv C.G).symm (L.model.integralPointMap s)) X)) z') :
    S.expand z' = adjoint S.G Ω (L.special (L.model.reduction s)) (S.expand z) := by
  have hX : C.splitBound 0 0 X := (bound_iff _).mpr
    ⟨fun χ => (hz.1 χ).choose, fun a => (hz.2 a).choose⟩
  obtain ⟨Y, rfl, _⟩ := L.lift_of_bound X hX
  rw [← L.genericVector_adjoint] at hz'
  rw [← L.specialVector_eq _ _ hz', L.specialVector_adjoint, L.specialVector_eq _ _ hz]

/-- Transport the intrinsic integral-point criterion through the generic Lie comparison. -/
theorem mem_integralPoints (hs : SeparableLatticeStabilizerStatement.{u})
    (s : rationalPoints (extG C.G)) :
    s ∈ L.model.integralPoints ↔
      (∀ χ : rationalCharacters (extG C.G), ((rationalCharacterEval χ s : Kˣ) : K) ∈ O) ∧
      ∀ X, C.splitBound 0 0 (adjoint C.G K ((sectionsEquiv C.G).symm s) X) ↔
        C.splitBound 0 0 X := by
  rw [hs F L.model L.descent s]
  refine and_congr Iff.rfl ?_
  let e := (GenericLie.equiv O (extG C.G)).trans (Lie.kernelBaseChangeLinearEquiv F K C.G K)
  rw [e.surjective.forall]
  refine forall_congr' fun Y => ?_
  have he : adjoint C.G K ((sectionsEquiv C.G).symm s) (e Y) =
      e (GenericLie.adjoint O s Y) :=
    (Lie.kernelBaseChangeLinearEquiv_adjoint F K C.G
      (AffineWeil.sectionsCoeffEquiv K (extG C.G) s) (GenericLie.equiv O (extG C.G) Y)).symm
  have hY (Z : GenericLie O (extG C.G)) :
      Z ∈ L.model.lieLattice ↔ C.splitBound 0 0 (e Z) := by
    rw [← L.lattice]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  rw [he, ← hY, ← hY]

theorem torus_reduction (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (hh : ∀ χ, (Lie.characterValue (C.L.weight χ) h : K) ∈ O) :
    ∃ (s : L.model.integralSections)
      (h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp Ω),
      L.model.integralPointMap s = sectionsEquiv C.G (C.point h) ∧
      (∀ χ, B.ReducesTo (Lie.characterValue (C.L.weight χ) h : K)
        (Lie.characterValue (S.L.weight χ) h' : Ω)) ∧
      L.special (L.model.reduction s) = S.point h' := by
  let f : D.X → O := fun χ => ⟨_, hh χ⟩
  have h0 : f 0 = 1 := by
    apply Subtype.ext
    change (Lie.characterValue (C.L.weight 0) h : K) = 1
    rw [map_zero, Lie.characterValue_zero]
    rfl
  have hadd (χ ψ : D.X) : f (χ + ψ) = f χ * f ψ := by
    apply Subtype.ext
    change (Lie.characterValue (C.L.weight (χ + ψ)) h : K) =
      ((Lie.characterValue (C.L.weight χ) h * Lie.characterValue (C.L.weight ψ) h : Kˣ) : K)
    apply congrArg (Units.val : Kˣ → K)
    rw [map_add]
    unfold Lie.characterValue
    rw [← map_mul]
    exact congrArg _ (comp_groupHom_add h _ _)
  obtain ⟨s, g, h', hs, hg, hs', hh'⟩ := L.torus f h0 hadd
  have he : g = h := by
    apply EquivariantCharacterValueDescent.eq_of_characterValue_eq C.p.isSplitTorus
    intro ψ
    obtain ⟨χ, rfl⟩ := C.L.weight.surjective ψ
    exact Units.ext (hg χ)
  rw [he] at hs
  exact ⟨s, h', hs, fun χ => ⟨hh χ, (hh' χ).symm⟩, (L.special_reduction s).trans hs'⟩

/-- Construct the origin model from the lifts and the intrinsic stabilizer criterion. -/
def originModel (hs : SeparableLatticeStabilizerStatement.{u}) : C.OriginModel S where
  model := L.model
  smooth := L.smooth
  special := L.special
  lattice := L.lattice
  mem_integralPoints := L.mem_integralPoints hs
  torus := L.torus_reduction
  adjoint := L.adjoint_reduction

end Chart.OriginLifts

/-- Reduction of origin model existence to the simultaneous lifts and the
intrinsic integral-point test. -/
theorem originModelExistence_of_lifts (hl : OriginLiftExistenceStatement.{i,x,y,r,u})
    (hs : SeparableLatticeStabilizerStatement.{u}) : OriginModelExistenceStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w N hp hr hC S hS
  obtain ⟨L⟩ := hl hp hr hC S hS
  exact ⟨L.originModel hs⟩

end Langlands.Endoscopy.Weighted.Facet
