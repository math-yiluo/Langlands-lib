import Langlands.Endoscopy.GeometricTransfer.SemisimpleSupport
import Langlands.Endoscopy.GeometricTransfer.MeasuredKernel

/-! # Transfer of distributions over prescribed semisimple sets -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped TensorProduct CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily

open GeometricTransfer HaarLine Langlands.GroupScheme
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Z : LocalFamily.{u,w} F)

/-- Support sets downstairs, including the spaces used for Levi induction. -/
structure SemisimpleSets where
  source : Set (rationalPoints Z.X.G)
  stable : ∀ i, Set (rationalPoints (Z.Y i).H)
  auxiliary : ∀ e r, Set (rationalPoints (Z.auxiliary e r).H)

variable {Z} {T : Type z} [TopologicalSpace T]
namespace SemisimpleSets
open GeometricParameters

variable (O : Z.SemisimpleSets) (P : Z.GeometricParameters T) (S : Set T)

/-- The parameter need only detect membership on semisimple points. -/
structure Realizes : Prop where
  sourceJordan : JordanParameter Z.X.α P.source.value
  stableJordan : ∀ i, JordanParameter (Z.Y i).θ (P.stable i).value
  auxiliaryJordan : ∀ e r, JordanParameter (Z.auxiliary e r).θ (P.auxiliary e r).value
  sourceReps : Nonempty (OrbitRepresentatives Z.X.α O.source)
  stableReps : ∀ i, Nonempty (OrbitRepresentatives (Z.Y i).θ (O.stable i))
  auxiliaryReps : ∀ e r, Nonempty (OrbitRepresentatives (Z.auxiliary e r).θ (O.auxiliary e r))
  source_mem : ∀ s, TwistedSemisimple Z.X.α s → (s ∈ O.source ↔ P.source.value s ∈ S)
  stable_mem : ∀ i s, TwistedSemisimple (Z.Y i).θ s →
    (s ∈ O.stable i ↔ (P.stable i).value s ∈ S)
  auxiliary_mem : ∀ e r s, TwistedSemisimple (Z.auxiliary e r).θ s →
    (s ∈ O.auxiliary e r ↔ (P.auxiliary e r).value s ∈ S)

variable [CharZero F] (laws : DescentLaws.{u})

abbrev MeasuredSource := sourceOver Z.X O.source ⊗[ℂ] DualMes (rationalPoints Z.X.G)

abbrev MeasuredFamily :=
  ∀ e : (Z.diagram laws).E, stableOver (Z.upper e) (O.stable (Z.top e))
    ⊗[ℂ] DualMes (rationalPoints (Z.upper e).H)

def equationSet (k : (Z.diagram laws).Equation) :
    Set (rationalPoints (equationTarget laws k).H) :=
  match k with
  | .irrelevant e r => O.auxiliary e r
  | .fixedPart i _ => O.stable i
  | .common i _ _ => O.stable i

abbrev MeasuredLevi (k : (Z.diagram laws).Equation) :=
  stableOver (equationTarget laws k) (O.equationSet laws k) ⊗[ℂ]
    DualMes (rationalPoints (equationTarget laws k).H)

variable {O P S}
namespace Realizes
variable (h : O.Realizes P S)

include h in
omit [CharZero F] in
theorem source_eq : sourceOver Z.X O.source = (sourceTests Z.X.d P.source).supported S :=
  sourceOver_eq _ _ h.sourceJordan h.sourceReps.some h.source_mem

include h in
omit [CharZero F] in
theorem stable_eq (i : Z.Plus) :
    stableOver (Z.Y i) (O.stable i) = (stableTests (Z.Y i).s (P.stable i)).supported S :=
  stableOver_eq _ _ (h.stableJordan i) (h.stableReps i).some (h.stable_mem i)

include h in
omit [CharZero F] in
theorem auxiliary_eq (e : Z.Ell) (r : Z.Irrelevant e) :
    stableOver (Z.auxiliary e r) (O.auxiliary e r) =
      (stableTests (Z.auxiliary e r).s (P.auxiliary e r)).supported S :=
  stableOver_eq _ _ (h.auxiliaryJordan e r) (h.auxiliaryReps e r).some (h.auxiliary_mem e r)

def sourceCoord : O.MeasuredSource ≃ₗ[ℂ]
    (sourceTests Z.X.d P.source).supported S ⊗[ℂ] DualMes (rationalPoints Z.X.G) :=
  (distCoord Z.X.D.dg _).trans ((LinearEquiv.ofEq _ _ h.source_eq).trans
    (distCoord Z.X.D.dg _).symm)

def familyCoord : O.MeasuredFamily laws ≃ₗ[ℂ] P.MeasuredFamily laws S :=
  LinearEquiv.piCongrRight fun e =>
    (distCoord (Z.upper e).S.dg _).trans ((LinearEquiv.ofEq _ _ (h.stable_eq (Z.top e))).trans
      (distCoord (Z.upper e).S.dg _).symm)

def leviCoord (k : (Z.diagram laws).Equation) :
    O.MeasuredLevi laws k ≃ₗ[ℂ] ((P.cuts laws).equationCuts k).supported S ⊗[ℂ]
      DualMes (rationalPoints (equationTarget laws k).H) := by
  cases k with
  | irrelevant e r =>
    exact TensorProduct.congr (LinearEquiv.ofEq _ _ (h.auxiliary_eq e r)) (LinearEquiv.refl ℂ _)
  | fixedPart i a =>
    exact TensorProduct.congr (LinearEquiv.ofEq _ _ (h.stable_eq i)) (LinearEquiv.refl ℂ _)
  | common i a b =>
    exact TensorProduct.congr (LinearEquiv.ofEq _ _ (h.stable_eq i)) (LinearEquiv.refl ℂ _)

variable [ZeroDimensionalSpace T] [T2Space T] [Fintype (Z.diagram laws).E]
    (hS : S.Finite) {L : (Z.diagram laws).source.Q →ₗ[ℂ] (Z.diagram laws).Elliptic}
    (hL : (Z.diagram laws).Transfers (Z.rows laws) L)

/-- The measured transfer on the geometric spaces over the given semisimple sets. -/
def transferGeom : O.MeasuredFamily laws →ₗ[ℂ] O.MeasuredSource :=
  h.sourceCoord.symm.toLinearMap.comp
    ((P.supportedTransfer laws hL hS).comp (h.familyCoord laws).toLinearMap)

theorem transferGeom_surjective (inj : Function.Injective L) :
    Function.Surjective (h.transferGeom laws hS hL) :=
  h.sourceCoord.symm.surjective.comp
    ((P.supportedTransfer_surjective laws hL hS inj).comp (h.familyCoord laws).surjective)

theorem transferGeom_pairing (d : O.MeasuredFamily laws)
    (x : Z.X.tests.Q ⊗[ℂ] Mes (rationalPoints Z.X.G)) :
    pairing Z.X.D.dg (sourceOver Z.X O.source).subtype (h.transferGeom laws hS hL d) x =
      ∑ e : (Z.diagram laws).E,
        pairing (Z.upper e).S.dg (stableOver (Z.upper e) (O.stable (Z.top e))).subtype (d e)
          (measuredTests laws L e x) := by
  refine Eq.trans ?_ ((P.supportedTransfer_pairing laws hL hS (h.familyCoord laws d) x).trans ?_)
  · change (distCoord Z.X.D.dg _ (h.transferGeom laws hS hL d)).val (testCoord Z.X.D.dg _ x) =
      (distCoord Z.X.D.dg _ (P.supportedTransfer laws hL hS (h.familyCoord laws d))).val
        (testCoord Z.X.D.dg _ x)
    simp only [transferGeom, sourceCoord, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
    rfl
  · refine Finset.sum_congr rfl fun e _ => ?_
    change (distCoord (Z.upper e).S.dg _ (h.familyCoord laws d e)).val
      (testCoord (Z.upper e).S.dg _ (measuredTests laws L e x)) =
      (distCoord (Z.upper e).S.dg _ (d e)).val (testCoord (Z.upper e).S.dg _ (measuredTests laws L e x))
    let a := (LinearEquiv.ofEq _ _ (h.stable_eq (Z.top e)))
      (distCoord (Z.upper e).S.dg _ (d e))
    exact congrArg (fun b : (stableTests (Z.upper e).s (P.stable (Z.top e))).supported S =>
      b.val (testCoord (Z.upper e).S.dg _ (measuredTests laws L e x)))
      ((distCoord (Z.upper e).S.dg _).apply_symm_apply a)

/-- The pairing determines transfer independently of the chosen parameters and
representatives for the given semisimple sets. -/
theorem transferGeom_unique (R : O.MeasuredFamily laws →ₗ[ℂ] O.MeasuredSource)
    (hr : ∀ d x, pairing Z.X.D.dg (sourceOver Z.X O.source).subtype (R d) x =
      ∑ e : (Z.diagram laws).E,
        pairing (Z.upper e).S.dg (stableOver (Z.upper e) (O.stable (Z.top e))).subtype (d e)
          (measuredTests laws L e x)) : R = h.transferGeom laws hS hL := by
  apply LinearMap.ext
  intro d
  apply (distCoord Z.X.D.dg _).injective
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (testCoord Z.X.D.dg Z.X.tests.Q).surjective y
  exact (hr d x).trans (h.transferGeom_pairing laws hS hL d x).symm

variable [∀ i, Finite ((Z.diagram laws).aut i)]

def relation (k : (Z.diagram laws).Equation) :
    O.MeasuredLevi laws k →ₗ[ℂ] O.MeasuredFamily laws :=
  (h.familyCoord laws).symm.toLinearMap.comp
    ((P.relationMap laws hS k).comp (h.leviCoord laws k).toLinearMap)

theorem transferGeom_kernel [Finite (Z.diagram laws).Equation]
    (image : LinearMap.range L = (Z.diagram laws).projected) :
    LinearMap.ker (h.transferGeom laws hS hL) =
      ⨆ k, LinearMap.range (h.relation laws hS k) := by
  apply Submodule.map_injective_of_injective (h.familyCoord laws).injective
  rw [Submodule.map_iSup]
  refine Eq.trans ?_ ((P.supportedTransfer_kernel laws hL hS image).trans ?_)
  · apply le_antisymm
    · rintro _ ⟨d, hd, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply h.sourceCoord.symm.injective
      exact (LinearMap.mem_ker.mp hd).trans h.sourceCoord.symm.toLinearMap.map_zero.symm
    · intro a ha
      refine ⟨(h.familyCoord laws).symm a, LinearMap.mem_ker.mpr ?_,
        (h.familyCoord laws).apply_symm_apply _⟩
      exact (congrArg h.sourceCoord.symm
        ((congrArg (P.supportedTransfer laws hL hS) ((h.familyCoord laws).apply_symm_apply a)).trans
          (LinearMap.mem_ker.mp ha))).trans h.sourceCoord.symm.toLinearMap.map_zero
  · refine iSup_congr fun k => ?_
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      refine ⟨_, ⟨(h.leviCoord laws k).symm a, rfl⟩, ?_⟩
      simp only [relation, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨h.leviCoord laws k a, ?_⟩
      simp only [relation, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

include h hS in
theorem decomposition [Finite (Z.diagram laws).Equation]
    (sim : NonarchimedeanStatement (Z.diagram laws) (Z.rows laws)) :
    ∃ (L : (Z.diagram laws).source.Q →ₗ[ℂ] (Z.diagram laws).Elliptic)
      (hL : (Z.diagram laws).Transfers (Z.rows laws) L),
      Function.Surjective (h.transferGeom laws hS hL) ∧
        LinearMap.ker (h.transferGeom laws hS hL) =
          ⨆ k, LinearMap.range (h.relation laws hS k) := by
  obtain ⟨L, hL, _, inj, image, _⟩ := sim
  exact ⟨L, hL, h.transferGeom_surjective laws hS hL inj, h.transferGeom_kernel laws hS hL image⟩

end Realizes
end SemisimpleSets
end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
