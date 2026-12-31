import Langlands.Stabilization.Geometric.ParametricLevels
import Langlands.AlgebraicGeometry.AlgebraicSpace.HenselianChartIntegralPointsClosedProof
import Langlands.Global.FiniteCompletionLocalField

/-! # Open sets of integral parameters from an arithmetic model -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.Global.IntegralModelCompletions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

universe u

namespace Langlands.Global.UniformlyIntegralPoints

variable {F : Type u} [Field F] [NumberField F]
    {X : Over (Spec (CommRingCat.of F))} [IsAffine X.left]

/-- A generating set of coordinates suffices. The exceptional places for
the scalar coefficients of a given polynomial are allowed to depend on it. -/
theorem of_generators
    {P : ∀ v : FinitePlace F, Set (RingPoint F X (FiniteCompletion F v))}
    (s : Set (AffineCoordinateRing F X)) (hs : Algebra.adjoin F s = ⊤)
    (h : ∀ a ∈ s, ∀ᶠ v : FinitePlace F in cofinite, ∀ p ∈ P v,
      affineSchemePointEquiv F X (FiniteCompletion F v) p a ∈ v.adicCompletionIntegers F) :
    UniformlyIntegralPoints F X P := by
  intro a
  have ha : a ∈ Algebra.adjoin F s := by rw [hs]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c =>
    filter_upwards [(algebraMap F (FiniteAdeles F) c).2] with v hv p _
    change (affineSchemePointEquiv F X (FiniteCompletion F v) p).toAlgHom (algebraMap F (AffineCoordinateRing F X) c) ∈ _
    rw [AlgHom.commutes]
    exact hv
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with v h₁ h₂ p hp
    change (affineSchemePointEquiv F X (FiniteCompletion F v) p).toAlgHom (x + y) ∈ _
    rw [map_add]
    exact (v.adicCompletionIntegers F).add_mem _ _ (h₁ p hp) (h₂ p hp)
  | mul x y _ _ hx hy =>
    filter_upwards [hx, hy] with v h₁ h₂ p hp
    change (affineSchemePointEquiv F X (FiniteCompletion F v) p).toAlgHom (x * y) ∈ _
    rw [map_mul]
    exact (v.adicCompletionIntegers F).mul_mem _ _ (h₁ p hp) (h₂ p hp)

section Model

omit [NumberField F]

variable {R : Type u} [CommRing R] [Algebra R F]
    {Y : Over (Spec (CommRingCat.of R))} [IsAffine Y.left]
    (e : ringBaseChange R F Y ≅ X)

/-- Restriction of a regular function on the model to the chosen generic fibre. -/
def restriction : AffineCoordinateRing R Y →+* AffineCoordinateRing F X :=
  e.inv.left.appTop.hom.comp (pullback.fst Y.hom (Spec.algebraMap R F)).appTop.hom

theorem adjoin_restriction :
    Algebra.adjoin F (Set.range (restriction e)) = ⊤ := by
  let φ := (affineCoordinateAlgEquiv F e.symm).toAlgHom
  let f : AffineCoordinateRing R Y →+* AffineCoordinateRing F (ringBaseChange R F Y) :=
    (pullback.fst Y.hom (Spec.algebraMap R F)).appTop.hom
  have he : φ.range = ⊤ :=
    (AlgHom.range_eq_top φ).mpr (affineCoordinateAlgEquiv F e.symm).surjective
  have hr : Set.range (restriction e) = φ '' Set.range f := Set.range_comp φ f
  rw [hr, ← AlgHom.map_adjoin, show Algebra.adjoin F (Set.range f) = ⊤ from
    adjoin_range_baseChange_fst_eq_top R F Y, Algebra.map_top, he]

variable {K : Type u} [Field K] [Algebra R K] [Algebra F K] [IsScalarTower R F K]

private theorem eval_restriction (p : RingPoint F X K) (a : AffineCoordinateRing R Y) :
    affineSchemePointEquiv F X K p (restriction e a) =
      affineSchemePointEquiv R Y K ((ringPointBaseChangeEquiv R F K Y).symm (p ≫ e.inv)) a := by
  rw [HenselianUnitBall.affineSchemePointEquiv_apply,
    HenselianUnitBall.affineSchemePointEquiv_apply, ringPointBaseChangeEquiv_symm_left,
    Over.comp_left, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  rfl

variable [LocallyOfFiniteType Y.hom]

private theorem integral_iff (O : Subalgebra R K) (p : RingPoint F X K) :
    (∀ a ∈ integralPointTestSet R Y, affineSchemePointEquiv F X K p (restriction e a) ∈ O) ↔
      (ringPointBaseChangeEquiv R F K Y).symm (p ≫ e.inv) ∈
        Set.range (RingPoint.changeRing (X := Y) O.val) := by
  rw [mem_range_changeRing_subalgebra_iff_testSet]
  simp only [eval_restriction]

private theorem integral_nonempty (O : Subalgebra R K) (h : Nonempty (RingPoint R Y O)) :
    ∃ p : RingPoint F X K, ∀ a ∈ integralPointTestSet R Y,
      affineSchemePointEquiv F X K p (restriction e a) ∈ O := by
  obtain ⟨y⟩ := h
  let q := ringPointBaseChangeEquiv R F K Y (y.changeRing O.val)
  refine ⟨q ≫ e.hom, (integral_iff e O _).mpr ?_⟩
  rw [Category.assoc, e.hom_inv_id, Category.comp_id]
  exact ⟨y, ((ringPointBaseChangeEquiv R F K Y).symm_apply_apply _).symm⟩

private theorem integral_all (O : Subalgebra R K) (p : RingPoint F X K)
    (h : ∀ a ∈ integralPointTestSet R Y, affineSchemePointEquiv F X K p (restriction e a) ∈ O)
    (a : AffineCoordinateRing R Y) :
    affineSchemePointEquiv F X K p (restriction e a) ∈ O := by
  rw [eval_restriction]
  exact (mem_range_changeRing_subalgebra_iff R Y K O _).mp ((integral_iff e O p).mp h) a

end Model

section Arithmetic

variable (S : Finset (FinitePlace F))
    {Y : Over (Spec (CommRingCat.of ((S : Set (FinitePlace F)).integer F)))}
    [IsAffine Y.left] [LocallyOfFiniteType Y.hom]
    (e : ringBaseChange ((S : Set (FinitePlace F)).integer F) F Y ≅ X)

local instance valuation (v : FinitePlace F) : ValuativeRel (FiniteCompletion F v) :=
  FiniteCompletion.valuativeRel v

/-- Finitely many inequalities on the generic points test extension to the model
away from the inverted primes. -/
def parameterSet (v : FinitePlace F) : Set (RingPoint F X (FiniteCompletion F v)) :=
  {p | ∀ a ∈ integralPointTestSet ((S : Set (FinitePlace F)).integer F) Y,
    affineSchemePointEquiv F X (FiniteCompletion F v) p (restriction e a) ∈
      𝒪[FiniteCompletion F v]}

theorem isOpen_parameterSet (v : FinitePlace F) : IsOpen (parameterSet S e v) := by
  let : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
    FiniteCompletion.isNonarchimedeanLocalField v
  have h : parameterSet S e v =
      ⋂ a ∈ integralPointTestSet ((S : Set (FinitePlace F)).integer F) Y,
        (fun p : RingPoint F X (FiniteCompletion F v) =>
          affineSchemePointEquiv F X (FiniteCompletion F v) p (restriction e a)) ⁻¹'
          (𝒪[FiniteCompletion F v] : Set (FiniteCompletion F v)) := by
    ext p
    simp only [parameterSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
  rw [h]
  exact isOpen_biInter_finset fun a _ =>
    (Valuation.isOpen_integer (v := ValuativeRel.valuation (FiniteCompletion F v))).preimage
      ((AlgPoint.continuous_eval (restriction e a)).comp
        (affineSchemePointHomeomorph F X (FiniteCompletion F v)).continuous)

local instance completionAlgebra (v : FinitePlace F) :
    Algebra ((S : Set (FinitePlace F)).integer F) (FiniteCompletion F v) :=
  ((algebraMap F (FiniteCompletion F v)).comp
    (algebraMap ((S : Set (FinitePlace F)).integer F) F)).toAlgebra

local instance integerAction : SMul ((S : Set (FinitePlace F)).integer F) F :=
  (inferInstance : Algebra ((S : Set (FinitePlace F)).integer F) F).toSMul

local instance completionAction (v : FinitePlace F) :
    SMul ((S : Set (FinitePlace F)).integer F) (FiniteCompletion F v) :=
  (completionAlgebra S v).toSMul

local instance completionTower (v : FinitePlace F) :
    IsScalarTower ((S : Set (FinitePlace F)).integer F) F (FiniteCompletion F v) :=
  IsScalarTower.of_algebraMap_eq (R := (S : Set (FinitePlace F)).integer F)
    (S := F) (A := FiniteCompletion F v) fun _ => rfl

theorem nonempty_parameterSet (v : FinitePlace F) (hv : v ∉ S)
    (h : letI := (canonicalIntegerMap F S ⟨v, hv⟩).toAlgebra
         Nonempty (RingPoint ((S : Set (FinitePlace F)).integer F) Y ↥𝒪[FiniteCompletion F v])) :
    (parameterSet S e v).Nonempty :=
  integral_nonempty e (canonicalIntegerSubalgebra F S ⟨v, hv⟩) h

/-- The exceptional set may depend on the regular function, uniformly over
every local parameter in the open sets. -/
theorem uniform_parameterSet : UniformlyIntegralPoints F X (parameterSet S e) := by
  apply of_generators _ (adjoin_restriction e)
  rintro _ ⟨a, rfl⟩
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv p hp
  exact (FiniteCompletion.mem_canonicalIntegers_iff v _).mp
    (integral_all e (canonicalIntegerSubalgebra F S ⟨v, hv⟩) p hp a)

include e in
/-- Impose any local condition attainable in every nonempty open set, retaining
functionwise integrality almost everywhere. -/
theorem exists_parameters
    (hY : ∀ (v : FinitePlace F) (hv : v ∉ S),
      letI := (canonicalIntegerMap F S ⟨v, hv⟩).toAlgebra
      Nonempty (RingPoint ((S : Set (FinitePlace F)).integer F) Y ↥𝒪[FiniteCompletion F v]))
    (D : ∀ v : FinitePlace F, RingPoint F X (FiniteCompletion F v) → Prop)
    (hd : ∀ v : FinitePlace F, v ∉ S → ∀ W : Set (RingPoint F X (FiniteCompletion F v)),
      IsOpen W → W.Nonempty → ∃ x ∈ W, D v x) :
    ∃ t : ∀ v : FinitePlace F, v ∉ S → RingPoint F X (FiniteCompletion F v),
      (∀ v hv, D v (t v hv)) ∧
      ∀ a : Γ(X.left, ⊤), ∀ᶠ v : FinitePlace F in cofinite, ∀ hv : v ∉ S,
        affineSchemePointEquiv F X (FiniteCompletion F v) (t v hv) a ∈
          𝒪[FiniteCompletion F v] := by
  have h (v : FinitePlace F) (hv : v ∉ S) : ∃ x ∈ parameterSet S e v, D v x :=
    hd v hv _ (isOpen_parameterSet S e v) (nonempty_parameterSet S e v hv (hY v hv))
  refine ⟨fun v hv => (h v hv).choose, fun v hv => (h v hv).choose_spec.2, ?_⟩
  intro a
  filter_upwards [uniform_parameterSet S e a] with v hv hS
  exact (FiniteCompletion.mem_canonicalIntegers_iff v _).mpr
    (hv _ (h v hS).choose_spec.1)

end Arithmetic

end Langlands.Global.UniformlyIntegralPoints
