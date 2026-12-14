import Langlands.BaseChange.Unitary.SimilitudeIntegralSlices
import Langlands.BaseChange.Unitary.SimilitudeRestrictedIntegralVariables

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency.types false

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Shimura
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.FiniteUnitary
open Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped WithZero CategoryTheory.MonObj NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.BaseChange.Unitary
open private upper_algebra_entry upper_algebra_apply from
  Langlands.BaseChange.Unitary.SimilitudeRealizedComparisonNaturality
namespace SimilitudeIntegralDatum

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ} [NeZero n]
  {D : SimilitudeStableBaseChangeGlobalDatum k M L B n l} {v : Langlands.Global.FinitePlace k}
  (A : SimilitudeIntegralDatum D v)

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
attribute [local instance] completionCharZero integralPrime
local notation "σ" => D.involution.involution
local notation "F" => FiniteCompletion k v
local notation "O" => (adicCompletionIntegers k v).toSubring
open IntegralBasis Filter
attribute [local instance] upperScalarTopology upperCoefficientTopology upperPointTopology
local notation "T" => (F ⊗[k] L)
local notation "Z" => (F ⊗[k] M)
local instance cyclicTopology : TopologicalSpace (T) := moduleTopology (F) (T)
attribute [local instance] IntegralBasis.coefficientTopology

variable {d : ℕ} (a : Module.Basis (Fin d) k L)

variable (M v) in
/-- The extension basis defines an order and detects integral coefficients after
extending the completed CM centre. -/
structure ExtensionOrder where
  ring : Subring (T)
  basis : (ring : Set _) = lattice a (O)
  scalar : ∀ s : T, HasIntegralCoordinates a v s ↔ HasCompactPowers s
  coefficient : ∀ x : T ⊗[F] Z, HasCompactPowers x ↔ ∀ (i : Fin d) (w : FinitePlacesAbove M v),
    finiteTensorMap v (slice a v _ i x) w ∈ w.1.adicCompletionIntegers M

omit [NeZero n] in
include D in
theorem eventually_extensionOrder :
    ∀ᶠ u in cofinite, Nonempty (ExtensionOrder M u a) := by
  let : FiniteDimensional k M := .of_finrank_pos (by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two k M]; decide)
  filter_upwards [eventually_order a, eventually_compactPowers a,
    eventually_slices a (Module.finBasis k M) D.cmDisjoint] with u hu hs hc
  obtain ⟨U, hU, _⟩ := hu
  exact ⟨⟨U, hU, hs, hc⟩⟩

variable (E : UnramifiedSimilitudeDatum.{0,0,0,0,0,0} (FiniteCompletion k v) n)
  (J : SimilitudeRealizationCharts A.prescribed E) (H : ExtensionOrder M v a)
local notation "R" => (SimilitudeRealizationCharts.atChart («F» := FiniteCompletion k v) A.prescribed E J A.q A.adj).localEquiv
local notation "Q" => realizedUpperAdjointChart A.prescribed A.q
local notation "P" => restrictedPointsEquiv (L := L) D.basis (σ) (F)
local notation "C" => J
local notation "ψ" => realizedUpperMatrixComparison A.prescribed E (C).α (C).β (C).e
  (C).continuous (C).continuous_symm (C).scalar (C).conjugation (C).upperScalar A.q A.adj
local notation "ζ" => realizedUpperCoefficient A.prescribed E (C).α (C).β (C).e
  (C).scalar (C).upperScalar
omit [NeZero n] in
theorem slice_chart (x : T ⊗[k] B) (r : Fin d) (i j : Fin n) :
    slice a v (Z) r ((Q) x i j) =
      A.q (slice a v _ r (AlgebraInvolution.baseChangeTowerEquiv k (F) (T) B x)) i j := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    erw [map_add (Q), Matrix.add_apply, map_add, hx, hy, map_add, map_add, map_add, Matrix.add_apply]
  | tmul s b =>
    erw [realizedUpperAdjointChart_tmul, AlgebraInvolution.baseChangeTowerEquiv_tmul,
      slice_tmul, slice_tmul, map_smul, Matrix.smul_apply]
    rfl

omit [NeZero n] in
theorem upper_coordinates (x : T ⊗[k] B) :
    x ∈ lattice D.basis H.ring ↔ ∀ i j : Fin n, HasCompactPowers ((Q) x i j) := by
  let y := AlgebraInvolution.baseChangeTowerEquiv k (F) (T) B x
  have hy : x ∈ lattice D.basis H.ring ↔
      ∀ r : Fin d, HasIntegralCoordinates D.basis v (slice a v _ r y) := by
    change (∀ i, (D.basis.baseChange (T)).repr x i ∈ (H.ring : Set _)) ↔ _
    rw [H.basis]
    constructor
    · intro h r j
      erw [slice_repr a v D.basis x r j]
      exact h j r
    · intro h j r
      rw [← slice_repr a v D.basis x r j]
      exact h r j
  rw [hy]
  constructor
  · intro h i j
    apply (H.coefficient _).mpr
    intro r w
    rw [slice_chart]
    exact (A.integral _).mp (h r) i j w
  · intro h r
    apply (A.integral _).mpr
    intro i j w
    have hw := (H.coefficient _).mp (h i j) r w
    rw [slice_chart] at hw
    exact hw

omit [NeZero n] in
private theorem restricted_eq (U : SimilitudeStableBaseChangeGlobalDatum k M L B n l)
    (p : PlaceGroupPoints k (restrictedSimilitudeGroup U.basis U.involution.involution L)
      (.inr U.v₀)) :
    restrictedPointsEquiv (L := L) U.basis U.involution.involution (FiniteCompletion k U.v₀) p =
      affinePointsEquiv U.basis U.involution.involution
        (CommAlgCat.of k (FiniteCompletion k U.v₀ ⊗[k] L)) (realizedRestrictedPointsHomeomorph U p) := by
  let K := FiniteCompletion k U.v₀
  let G := globalSimilitudeGroup U.basis U.involution.involution
  let p' := Langlands.GroupScheme.AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of k K) p
  let t := (Algebra.TensorProduct.comm k L K).toAlgHom
  rw [realizedRestrictedPointsHomeomorph_apply]
  change U.involution.involution.pointsMap t (affinePointsEquiv U.basis U.involution.involution
    (CommAlgCat.of k (L ⊗[k] K)) p') = _
  exact (affinePointsEquiv_naturality U.basis U.involution.involution (CommAlgCat.ofHom t) p').symm

private theorem upper_point_aux (U : SimilitudeStableBaseChangeGlobalDatum k M L B n l)
    {K : Type} [Field K] [CharZero K] [TopologicalSpace K] [ValuativeRel K]
    [IsNonarchimedeanLocalField K] (Y : UnramifiedSimilitudeDatum.{0,0,0,0,0,0} K n)
    (W : SimilitudeRealizationCharts U Y)
    (q : LocalAlgebra k B U.v₀ ≃ₐ[FiniteCompletion k U.v₀] Matrix (Fin n) (Fin n) (LocalCenter k M U.v₀))
    (hq : ∀ x, q (localInvolution U.involution U.v₀ x) =
      maxWittAdjoint (localConjugation k M U.v₀) n (q x)) (x : Y.upper.G) :
    restrictedPointsEquiv (L := L) U.basis U.involution.involution (FiniteCompletion k U.v₀)
      ((SimilitudeRealizationCharts.atChart U Y W q hq).localEquiv.upper x) =
    realizedUpperMatrixComparison U Y W.α W.β W.e W.continuous W.continuous_symm W.scalar
      W.conjugation W.upperScalar q hq x :=
  (restricted_eq U ((SimilitudeRealizationCharts.atChart U Y W q hq).localEquiv.upper x)).trans
    (upper_algebra_apply U q Y W.α W.β W.e W.continuous W.continuous_symm
    W.scalar W.conjugation W.upperScalar hq x)

theorem upper_point (x : E.upper.G) : (P) ((R).upper x) = (ψ) x := by
  simpa only [prescribed] using! upper_point_aux A.prescribed E J A.q A.adj x

theorem upper_matrix (x : E.upper.G) :
    (((P) ((R).upper x)).val.1.val : T ⊗[k] B) ∈ lattice D.basis H.ring ↔
      ∀ i j : Fin n, HasCompactPowers (E.upper.linearMatrix x i j) := by
  rw [A.upper_coordinates a H, A.upper_point E J]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have he : (Q) (((ψ) x).val.1.val : T ⊗[k] B) i j = (ζ) (E.upper.linearMatrix x i j) :=
    upper_algebra_entry A.prescribed A.q E (C).α (C).β (C).e (C).continuous
      (C).continuous_symm (C).scalar (C).conjugation (C).upperScalar A.adj x i j
  erw [he]
  obtain ⟨hf, hg⟩ := realizedUpperCoefficient_continuous A.prescribed E (C).α (C).β
    (C).e (C).scalar (C).upperScalar (C).continuous (C).continuous_symm
  refine ⟨fun h => ?_, fun h => h.map (ζ).toMonoidHom hf⟩
  have hh : HasCompactPowers ((ζ).symm ((ζ) (E.upper.linearMatrix x i j))) :=
    h.map (ζ).symm.toMonoidHom hg
  rwa [RingEquiv.symm_apply_apply] at hh

include H in
/-- The integral restricted variables cut out the hyperspecial group upstairs. -/
theorem upper_level (x : E.upper.G) :
    (R).upper x ∈ similitudeRestrictedIntegralVariables D.basis (σ) a v ↔
      x ∈ E.upper.K.subgroup := by
  change (∀ i, (σ).similitudeValues D.basis ((P) ((R).upper x)) i ∈ lattice a (O)) ↔ _
  rw [← H.basis]
  refine values_iff_level D.basis (σ) E.upper H.ring
    ((P).toMonoidHom.comp (R).upper.toMonoidHom) (A.upper_matrix a E J H) ?_ x
  intro g hg
  change ((P) ((R).upper g)).val.2.val ∈ (H.ring : Set _)
  rw [A.upper_point E J, H.basis]
  change HasIntegralCoordinates a v ((C).e (E.upper.multiplier g).val)
  exact (H.scalar _).mpr (hg.map (C).e.toMonoidHom
    (realizedUpperScalar_continuous A.prescribed E (C).α (C).e (C).upperScalar
      (C).continuous (C).continuous_symm).1)

end SimilitudeIntegralDatum
end Langlands.BaseChange.Unitary
