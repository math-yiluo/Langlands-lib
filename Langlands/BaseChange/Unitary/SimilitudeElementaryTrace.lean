import Langlands.BaseChange.Unitary.SimilitudeElementaryFunctions
import Langlands.BaseChange.Unitary.SimilitudeLocalTopology
import Langlands.Correspondence.UnramifiedNormalization
import Langlands.Geometry.Building.KPParahoric
import Langlands.Group.GL.BlockIwahoriDefinitions
import Langlands.Representation.Aubert.General.Parabolic
import Langlands.Representation.Jacquet.ElementaryTrace

/-! # Elementary traces and unramified principal series for local similitudes -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry MeasureTheory Topology
open Langlands.Aubert.General (IsSemidirectDecomposition)
open Langlands.Geometry.Building (ParahoricBuildingData)
open Langlands.GroupScheme (IsConnectedReductive rationalPoints)
open Langlands.Shimura (CompactOpenLevel)
open scoped BigOperators CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The actual block Levi normalizes the actual upper block radical. -/
theorem standardLevi_le_normalizer (P : StandardLeviShape C.unitary) :
    C.standardLevi P ≤ Subgroup.normalizer (C.standardRadical P : Set C.G) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro m hm x hx
  simp only [standardRadical, Subgroup.mem_comap, Subgroup.mem_pi] at hx ⊢
  intro w hw
  let f := (MulEquiv.piUnits.toMonoidHom.comp C.matrixUnit : C.G →* ∀ w, _)
  have he : f (m * x * m⁻¹) w = f m w * f x w * (f m w)⁻¹ := by
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply]
  change f (m * x * m⁻¹) w ∈ _
  rw [he]
  have hmw : f m w ∈ (P.blocks w).leviSubgroup (C.unitary.B w) :=
    (C.mem_standardLevi_iff P m).mp hm w
  exact (Subgroup.mem_normalizer_iff.mp
    ((P.blocks w).leviSubgroup_le_normalizer_unipotentSubgroup _ hmw) _) |>.mp (hx w hw)

namespace PositiveElementaryParameter

variable {C} {π : Sˣ} (p : C.PositiveElementaryParameter π)

private def blockUnits (w : C.unitary.W) (i : Fin (p.shape.blocks w).length) : (C.unitary.B w)ˣ :=
  let B := p.shape.blocks w
  let j := B.index i ⟨0, B.positive i⟩
  Units.map (((Pi.evalRingHom C.unitary.B w).comp C.scalar).toMonoidHom) (π ^ p.weight w j)

private theorem matrixUnit_eq_blockScalar (w : C.unitary.W) :
    MulEquiv.piUnits (C.matrixUnit p.t.val) w =
      (p.shape.blocks w).blockScalar (C.unitary.B w) (p.blockUnits w) := by
  let B := p.shape.blocks w
  apply Units.ext
  have hdiag : Matrix.IsDiag ((C.matrixUnit p.t.val).val w) := by
    intro i j hij
    exact congrFun ((C.mem_T_iff p.t.val).mp p.t.property hij) w
  change (C.matrixUnit p.t.val).val w = (B.blockScalar (C.unitary.B w) (p.blockUnits w)).val
  rw [← hdiag.diagonal_diag, B.coe_blockScalar]
  congr 1
  funext k
  let i := B.coordinateBlock k
  let j := B.index i ⟨0, B.positive i⟩
  have hj : B.coordinateBlock j = i := by
    change (B.indexEquiv.symm (B.indexEquiv ⟨i, ⟨0, B.positive i⟩⟩)).1 = i
    rw [Equiv.symm_apply_apply]
  have hweight : p.weight w k = p.weight w j :=
    (p.weight_eq_iff w k j).mpr hj.symm
  change C.linearMatrix p.t.val k k w = C.scalar ((π ^ p.weight w j : Sˣ) : S) w
  rw [p.diagonal, hweight]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- The parameter acts by a scalar on each Levi block, so it lies in the Levi centre. -/
def centralLevi : Subgroup.center (C.standardLevi p.shape) := by
  let t : C.standardLevi p.shape := ⟨p.t.val, (C.mem_standardLevi_iff _ _).mpr (fun w => by
    rw [p.matrixUnit_eq_blockScalar w]
    exact (p.shape.blocks w).blockScalar_mem_leviSubgroup _ _)⟩
  refine ⟨t, Subgroup.mem_center_iff.mpr ?_⟩
  intro m
  apply Subtype.ext
  apply C.matrixUnit_injective
  apply MulEquiv.piUnits.injective
  funext w
  change MulEquiv.piUnits (C.matrixUnit (m.val * t.val)) w =
    MulEquiv.piUnits (C.matrixUnit (t.val * m.val)) w
  simp only [map_mul, Pi.mul_apply]
  change _ * MulEquiv.piUnits (C.matrixUnit p.t.val) w =
    MulEquiv.piUnits (C.matrixUnit p.t.val) w * _
  rw [p.matrixUnit_eq_blockScalar w]
  obtain ⟨a, ha⟩ := (C.mem_standardLevi_iff _ _).mp m.property w
  rw [← ha]
  let B := p.shape.blocks w
  change B.leviEmbedding _ a * B.leviEmbedding _ (B.blockScalarLevi _ (p.blockUnits w)) =
    B.leviEmbedding _ (B.blockScalarLevi _ (p.blockUnits w)) * B.leviEmbedding _ a
  rw [← map_mul, ← map_mul, B.blockScalarLevi_commute]

/-- The root-space density in matrix coordinates. The full quadratic coefficient
product counts the anti-adjoint radical determinant twice. -/
def rootDensity : ℂ := by
  classical
  letI : Fintype C.unitary.W := Fintype.ofFinite _
  exact (Real.sqrt (∏ w : C.unitary.W, ∏ i : Fin n, ∏ j : Fin n,
    if i < j then (C.unitary.localData w).normalizedAbs
      (C.linearMatrix p.t.val j j w / C.linearMatrix p.t.val i i w) else 1) : ℂ)

end PositiveElementaryParameter

attribute [local instance high] borelMeasurableSpace
attribute [local instance] borelSpace

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

private theorem borelDecomposition : IsSemidirectDecomposition C.B C.T C.N := by
  have hTB : C.T ≤ C.B := fun t ht => (C.mem_B_iff t).mpr ⟨⟨t, ht⟩, 1, mul_one t⟩
  have hNB : C.N ≤ C.B := fun u hu => (C.mem_B_iff u).mpr ⟨1, ⟨u, hu⟩, one_mul u⟩
  have hTN : C.T ≤ Subgroup.normalizer (C.N : Set C.G) := by
    apply Subgroup.le_normalizer_iff.mpr
    intro t ht x hx
    exact (C.torusConj ⟨t, ht⟩ ⟨x, hx⟩).property
  refine ⟨hTB, hNB, ?_, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_⟩
  · intro b hb
    obtain ⟨t, x, rfl⟩ := (C.mem_B_iff b).mp hb
    exact mul_mem (hTN t.property) (Subgroup.le_normalizer x.property)
  · apply Subgroup.disjoint_def.mpr
    intro b ht hu
    apply Subtype.ext
    apply C.linearMatrix_injective
    rw [Subgroup.coe_one, map_one]
    apply Units.ext
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      exact (show C.linearMatrix b.val ∈ GeneralLinear.upperUnipotent n C.M from hu).2 i |>.trans
        (Matrix.one_apply_eq i).symm
    · change (C.linearMatrix b.val).val i j = (1 : Matrix (Fin n) (Fin n) C.M) i j
      rw [Matrix.one_apply_ne hij]
      exact (C.mem_T_iff b.val).mp ht hij
  · apply Set.eq_univ_of_forall
    intro b
    obtain ⟨t, x, h⟩ := (C.mem_B_iff b.val).mp b.property
    exact Set.mem_mul.mpr
      ⟨⟨t.val, hTB t.property⟩, t.property, ⟨x.val, hNB x.property⟩, x.property, Subtype.ext h⟩

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
private theorem isClosed_borelRadical : IsClosed (C.N : Set C.G) :=
  GeneralLinear.UpperUnipotent.isClosed.preimage C.continuous_linearMatrix

/-- The normalized inducing character of the actual upper triangular Borel. -/
def principalSeriesCharacter (χ : C.UnramifiedCharacter) : C.B →* ℂˣ :=
  HaarModulus.closedHalfCharacter C.N C.isClosed_borelRadical C.B C.borelDecomposition.le_normalizer *
    χ.val.comp C.borelDecomposition.projection

/-- The normalized smooth induction of an unramified torus character. -/
def unramifiedPrincipalSeries (χ : C.UnramifiedCharacter) :=
  Induction.smoothInduced C.B (characterRepresentation (C.principalSeriesCharacter χ))

/-- Being an actual representation subquotient of a normalized unramified principal series. -/
def IsUnramifiedPrincipalSeriesSubquotient {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ C.G V) : Prop :=
  ∃ χ : C.UnramifiedCharacter, Correspondence.IsSubquotientOf (C.unramifiedPrincipalSeries χ) ρ

end SimilitudeModel

/-- A Levi level is parahoric via its identification with the rational points
of the connected reductive Levi factors over the multiplier field factors. -/
def IsSimilitudeLeviParahoric {I : Type*} (E : I → Type*) [∀ i, Field (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, ValuativeRel (E i)] [∀ i, IsNonarchimedeanLocalField (E i)]
    {H : Type*} [Group H] [TopologicalSpace H] (K : Subgroup H) : Prop :=
  ∃ (M : ∀ i, GroupScheme (Spec (CommRingCat.of (E i)))) (hM : ∀ i, IsConnectedReductive (M i)),
    let : ∀ i, IsAffineHom (M i).X.hom := fun i => (hM i).isAffineHom
    let : ∀ i, IsAffine (M i).X.left := fun i => isAffine_of_isAffineHom (M i).X.hom
    let : ∀ i, TopologicalSpace (rationalPoints (M i)) := fun i =>
      Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology (E i) (M i).X
    ∃ (e : H ≃ₜ* (∀ i, rationalPoints (M i))) (P : ∀ i, ParahoricBuildingData (M i))
      (Q : ∀ i, Subgroup (rationalPoints (M i))),
      (∀ i, (P i).IsParahoricSubgroup (Q i)) ∧
        K = (Subgroup.pi Set.univ Q).comap e.toMonoidHom

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

open Jacquet

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {D : UnramifiedSimilitudeDatum F n}
  (p : SimilitudeElementaryParameter D)

local notation "NF" => D.base.standardRadical p.base.shape
local notation "NL" => D.upper.standardRadical p.upper.shape
local notation "NbarF" => D.base.standardOppositeRadical p.base.shape
local notation "NbarL" => D.upper.standardOppositeRadical p.upper.shape
local notation "hMF" => D.base.standardLevi_le_normalizer p.base.shape
local notation "hML" => D.upper.standardLevi_le_normalizer p.upper.shape

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The ordinary elementary trace for the similitude model, with the radical
modulus in its root-space normalization. -/
def UnramifiedSimilitudeElementaryTrace (KF JF : CompactOpenLevel D.base.G)
    (ρ : Representation ℂ D.base.G V) (hρ : IsAdmissible ρ) : Prop :=
  IsElementaryTraceLevel KF JF NF p.leviF NbarF p.base.t.val 1 →
  ∀ hopen : IsOpen (elementarySupport KF p.leviF p.base.t.val 1),
    Module.Finite ℂ ↥(fixedVectors (action ρ NF p.leviF hMF) (KF.subgroup.comap p.leviF.subtype)) ∧
    elementaryTraceDensity NF p.leviF (D.base.isClosed_standardRadical p.base.shape)
        hMF p.base.centralLevi.val = p.base.rootDensity ∧
    Character.distribution D.base.normalizedHaar ρ hρ (elementaryFunction p KF hopen) =
      p.base.rootDensity *
        LinearMap.trace ℂ _ (elementaryJacquetAction ρ NF p.leviF hMF KF.subgroup p.base.centralLevi)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The trace on the generator component uses the upper Jacquet quotient and
the product of the residue-normalized root factors over the upper fields. -/
def UnramifiedSimilitudeTwistedElementaryTrace (KL JL : CompactOpenLevel D.upper.G)
    (ρ : Representation ℂ D.upper.G V) (hρ : IsAdmissible ρ)
    (A : ρ.Equiv (ρ.comp D.action.toMonoidHom)) : Prop :=
  A.toLinearMap ^ D.degree = 1 →
  IsElementaryTraceLevel KL JL NL p.leviL NbarL p.upper.t.val D.action →
  (∀ g, D.action g ∈ NbarL ↔ g ∈ NbarL) →
  ∀ (hσJ : ∀ g, D.action g ∈ JL.subgroup ↔ g ∈ JL.subgroup)
    (hσ : Continuous D.action) (hσN : ∀ g, D.action g ∈ NL ↔ g ∈ NL)
    (hσM : ∀ g, D.action g ∈ p.leviL ↔ g ∈ p.leviL)
    (hopen : IsOpen (elementarySupport KL p.leviL p.upper.t.val D.action)),
    Module.Finite ℂ ↥(fixedVectors (action ρ NL p.leviL hML) (KL.subgroup.comap p.leviL.subtype)) ∧
    elementaryTraceDensity NL p.leviL (D.upper.isClosed_standardRadical p.upper.shape)
        hML p.upper.centralLevi.val = p.upper.rootDensity ∧
    twistedDistribution D.upper.normalizedHaar ρ hρ A.toLinearMap
        (twistedElementaryFunction p KL hσ hopen) =
      p.upper.rootDensity * LinearMap.trace ℂ _
        (twistedElementaryJacquetAction ρ NL p.leviL hML JL.subgroup A hσN hσM hσJ p.upper.centralLevi)

/-- A nonzero ordinary elementary trace at a parahoric Levi level detects a
subquotient of normalized unramified principal series. -/
def UnramifiedSimilitudeElementaryTraceDetection (KF JF : CompactOpenLevel D.base.G)
    (ρ : Representation ℂ D.base.G V) (hρ : IsAdmissible ρ) : Prop :=
  ρ.IsIrreducible →
  IsElementaryTraceLevel KF JF NF p.leviF NbarF p.base.t.val 1 →
  IsSimilitudeLeviParahoric (fun _ : Unit => F) (KF.subgroup.comap p.leviF.subtype) →
  ∀ hopen : IsOpen (elementarySupport KF p.leviF p.base.t.val 1),
    Character.distribution D.base.normalizedHaar ρ hρ (elementaryFunction p KF hopen) ≠ 0 →
      D.base.IsUnramifiedPrincipalSeriesSubquotient ρ

/-- Twisted parahoric detection for an irreducible upper representation with
a cyclic intertwiner. -/
def UnramifiedSimilitudeTwistedElementaryTraceDetection (KL JL : CompactOpenLevel D.upper.G)
    (ρ : Representation ℂ D.upper.G V) (hρ : IsAdmissible ρ)
    (A : ρ.Equiv (ρ.comp D.action.toMonoidHom)) : Prop :=
  ρ.IsIrreducible → A.toLinearMap ^ D.degree = 1 →
  IsElementaryTraceLevel KL JL NL p.leviL NbarL p.upper.t.val D.action →
  (∀ g, D.action g ∈ JL.subgroup ↔ g ∈ JL.subgroup) →
  (∀ g, D.action g ∈ NbarL ↔ g ∈ NbarL) →
  (∀ g, D.action g ∈ NL ↔ g ∈ NL) → (∀ g, D.action g ∈ p.leviL ↔ g ∈ p.leviL) →
  IsSimilitudeLeviParahoric D.extension.B (KL.subgroup.comap p.leviL.subtype) →
  ∀ (hσ : Continuous D.action) (hopen : IsOpen (elementarySupport KL p.leviL p.upper.t.val D.action)),
    twistedDistribution D.upper.normalizedHaar ρ hρ A.toLinearMap
        (twistedElementaryFunction p KL hσ hopen) ≠ 0 →
      D.upper.IsUnramifiedPrincipalSeriesSubquotient ρ

end Langlands.BaseChange.Unitary
