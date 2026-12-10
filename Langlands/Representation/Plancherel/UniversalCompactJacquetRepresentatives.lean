import Langlands.Representation.Plancherel.UnramifiedNormalizedSpecialization
import Langlands.Representation.Plancherel.CompactIntertwiningCompression
import Langlands.Representation.Induction.CompactQuotientProof

/-!
# Compact-picture specializations of universal Jacquet representatives
-/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4096

open scoped TensorProduct NNReal

namespace Langlands.Plancherel.UnramifiedNormalized

open Aubert.General Induction UnramifiedOperatorFamily

universe uG uI uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {P M U : Subgroup G}
  (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  {I : Type uI} (ν : I → M →* ℝ≥0ˣ)
  (A : SmoothRep.{0, uG, uV} ℂ M)

local notation "R" => unramifiedRegularFunctions ν
local notation "X" => unramifiedCharacters ν
local notation "σ" => A.representation
local notation "Iu" => UniversalInduced ν h hU σ
local notation "ρu" => universalInducedRepresentation ν h hU σ
local notation "ρc" => complexInducedRepresentation ν h hU σ
local notation "evu" => Induction.eval P (universalInducingRepresentation ν h hU σ)

local instance universalCompactTensorAddCommGroup : AddCommGroup (R ⊗[ℂ] A) :=
  TensorProduct.addCommGroup

section CompactPicture

variable (K : OpenSubgroup G) (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
  (hν : ∀ i, Continuous (ν i)) (hr : Continuous h.projection)

local notation "C" => CompactInductionPicture h K A
local notation "chart" => fun χ => unramifiedNormalizedInductionCompactEquiv
  h K hU hP hK hPK ν hν hr χ A

/-- Evaluate the actual universal induced section and restrict it to the
fixed compact picture. -/
def compactSpecialization (f : Iu) (χ : X) : C :=
  chart χ (inducedEvaluation ν h hU σ χ f)

@[simp] theorem compactSpecialization_eval (f : Iu) (χ : X) (k : K) :
    Induction.eval _ _ (compactSpecialization h hU ν A K hP hK hPK hν hr f χ) k =
      unramifiedTensorEvaluation ν A (evu f k.val) χ := rfl

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The stabilizer of the universal section works at every character, so the
compact restriction is polynomial as a vector in the compact picture. -/
theorem compactSpecialization_isPolynomial (f : Iu) :
    IsPolynomialOn Set.univ
      (fun χ => compactSpecialization h hU ν A K hP hK hPK hν hr f χ.val) := by
  obtain ⟨H, hH⟩ := f.property
  let g (χ : X) := compactSpecialization h hU ν A K hP hK hPK hν hr f χ
  have hfix (χ : X) : g χ ∈ CompactFixedVectors h K A H := by
    intro x
    refine Subtype.ext (Subtype.ext (funext ?_))
    intro k
    change Induction.eval _ _ (g χ) (k * x.val) = Induction.eval _ _ (g χ) k
    simp only [g, compactSpecialization_eval]
    exact congrArg (fun F : EquivariantFunctions P (universalInducingRepresentation ν h hU σ) =>
      unramifiedTensorEvaluation ν A (F.val k.val) χ) (hH ⟨x.val.val, x.property⟩)
  let g' (χ : (Set.univ : Set X)) : CompactFixedVectors h K A H := ⟨g χ.val, hfix χ.val⟩
  have hg : IsPolynomialOn Set.univ g' := by
    apply isPolynomialOn_compactFixed_of_eval h K hK ν A H g'
    intro k
    simpa only [g', g, compactSpecialization_eval] using
      unramifiedTensorEvaluation_isPolynomialOn ν A Set.univ (evu f k.val)
  exact hg.linearMap (Submodule.subtype _)

local notation "Q" => P.comap K.toSubgroup.subtype
local notation "ρK" =>
  openSubgroupInducingRepresentation P K (universalInducingRepresentation ν h hU σ)

private def tensorOne : A →ₛₗ[algebraMap ℂ R] (R ⊗[ℂ] A) where
  toFun v := (1 : R) ⊗ₜ[ℂ] v
  map_add' v w := TensorProduct.tmul_add _ _ _
  map_smul' c v := by
    change (1 : R) ⊗ₜ[ℂ] (c • v) = algebraMap ℂ R c • ((1 : R) ⊗ₜ[ℂ] v)
    rw [TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul]

include hP hK hν hr in
set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem compact_tensorOne_equivariant (q : Q) (v : A) :
    (1 : R) ⊗ₜ[ℂ] (compactPictureInducingRepresentation h K A q v) =
      ρK q ((1 : R) ⊗ₜ[ℂ] v) := by
  apply unramifiedTensorEvaluation_injective ν A
  funext χ
  let p : P := K.toSubgroup.subtype.subgroupComap P q
  change tensorEvaluation ν A χ (1 ⊗ₜ[ℂ] (compactPictureInducingRepresentation h K A q v)) =
    tensorEvaluation ν A χ (universalInducingRepresentation ν h hU σ p (1 ⊗ₜ[ℂ] v))
  rw [inducingEvaluation_action]
  simp only [tensorEvaluation_tmul, Subalgebra.coe_one, Pi.one_apply, one_smul]
  let Aχ := A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν χ)
  change compactPictureInducingRepresentation h K A q v =
    openSubgroupInducingRepresentation P K (Aubert.General.inducingRepresentation h hU Aχ) q v
  rw [normalized_compactPictureInducing_eq h K hU hP hK Aχ,
    unramified_compactPictureInducing_eq h K hP hK ν hν hr χ A]

set_option maxHeartbeats 650000 in
/-- Extend a fixed compact section to the universal induction by tensoring
its values on the compact subgroup with `1`. -/
def liftCompactSection (v : C) : Iu :=
  let w := fullInductionEvaluation Q (compactPictureInducingRepresentation h K A) ρK
    (tensorOne ν A) (compact_tensorOne_equivariant h hU ν A K hP hK hν hr) v
  (openSubgroupInductionEquiv P K (universalInducingRepresentation ν h hU σ) hPK).symm w

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem compactSpecialization_liftCompactSection (v : C) (χ : X) :
    compactSpecialization h hU ν A K hP hK hPK hν hr
      (liftCompactSection h hU ν A K hP hK hPK hν hr v) χ = v := by
  refine Subtype.ext (Subtype.ext (funext ?_))
  intro k
  change Induction.eval _ _ (compactSpecialization h hU ν A K hP hK hPK hν hr
    (liftCompactSection h hU ν A K hP hK hPK hν hr v) χ) k = Induction.eval _ _ v k
  rw [compactSpecialization_eval]
  have he : evu (liftCompactSection h hU ν A K hP hK hPK hν hr v) k.val =
      (1 : R) ⊗ₜ[ℂ] Induction.eval _ _ v k := by
    let e := openSubgroupInductionEquiv P K (universalInducingRepresentation ν h hU σ) hPK
    let w := fullInductionEvaluation Q (compactPictureInducingRepresentation h K A) ρK
      (tensorOne ν A) (compact_tensorOne_equivariant h hU ν A K hP hK hν hr) v
    change Induction.eval _ _ (e (e.symm w)) k = _
    rw [e.apply_symm_apply]
    rfl
  rw [he, unramifiedTensorEvaluation_tmul]
  simp

/-- Universal induced sections specialize to polynomial compact families, and
every constant compact family has a universal lift. -/
def CompactUniversalSpecializationStatement : Prop :=
  (∀ f : Iu, IsPolynomialOn Set.univ
    (fun χ => compactSpecialization h hU ν A K hP hK hPK hν hr f χ.val)) ∧
  ∀ v : C, ∃ f : Iu, ∀ χ : X,
    compactSpecialization h hU ν A K hP hK hPK hν hr f χ = v

theorem compactUniversalSpecialization :
    CompactUniversalSpecializationStatement h hU ν A K hP hK hPK hν hr :=
  ⟨compactSpecialization_isPolynomial h hU ν A K hP hK hPK hν hr, fun v =>
    ⟨liftCompactSection h hU ν A K hP hK hPK hν hr v,
      compactSpecialization_liftCompactSection h hU ν A K hP hK hPK hν hr v⟩⟩

end CompactPicture

section SupportAndQuotient

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace (LeftQuotient P)]

/-- A universal section supported in one quotient chart has common compact
support for its evaluations in that chart. -/
theorem hasCompactSupport_universalChart (j : Y → G) {O : Set (LeftQuotient P)}
    (e : Y ≃ₜ O) (he : ∀ y, (e y).val = quotientMap P (j y))
    (f : Iu) (hf : quotientSupport P (evu f) ⊆ O) :
    HasCompactSupport (fun y χ => unramifiedTensorEvaluation ν A (evu f (j y)) χ) := by
  let S := quotientSupport P (evu f)
  have hS : IsCompact S := (Induction.isClosed_quotientSupport P _ f).isCompact
  have hO : IsCompact (Subtype.val ⁻¹' S : Set O) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hf]
    exact hS
  refine HasCompactSupport.intro (hO.image e.symm.continuous) (fun y hy => ?_)
  have hz : evu f (j y) = 0 := by
    by_contra hn
    apply hy
    refine ⟨e y, ?_, e.symm_apply_apply y⟩
    rw [Set.mem_preimage, he y]
    exact ⟨j y, hn, rfl⟩
  rw [hz, map_zero]

omit [CompactSpace (LeftQuotient P)] in
/-- Equality of universal classes, including multiplication by a regular
scalar, specializes to the exact Jacquet quotient for any output radical. -/
theorem specialize_scaledJacquetClass (N : Subgroup G) (c : R) (f g : Iu)
    (hc : Jacquet.Localization.mk ρu N 1 f = c • Jacquet.Localization.mk ρu N 1 g)
    (χ : X) :
    Jacquet.Localization.mk (ρc χ) N 1 (inducedEvaluation ν h hU σ χ f) =
      c.val χ • Jacquet.Localization.mk (ρc χ) N 1 (inducedEvaluation ν h hU σ χ g) := by
  let q := quotientEvaluation ρu (ρc χ) N (inducedEvaluation ν h hU σ χ)
    (inducedEvaluation_action ν h hU σ χ)
  exact (quotientEvaluation_mk ρu (ρc χ) N _ _ f).symm.trans
    ((congrArg q hc).trans ((q.map_smulₛₗ c _).trans
      (congrArg (fun z => c.val χ • z) (quotientEvaluation_mk ρu (ρc χ) N _ _ g))))

end SupportAndQuotient

end Langlands.Plancherel.UnramifiedNormalized
