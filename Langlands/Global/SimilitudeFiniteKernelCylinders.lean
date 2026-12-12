import Langlands.Analysis.Local.FiniteCylinderHaar
import Langlands.Global.SimilitudeFiniteTraceFibers
import Langlands.Global.SimilitudeSliceNormMultiplierProduct
import Langlands.Shimura.Unitary.SimilitudePointTopology

/-! # Cylinders in the finite adelic norm-multiplier kernel -/

noncomputable section

open CategoryTheory MeasureTheory
open Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints Langlands.Global
open Langlands.Global.FiniteAlgebraAdelicCoordinates Langlands.GroupScheme Langlands.Shimura
open scoped BigOperators CategoryTheory.MonObj ENNReal TensorProduct
  Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  (σ : AlgebraInvolution ℚ B)

local notation "V" => FinitePlace ℚ
local notation "Af" => FiniteAdeles ℚ
local notation "K" v:max => FiniteCompletion ℚ v

private local instance (priority := high) (v : V) : Algebra ℚ (K v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (NumberField.RingOfIntegers ℚ) ℚ v
private local instance (v : V) : TopologicalSpace (K v ⊗[ℚ] B) := moduleTopology (K v) _

section NormMultiplier

variable [IsSimpleRing B] (hσ : σ.IsSecondKind)

local notation "D" => AlgebraInvolution.rationalNormMultiplierGroupScheme σ hσ
local notation "T" R:max => AlgebraInvolution.rationalNormMultiplierTarget σ hσ R

section Topology

variable {κ : Type} [iκ : Fintype κ] (b : Module.Basis κ ℚ B)
  (R : Type) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]

local notation "Rₐ" => CommAlgCat.of ℚ R

private theorem isClosed_ker_of_affineNormMultiplierComparison
    (ρ : AlgebraInvolution ℚ B) (f : SchemeModel.groupScheme b ρ ⟶ D)
    (p : ρ.Points R →* T R) (e : (D).affinePoints Rₐ ≃* T R)
    (he : ∀ x, e ((SchemeModel.groupScheme b ρ).affinePointsTarget f Rₐ x) =
      p (SchemeModel.affinePointsEquiv b ρ Rₐ x)) :
    IsClosed (p.ker : Set (ρ.Points R)) := by
  let : TopologicalSpace ((SchemeModel.groupScheme b ρ).affinePoints Rₐ) :=
    (SchemeModel.groupScheme b ρ).affinePointsTopologicalSpace Rₐ
  let : TopologicalSpace ((D).affinePoints Rₐ) := (D).affinePointsTopologicalSpace Rₐ
  let : T2Space ((D).affinePoints Rₐ) := (D).affinePointsT2Space Rₐ
  let c := SchemeModel.affinePointsHomeomorph (S := R) b ρ
  let q := (SchemeModel.groupScheme b ρ).affinePointsTarget f Rₐ
  have hq : Continuous q := (SchemeModel.groupScheme b ρ).continuous_affinePointsTarget Rₐ f
  have hset : (p.ker : Set (ρ.Points R)) =
      (q ∘ c.symm) ⁻¹' ({1} : Set ((D).affinePoints Rₐ)) := by
    ext x
    change p x = 1 ↔ q (c.symm x) = 1
    have h := he (c.symm x)
    change e (q (c.symm x)) = p (c (c.symm x)) at h
    rw [c.apply_symm_apply] at h
    rw [← h, ← e.map_one, e.injective.eq_iff]
  rw [hset]
  exact isClosed_singleton.preimage (hq.comp c.symm.continuous)

include iκ b in
set_option maxHeartbeats 850000 in
/-- The norm-multiplier kernel is closed over a Hausdorff topological coefficient ring. -/
theorem isClosed_rationalNormMultiplierMap_ker :
    IsClosed ((show σ.Points R →* T R from σ.rationalNormMultiplierMap hσ R).ker :
      Set (σ.Points R)) := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact σ.isClosed_ker_of_affineNormMultiplierComparison hσ b R σ
    (σ.rationalNormMultiplierHom b hσ) (σ.rationalNormMultiplierMap hσ R)
    (restrictedNormMultiplierAffinePointsEquiv (F := σ.rationalFixedCenter)
      (E := RationalCenter B) (reducedDegree (RationalCenter B) B) Rₐ)
    (restrictedNormMultiplierHom_affinePoints b σ σ.overRationalFixedCenter
      (fun _ => rfl) (σ.apply_center_eq_conjugation hσ) Rₐ)

include iκ b in
set_option maxHeartbeats 850000 in
/-- The same closedness holds for the norm-multiplier kernel of a Hermitian twist. -/
theorem isClosed_rationalTwistNormMultiplierMap_ker (a : Bˣ) (ha : σ (a : B) = a) :
    IsClosed ((show (σ.hermitianTwist a ha).Points R →* T R from
      σ.rationalTwistNormMultiplierMap hσ R a ha).ker :
      Set ((σ.hermitianTwist a ha).Points R)) := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact σ.isClosed_ker_of_affineNormMultiplierComparison hσ b R (σ.hermitianTwist a ha)
    (σ.rationalTwistNormMultiplierHom b hσ a ha) (σ.rationalTwistNormMultiplierMap hσ R a ha)
    (restrictedNormMultiplierAffinePointsEquiv (F := σ.rationalFixedCenter)
      (E := RationalCenter B) (reducedDegree (RationalCenter B) B) Rₐ)
    (restrictedNormMultiplierHom_affinePoints b (σ.hermitianTwist a ha)
      (σ.overRationalFixedCenter.adjoint a ha) (fun _ => rfl)
      (adjoint_apply_center _ _ _ (σ.apply_center_eq_conjugation hσ)) Rₐ)

end Topology

private theorem mem_finiteNormMultiplier_ker_iff_local (ρ : AlgebraInvolution ℚ B)
    (p : ρ.FiniteAdelicPoints →* T Af) (pᵥ : ∀ v : V, ρ.Points (K v) →* T (K v))
    (hp : ∀ v g, pᵥ v (ρ.finiteLocalMap v g) =
      σ.rationalNormMultiplierTargetMap hσ (finiteEvaluation v) (p g))
    (g : ρ.FiniteAdelicPoints) :
    g ∈ p.ker ↔ ∀ v : V, pᵥ v (ρ.finiteLocalMap v g) = 1 := by
  simp only [MonoidHom.mem_ker, hp]
  constructor
  · intro hg v
    rw [hg, _root_.map_one]
  · intro hg
    apply σ.rationalNormMultiplierTarget_ext_finite hσ
    intro v
    rw [_root_.map_one]
    exact hg v

/-- A finite adelic similitude is in the norm-multiplier kernel if and only if
all its finite components are in the local kernels. -/
theorem mem_rationalFiniteNormMultiplierMap_ker_iff (g : σ.FiniteAdelicPoints) :
    g ∈ (σ.rationalFiniteNormMultiplierMap hσ).ker ↔ ∀ v : V,
      σ.rationalNormMultiplierMap hσ (K v) (σ.finiteLocalMap v g) = 1 :=
  σ.mem_finiteNormMultiplier_ker_iff_local hσ σ _ _
    (fun v g => σ.rationalNormMultiplierMap_naturality hσ (finiteEvaluation v) g) g

/-- Componentwise detection of the kernel for the Hermitian twist. -/
theorem mem_rationalTwistFiniteNormMultiplierMap_ker_iff (a : Bˣ) (ha : σ (a : B) = a)
    (g : (σ.hermitianTwist a ha).FiniteAdelicPoints) :
    g ∈ (σ.rationalTwistFiniteNormMultiplierMap hσ a ha).ker ↔ ∀ v : V,
      σ.rationalTwistNormMultiplierMap hσ (K v) a ha
        ((σ.hermitianTwist a ha).finiteLocalMap v g) = 1 :=
  σ.mem_finiteNormMultiplier_ker_iff_local hσ (σ.hermitianTwist a ha) _ _
    (fun v g => σ.rationalTwistNormMultiplierMap_naturality hσ a ha (finiteEvaluation v) g) g

end NormMultiplier

section Cylinder

variable {T : Type*} [Group T] {Tᵥ : V → Type*} [∀ v, Group (Tᵥ v)]
  (p : σ.FiniteAdelicPoints →* T) (pᵥ : ∀ v : V, σ.Points (K v) →* Tᵥ v)
  (hker : ∀ (v : V) (x : p.ker), pᵥ v (σ.finiteLocalMap v x.val) = 1)

/-- Evaluation at a finite place is continuous on the norm-multiplier kernel. -/
def finiteLocalKernelContinuousMap (v : V) : p.ker →ₜ* (pᵥ v).ker where
  toMonoidHom := σ.finiteLocalKernelMap p pᵥ hker v
  continuous_toFun := ((σ.finiteLocalMap v).continuous.comp continuous_subtype_val).subtype_mk _

theorem coe_finiteLocalCylinderKernelLevel (U : ∀ v : V, Subgroup (pᵥ v).ker) :
    (σ.finiteLocalCylinderKernelLevel p pᵥ hker U : Set p.ker) =
      {x | ∀ v : V, σ.finiteLocalKernelContinuousMap p pᵥ hker v x ∈ U v} := by
  ext x
  simp only [finiteLocalCylinderKernelLevel, SetLike.mem_coe, Subgroup.mem_iInf,
    Subgroup.mem_comap, Set.mem_ofPred_eq]
  rfl

private theorem exists_finiteLocalKernel_insert
    (hdetect : ∀ g : σ.FiniteAdelicPoints,
      (∀ v : V, pᵥ v (σ.finiteLocalMap v g) = 1) → g ∈ p.ker)
    (s : Finset V) (g : ∀ v : s, (pᵥ v).ker) :
    ∃ x : p.ker, (∀ v : s, σ.finiteLocalKernelContinuousMap p pᵥ hker v x = g v) ∧
      ∀ v : V, v ∉ s → σ.finiteLocalKernelContinuousMap p pᵥ hker v x = 1 := by
  classical
  let g' (v : V) : (pᵥ v).ker := if hv : v ∈ s then g ⟨v, hv⟩ else 1
  obtain ⟨x, hx⟩ := σ.exists_finiteAdelicPoints_insert s (fun v => (g' v).val)
  have hx' (v : V) : σ.finiteLocalMap v x = (g' v).val := by
    by_cases hv : v ∈ s <;> simpa [hv, g'] using hx v
  have hxker := hdetect x (fun v => (congrArg (pᵥ v) (hx' v)).trans (g' v).property)
  have he (v : V) :
      σ.finiteLocalKernelContinuousMap p pᵥ hker v ⟨x, hxker⟩ = g' v :=
    Subtype.ext (hx' v)
  exact ⟨⟨x, hxker⟩, fun v => (he v).trans (dite_eq_left v.property),
    fun v hv => (he v).trans (dite_eq_right hv)⟩

variable [Nontrivial B] (Λ : Subring B)
  (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)

local notation "Order₁" v:max =>
  AlgebraInvolution.orderCongruenceSubgroup (AlgebraInvolution.baseChange σ (K v))
    (localCompletedOrder Λ v) 1

local notation "J" v:max => Subgroup.subgroupOf (Order₁ v) (MonoidHom.ker (pᵥ v))
local notation "JSet" v:max => SetLike.coe (J v)

include hfg hspan

/-- The order level in a closed local kernel is compact and open. -/
theorem isCompact_isOpen_localKernelOrder (v : V)
    (hc : IsClosed ((pᵥ v).ker : Set (σ.Points (K v)))) :
    IsCompact (JSet v) ∧ IsOpen (JSet v) := by
  obtain ⟨hcompact, hopen⟩ := σ.isCompact_isOpen_localCompletedOrderCongruence Λ hfg hspan
    (N := 1) one_ne_zero v
  exact ⟨hc.isClosedEmbedding_subtypeVal.isCompact_preimage hcompact,
    hopen.preimage continuous_subtype_val⟩

/-- The base order cylinder in the adelic kernel is compact and open. -/
theorem isCompact_isOpen_finiteKernelOrderCylinder
    (hc : IsClosed (p.ker : Set σ.FiniteAdelicPoints)) :
    IsCompact {x : p.ker | ∀ v : V, σ.finiteLocalKernelContinuousMap p pᵥ hker v x ∈ J v} ∧
      IsOpen {x : p.ker | ∀ v : V, σ.finiteLocalKernelContinuousMap p pᵥ hker v x ∈ J v} := by
  obtain ⟨b, hb⟩ := exists_order_basis_span Λ hfg hspan
  have hset : {x : p.ker | ∀ v : V, σ.finiteLocalKernelContinuousMap p pᵥ hker v x ∈ J v} =
      Subtype.val ⁻¹' (σ.congruencePoints Λ 1 : Set σ.FiniteAdelicPoints) :=
    Set.ext fun x => (σ.mem_congruencePoints_iff_local hb one_ne_zero x.val).symm
  rw [hset]
  obtain ⟨hcompact, hopen⟩ :=
    σ.isCompact_isOpen_congruencePoints Λ hfg hspan (N := 1) one_ne_zero
  exact ⟨hc.isClosedEmbedding_subtypeVal.isCompact_preimage hcompact,
    hopen.preimage continuous_subtype_val⟩

local instance : MeasurableSpace p.ker := borel p.ker
local instance : BorelSpace p.ker := ⟨rfl⟩
local instance (v : V) : MeasurableSpace (pᵥ v).ker := borel (pᵥ v).ker
local instance (v : V) : BorelSpace (pᵥ v).ker := ⟨rfl⟩

set_option maxHeartbeats 850000 in
/-- In the finite adelic kernel the mass of an open cylinder relative to the order
cylinder is given by the local masses at the finitely many altered places. -/
theorem measure_finiteLocalKernelCylinder_mul_prod
    (hc : IsClosed (p.ker : Set σ.FiniteAdelicPoints))
    (hcᵥ : ∀ v : V, IsClosed ((pᵥ v).ker : Set (σ.Points (K v))))
    (hdetect : ∀ g : σ.FiniteAdelicPoints,
      (∀ v : V, pᵥ v (σ.finiteLocalMap v g) = 1) → g ∈ p.ker)
    (s : Finset V) (m : Measure p.ker) [m.IsHaarMeasure]
    (ν : ∀ v : V, Measure (pᵥ v).ker) [∀ v : V, (ν v).IsHaarMeasure]
    (U : ∀ v : V, Set (pᵥ v).ker) (hU : ∀ v, IsOpen (U v))
    (hUbase : ∀ v, v ∉ s → U v = JSet v) :
    m {x | ∀ v : V, σ.finiteLocalKernelContinuousMap p pᵥ hker v x ∈ U v} *
        (∏ v : s, ν v (JSet v)) =
      m {x | ∀ v : V, σ.finiteLocalKernelContinuousMap p pᵥ hker v x ∈ J v} *
        (∏ v : s, ν v (U v)) := by
  let : ∀ v : V, LocallyCompactSpace (K v) := fun v =>
    AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace ℚ v
  let : ∀ v : V, SecondCountableTopology (K v) := finiteCompletion_secondCountableTopology ℚ
  let : ∀ v : V, LocallyCompactSpace (σ.Points (K v)) := fun v =>
    σ.points_locallyCompactSpace (K v)
  let : ∀ v : V, SecondCountableTopology (σ.Points (K v)) := fun v =>
    KottwitzLocal.points_secondCountableTopology σ (K v)
  let : ∀ v : V, LocallyCompactSpace (pᵥ v).ker := fun v => (hcᵥ v).locallyCompactSpace
  let : ∀ v : V, SecondCountableTopology (pᵥ v).ker := fun v =>
    TopologicalSpace.Subtype.secondCountableTopology ((pᵥ v).ker : Set (σ.Points (K v)))
  have hK (v : V) := σ.isCompact_isOpen_localKernelOrder pᵥ Λ hfg hspan v (hcᵥ v)
  obtain ⟨hbaseC, hbaseO⟩ :=
    σ.isCompact_isOpen_finiteKernelOrderCylinder p pᵥ hker Λ hfg hspan hc
  have hlift (g : ∀ v : s, (pᵥ v).ker) :
      ∃ x : p.ker, (∀ v : s, σ.finiteLocalKernelContinuousMap p pᵥ hker v x = g v) ∧
        ∀ v : V, v ∉ s → σ.finiteLocalKernelContinuousMap p pᵥ hker v x ∈ J v := by
    obtain ⟨x, hx, hout⟩ := σ.exists_finiteLocalKernel_insert p pᵥ hker hdetect s g
    exact ⟨x, hx, fun v hv => (hout v hv).symm ▸ (J v).one_mem⟩
  exact Langlands.measure_cylinder_mul_prod (σ.finiteLocalKernelContinuousMap p pᵥ hker)
    (fun v => J v) hK hbaseC hbaseO s hlift m ν U hU hUbase

/-- The cylinder mass identity specialized to open local subgroups. -/
theorem measure_finiteLocalCylinderKernelLevel_mul_prod
    (hc : IsClosed (p.ker : Set σ.FiniteAdelicPoints))
    (hcᵥ : ∀ v : V, IsClosed ((pᵥ v).ker : Set (σ.Points (K v))))
    (hdetect : ∀ g : σ.FiniteAdelicPoints,
      (∀ v : V, pᵥ v (σ.finiteLocalMap v g) = 1) → g ∈ p.ker)
    (s : Finset V) (m : Measure p.ker) [m.IsHaarMeasure]
    (ν : ∀ v : V, Measure (pᵥ v).ker) [∀ v : V, (ν v).IsHaarMeasure]
    (U : ∀ v : V, Subgroup (pᵥ v).ker) (hU : ∀ v, IsOpen (U v : Set (pᵥ v).ker))
    (hUbase : ∀ v, v ∉ s → U v = J v) :
    m (σ.finiteLocalCylinderKernelLevel p pᵥ hker U) * (∏ v : s, ν v (JSet v)) =
      m (σ.finiteLocalCylinderKernelLevel p pᵥ hker fun v => J v) * (∏ v : s, ν v (U v)) := by
  rw [σ.coe_finiteLocalCylinderKernelLevel, σ.coe_finiteLocalCylinderKernelLevel]
  exact σ.measure_finiteLocalKernelCylinder_mul_prod p pᵥ hker Λ hfg hspan
    hc hcᵥ hdetect s m ν (fun v => U v) hU
    (fun v hv => congrArg (fun L : Subgroup (pᵥ v).ker => (L : Set (pᵥ v).ker)) (hUbase v hv))

end Cylinder

end Langlands.Shimura.AlgebraInvolution
