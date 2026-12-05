import Langlands.Covering.KazhdanPatterson.KPRefinedInductionPowerPullback
import Langlands.Covering.KazhdanPatterson.KPBlockInductionPowerTensor
import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Representation.Classification.NestedInductionProof
import Langlands.Representation.Clifford.CoinductionIsotypic
import Langlands.Representation.Induction.ClosedSemidirectDecomposition
import Langlands.Representation.Induction.Equivalences

/-! # The relative and block inducing actions on the determinant-power subgroups -/

noncomputable section

namespace Langlands.Induction

open Clifford (piRepresentation piRepresentation_apply)

universe uG uV uW

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Smooth induction commutes with finite products of representations. -/
def smoothInducedPiEquiv {ι : Type*} [Fintype ι] {V : ι → Type uV} [∀ j, AddCommGroup (V j)]
    [∀ j, Module ℂ (V j)] (P : Subgroup G) (σ : ∀ j, Representation ℂ P (V j)) :
    (smoothInduced P (piRepresentation σ)).Equiv
      (piRepresentation fun j => smoothInduced P (σ j)) := by
  classical
  let toF : SmoothFunctions P (piRepresentation σ) →ₗ[ℂ] ∀ j, SmoothFunctions P (σ j) :=
    LinearMap.pi fun j => (smoothInducedMap P (Clifford.piProj σ j)).toLinearMap
  let invF : (∀ j, SmoothFunctions P (σ j)) → SmoothFunctions P (piRepresentation σ) := fun f =>
    smoothFunctionOf P (piRepresentation σ) (fun x j => eval P (σ j) (f j) x)
      (fun p x => funext fun j => (f j).1.property p x)
      (Finset.univ.inf fun j => Classical.choose (f j).property)
      (fun k x => funext fun j => by
        have hk : (k : G) ∈ Classical.choose (f j).property :=
          Finset.inf_le (f := fun j => Classical.choose (f j).property) (Finset.mem_univ j) k.2
        exact congrArg (fun t : EquivariantFunctions P (σ j) => t.1 x)
          (Classical.choose_spec (f j).property ⟨k, hk⟩))
  refine Representation.Equiv.mk
    { toLinearMap := toF
      invFun := invF
      left_inv := fun f => rfl
      right_inv := fun f => rfl } ?_
  intro g
  rfl

/-- Smooth induction of a twisted pullback, from a power of the representation pulled back. -/
def smoothInducedTwistCompPiEquiv {Q : Subgroup G} {Lv : Type*} [Group Lv] (δ : Q →* ℂˣ)
    (pr : Q →* Lv) {V : Type uV} {W : Type uW} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {X : Representation ℂ Lv V} {Y : Representation ℂ Lv W} {k c : ℕ}
    (e : (piRepresentation fun _ : Fin k => X).Equiv (piRepresentation fun _ : Fin c => Y)) :
    (piRepresentation fun _ : Fin k => smoothInduced Q (twist δ (X.comp pr))).Equiv
      (piRepresentation fun _ : Fin c => smoothInduced Q (twist δ (Y.comp pr))) := by
  let e₁ : (piRepresentation fun _ : Fin k => twist δ (X.comp pr)).Equiv
      (twist δ ((piRepresentation fun _ : Fin k => X).comp pr)) :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun g => rfl
  let e₂ : (piRepresentation fun _ : Fin c => twist δ (Y.comp pr)).Equiv
      (twist δ ((piRepresentation fun _ : Fin c => Y).comp pr)) :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun g => rfl
  exact (smoothInducedPiEquiv Q (fun _ : Fin k => twist δ (X.comp pr))).symm.trans
    ((smoothInducedEquiv Q (e₁.trans ((twistEquiv δ (Clifford.equivComp e pr)).trans e₂.symm))).trans
      (smoothInducedPiEquiv Q (fun _ : Fin c => twist δ (Y.comp pr))))

end Langlands.Induction

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)
open ClosedSemidirect (Triple trivialRadicalCharacter)

universe u v

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id _) (B.leviEmbedding F))
  (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option quotPrecheck false

local notation "M" => leviPreimage B σ
local notation "T" => kpParabolicTriple σ D hn (B.flatten S)
local notation "P'" => (T).P.subgroupOf (leviPreimage B σ)
local notation "N₀" => coveredLeviPowerOpenSubgroup B n σ hn D
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "N̂" => ∀ i, powerFactorPreimage B n κ H c i
local notation "σᵢ" => twistedBlockCocycle B κ H c
local notation "Tᵢ" => fun i => kpParabolicTriple (twistedBlockCocycle B κ H c i) (Dᵢ i) hn (S i)
local notation "q" => coarsePowerQuotient B σ D hn κ H c m hB

/-- The preimage, under the power presentation, of the relative covered parabolic is the
subgroup of tuples lying in the covered parabolics of the refined blocks. -/
theorem refinedPowerParabolic_eq :
    letI : TopologicalSpace σ.Extension := D.topology
    ((P').comap (N₀).toSubgroup.subtype).comap q = blockPowerParabolic B S hn κ H c Dᵢ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  ext y
  change projection σ (coarsePowerProjection B n hA κ H c σ m hB y : σ.Extension) ∈
      (B.flatten S).parabolic F ↔
    ∀ i, i ∈ Set.univ → projection (σᵢ i) (y i : (σᵢ i).Extension) ∈ (S i).parabolic F
  rw [← leviEmbedding_coveredLeviBlockProjection, ← NestedInductionProof.mem_refinedParabolic_iff,
    Geometric.mem_refinedParabolic, coveredLeviBlockProjection_coarsePowerProjection]
  exact ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ i)⟩

/-- The covered unipotent radical of a refined block lies in the determinant-power preimage. -/
theorem kpRadical_le_powerFactorPreimage (i : Fin B.length) :
    letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
    ((Tᵢ) i).U ≤ powerFactorPreimage B n κ H c i := by
  let : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
  rintro _ ⟨x, rfl⟩
  let x' : (S i).unipotentSubgroup F := x
  change projection (σᵢ i) (kpRadicalSection (σᵢ i) hn (S i) x') ∈
    determinantPowerSubgroup n (B.size i) F
  rw [projection_kpRadicalSection, mem_determinantPowerSubgroup]
  exact ⟨1, (one_pow n).trans ((S i).determinant_eq_one_of_mem_unipotentSubgroup x'.property).symm⟩

/-- The Levi component of an element of a covered block parabolic stays in the
determinant-power preimage. -/
theorem kpProjection_mem_powerFactorPreimage (i : Fin B.length) :
    letI : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
    ∀ p : ((Tᵢ) i).P, (p : (σᵢ i).Extension) ∈ powerFactorPreimage B n κ H c i →
      ((((Tᵢ) i).projection p : ((Tᵢ) i).M) : (σᵢ i).Extension) ∈
        powerFactorPreimage B n κ H c i := by
  let : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
  intro p hp
  have h := (Triple.isSemidirectDecomposition ((Tᵢ) i)).projection_inv_mul_mem p
  rw [Triple.isSemidirectDecomposition_projection_apply] at h
  have hu := kpRadical_le_powerFactorPreimage B S hn κ H c Dᵢ i h
  have h2 := (powerFactorPreimage B n κ H c i).mul_mem hp
    ((powerFactorPreimage B n κ H c i).inv_mem hu)
  rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h2


/-- The tuples of elements of the blockwise determinant-power preimages whose components lie in
the covered Levis of the refinements of the blocks. -/
def blockPowerLevi : Subgroup (N̂) :=
  Subgroup.pi Set.univ fun i =>
    (leviPreimage (S i) (σᵢ i)).comap (powerFactorPreimage B n κ H c i).subtype

/-- The block coordinates of an element of `blockPowerLevi`. -/
def blockPowerLeviCoordinates :
    blockPowerLevi B S κ H c →* ∀ i, leviPreimage (S i) (σᵢ i) where
  toFun x i := ⟨((x : N̂) i : (σᵢ i).Extension), x.property i (Set.mem_univ i)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The `i`-th coordinate of a tuple in `blockPowerParabolic`, in the covered parabolic of the
refinement of the `i`-th block. -/
def blockPowerParabolicCoordinate (i : Fin B.length) :
    letI : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
    blockPowerParabolic B S hn κ H c Dᵢ →* ((Tᵢ) i).P :=
  letI : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  { toFun := fun y => ⟨((y : N̂) i : (σᵢ i).Extension), y.property i (Set.mem_univ i)⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

/-- The blockwise Levi projection of a tuple in `blockPowerParabolic`. -/
def blockPowerLeviProjection :
    blockPowerParabolic B S hn κ H c Dᵢ →* blockPowerLevi B S κ H c :=
  letI : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  (MonoidHom.pi fun i =>
    ((((Tᵢ) i).M.subtype.comp (((Tᵢ) i).projection.comp
      (blockPowerParabolicCoordinate B S hn κ H c Dᵢ i))).codRestrict
        (powerFactorPreimage B n κ H c i) fun y =>
          kpProjection_mem_powerFactorPreimage B S hn κ H c Dᵢ i _ ((y : N̂) i).property)).codRestrict
    (blockPowerLevi B S κ H c) fun y i _ =>
      (((Tᵢ) i).projection (blockPowerParabolicCoordinate B S hn κ H c Dᵢ i y)).property

/-- The product of the half moduli of the covered block parabolics, on `blockPowerLevi`. -/
def blockPowerHalfModulus :
    blockPowerLevi B S κ H c →* ℂˣ :=
  letI : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  letI : ∀ i, IsTopologicalGroup (σᵢ i).Extension := fun i => (Dᵢ i).isTopologicalGroup
  letI : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  letI : ∀ i, LocallyCompactSpace (σᵢ i).Extension := fun i => (Dᵢ i).locallyCompactSpace
  ∏ i, ((Tᵢ) i).halfModulus.comp
    ((Pi.evalMonoidHom (fun i => leviPreimage (S i) (σᵢ i)) i).comp
      (blockPowerLeviCoordinates B S κ H c))

/-- The power presentation, on `blockPowerLevi`, lands in the flattened covered Levi. -/
def blockPowerLeviQuotient :
    blockPowerLevi B S κ H c →* leviPreimage (B.flatten S) σ :=
  ((leviPreimage B σ).subtype.comp ((coarsePowerProjection B n hA κ H c σ m hB).comp
    (blockPowerLevi B S κ H c).subtype)).codRestrict (leviPreimage (B.flatten S) σ) fun x =>
      coarsePowerProjection_mem_refinedLevi B S σ κ H c m hB x.val
        fun i => x.property i (Set.mem_univ i)

set_option maxHeartbeats 2000000 in
/-- The normalized inducing action of the blocks, on `blockPowerParabolic`, is the half-modulus
twist of the external tensor product inflated through the blockwise Levi projection. -/
theorem blockPowerInducing_eq_twist
    (τS : ∀ i, KPGenuineLeviSmoothRep.{u, u} (σᵢ i) (Dᵢ i).topology ε (S i)) :
    letI : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
    blockPowerInducing B S hn κ H c Dᵢ ε τS =
      twist ((blockPowerHalfModulus B S hn κ H c Dᵢ).comp
          (blockPowerLeviProjection B S hn κ H c Dᵢ))
        (((FiniteTensor.external fun i => (τS i).obj.representation).comp
          (blockPowerLeviCoordinates B S κ H c)).comp (blockPowerLeviProjection B S hn κ H c Dᵢ)) := by
  let : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  let : ∀ i, IsTopologicalGroup (σᵢ i).Extension := fun i => (Dᵢ i).isTopologicalGroup
  let : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  let : ∀ i, LocallyCompactSpace (σᵢ i).Extension := fun i => (Dᵢ i).locallyCompactSpace
  apply MonoidHom.ext
  intro y
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  show blockPowerInducing B S hn κ H c Dᵢ ε τS y (PiTensorProduct.tprod ℂ v) = _
  rw [blockPowerInducing_tprod]
  let pr := fun i => ((Tᵢ) i).projection (blockPowerParabolicCoordinate B S hn κ H c Dᵢ i y)
  let x := blockPowerLeviCoordinates B S κ H c (blockPowerLeviProjection B S hn κ H c Dᵢ y)
  have h : ∀ i, (trivialRadicalCharacter ((Tᵢ) i)).inducingRepresentation
      (τS i).obj.representation (blockPowerParabolicCoordinate B S hn κ H c Dᵢ i y) (v i) =
        (((Tᵢ) i).halfModulus (pr i) : ℂ) • (τS i).obj.representation (x i) (v i) := by
    intro i
    change (((1 : ℂˣ) : ℂ) * (((Tᵢ) i).halfModulus (pr i) : ℂ)) •
      (τS i).obj.representation (x i) (v i) = _
    rw [Units.val_one, one_mul]
  change PiTensorProduct.tprod ℂ (fun i => (trivialRadicalCharacter ((Tᵢ) i)).inducingRepresentation
      (τS i).obj.representation (blockPowerParabolicCoordinate B S hn κ H c Dᵢ i y) (v i)) =
    ((blockPowerHalfModulus B S hn κ H c Dᵢ (blockPowerLeviProjection B S hn κ H c Dᵢ y) : ℂˣ) :
      ℂ) • FiniteTensor.external (fun i => (τS i).obj.representation) x
        (PiTensorProduct.tprod ℂ v)
  rw [FiniteTensor.external_tprod, funext h, MultilinearMap.map_smul_univ]
  congr 1
  rw [blockPowerHalfModulus, MonoidHom.finsetProd_apply, Units.coe_prod]
  rfl


set_option maxHeartbeats 2000000 in
/-- On the preimage of the relative parabolic, the Levi component of the power presentation is the
power presentation of the blockwise Levi components. -/
theorem refinedDecomposition_projection_coarsePowerQuotient (y : N̂)
    (hy : letI : TopologicalSpace σ.Extension := D.topology
      y ∈ ((P').comap (N₀).toSubgroup.subtype).comap q)
    (hy' : y ∈ blockPowerParabolic B S hn κ H c Dᵢ) :
    letI : TopologicalSpace σ.Extension := D.topology
    (refinedCoveredDecomposition B S σ D hn).projection ⟨(q y : leviPreimage B σ), hy⟩ =
      ⟨coarsePowerProjection B n hA κ H c σ m hB
          (blockPowerLeviProjection B S hn κ H c Dᵢ ⟨y, hy'⟩ : N̂),
        coarsePowerProjection_mem_refinedLevi B S σ κ H c m hB _ fun i =>
          (blockPowerLeviProjection B S hn κ H c Dᵢ ⟨y, hy'⟩).property i (Set.mem_univ i)⟩ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  let w := blockPowerLeviProjection B S hn κ H c Dᵢ ⟨y, hy'⟩
  rw [Aubert.General.IsSemidirectDecomposition.projection_eq_iff]
  change (coarsePowerProjection B n hA κ H c σ m hB (w : N̂))⁻¹ *
      coarsePowerProjection B n hA κ H c σ m hB y ∈ refinedCoveredRadical B S n hn hA σ
  rw [← map_inv, ← map_mul, ← map_coarsePowerProjection_refinedRadical B S n hn hA κ H c σ m hB]
  refine Subgroup.mem_map_of_mem _ fun i _ => ?_
  let yi := blockPowerParabolicCoordinate B S hn κ H c Dᵢ i ⟨y, hy'⟩
  have h := (Triple.isSemidirectDecomposition ((Tᵢ) i)).projection_inv_mul_mem yi
  rw [Triple.isSemidirectDecomposition_projection_apply] at h
  obtain ⟨u, hu⟩ := h
  exact ⟨u, Subtype.ext hu⟩

set_option maxHeartbeats 2000000 in
/-- The half modulus of the relative covered radical, at the power presentation of a tuple in
`blockPowerLevi`, is the product of the half moduli of the covered block radicals. -/
theorem closedHalfCharacter_coarsePowerProjection (w : blockPowerLevi B S κ H c) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
    HaarModulus.closedHalfCharacter (refinedCoveredRadical B S n hn hA σ)
        ((T).closed_U.preimage continuous_subtype_val)
        ((leviPreimage (B.flatten S) σ).subgroupOf M)
        (refinedCoveredDecomposition B S σ D hn).levi_le_normalizer
        ⟨coarsePowerProjection B n hA κ H c σ m hB (w : N̂),
          coarsePowerProjection_mem_refinedLevi B S σ κ H c m hB _
            fun i => w.property i (Set.mem_univ i)⟩ =
      blockPowerHalfModulus B S hn κ H c Dᵢ w := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
  let : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  have h := refinedCoveredInverseHalfCharacter_blockCoverLift B S σ D hn κ H c m Dᵢ hB
    (fun i => ((w : N̂) i : (σᵢ i).Extension)) fun i => w.property i (Set.mem_univ i)
  refine (inv_inv (HaarModulus.closedHalfCharacter _ _ _ _ _)).symm.trans ?_
  refine (congrArg Inv.inv h).trans ?_
  rw [← Finset.prod_inv_distrib, blockPowerHalfModulus, MonoidHom.finsetProd_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact inv_inv _

set_option maxHeartbeats 2000000 in
/-- On the preimage of the relative parabolic, the restricted normalized inducing action of the
relative covered induction is the product of the block half moduli times the Levi action through
the power presentation of the blockwise Levi components. -/
theorem refinedPowerInducing_apply
    (A : letI : TopologicalSpace σ.Extension := D.topology;
      SmoothRep.{0, u, v} ℂ (leviPreimage (B.flatten S) σ))
    (y : N̂)
    (hy : letI : TopologicalSpace σ.Extension := D.topology
      y ∈ ((P').comap (N₀).toSubgroup.subtype).comap q)
    (hy' : y ∈ blockPowerParabolic B S hn κ H c Dᵢ) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
    let α := inducingRepresentation (refinedCoveredDecomposition B S σ D hn)
      ((T).closed_U.preimage continuous_subtype_val)
      (SmoothRep.pullback (subgroupOfContinuousEquiv (leviPreimage_flatten_le B S σ)) A)
    (Induction.openSubgroupInducingRepresentation P' N₀ α).comp
        (MonoidHom.subgroupComap q ((P').comap (N₀).toSubgroup.subtype)) ⟨y, hy⟩ =
      twist ((blockPowerHalfModulus B S hn κ H c Dᵢ).comp
          (blockPowerLeviProjection B S hn κ H c Dᵢ))
        ((A.representation.comp (blockPowerLeviQuotient B S σ κ H c m hB)).comp
          (blockPowerLeviProjection B S hn κ H c Dᵢ)) ⟨y, hy'⟩ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
  let : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  have hR : IsClosed ((refinedCoveredRadical B S n hn hA σ : Subgroup M) : Set M) :=
    (T).closed_U.preimage continuous_subtype_val
  have hδ := isUnimodularModulus_of_isLimitOfCompactSubgroups _ hR
    (refinedCoveredParabolicGeometry B S σ D hn).2
  have hc := closedHalfCharacter_eq_comp_projection (refinedCoveredDecomposition B S σ D hn) hR hδ
  have hp := refinedDecomposition_projection_coarsePowerQuotient B S σ D hn κ H c m Dᵢ hB y hy hy'
  let w := blockPowerLeviProjection B S hn κ H c Dᵢ ⟨y, hy'⟩
  have hs := closedHalfCharacter_coarsePowerProjection B S σ D hn κ H c m Dᵢ hB w
  let p' : P' := ⟨(q y : leviPreimage B σ), hy⟩
  change ((HaarModulus.closedHalfCharacter (refinedCoveredRadical B S n hn hA σ) hR P'
      (refinedCoveredDecomposition B S σ D hn).le_normalizer p' : ℂˣ) : ℂ) •
      A.representation (subgroupOfContinuousEquiv (leviPreimage_flatten_le B S σ)
        ((refinedCoveredDecomposition B S σ D hn).projection p')) =
    ((blockPowerHalfModulus B S hn κ H c Dᵢ w : ℂˣ) : ℂ) •
      A.representation (blockPowerLeviQuotient B S σ κ H c m hB w)
  rw [hc, MonoidHom.comp_apply, hp, hs]
  rfl

/-- Restricting the relative covered induction to the determinant-power subgroup and pulling it
back to the product of the blockwise determinant-power preimages gives smooth induction from
`blockPowerParabolic` of the half-modulus twist of the Levi action through the blockwise Levi
projection and the power presentation. -/
def refinedInductionPowerTwistEquiv
    (A : letI : TopologicalSpace σ.Extension := D.topology;
      SmoothRep.{0, u, v} ℂ (leviPreimage (B.flatten S) σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
    letI : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
    letI : ∀ i, IsTopologicalGroup (σᵢ i).Extension := fun i => (Dᵢ i).isTopologicalGroup
    Representation.Equiv
      ((((refinedCoveredInductionFunctor.{u, v} B S σ D hn).obj A).representation.comp
        (N₀).toSubgroup.subtype).comp q)
      (Induction.smoothInduced (blockPowerParabolic B S hn κ H c Dᵢ)
        (twist ((blockPowerHalfModulus B S hn κ H c Dᵢ).comp
            (blockPowerLeviProjection B S hn κ H c Dᵢ))
          ((A.representation.comp (blockPowerLeviQuotient B S σ κ H c m hB)).comp
            (blockPowerLeviProjection B S hn κ H c Dᵢ)))) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
  let : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  let : ∀ i, IsTopologicalGroup (σᵢ i).Extension := fun i => (Dᵢ i).isTopologicalGroup
  exact (refinedInductionPowerPullbackEquiv B S σ D hn κ H c m Dᵢ hB A).trans
    (Induction.smoothInducedCongr (refinedPowerParabolic_eq B S σ D hn κ H c m Dᵢ hB)
      fun y => refinedPowerInducing_apply B S σ D hn κ H c m Dᵢ hB A y.val y.property _)

/-- The tensor product of the restrictions of the normalized block inductions to the
determinant-power preimages is smooth induction from `blockPowerParabolic` of the half-modulus
twist of the external tensor product through the blockwise Levi projection. -/
def blockInductionPowerTwistEquiv (hS : ∀ i, 0 < B.size i)
    (τS : ∀ i, KPGenuineLeviSmoothRep.{u, u} (σᵢ i) (Dᵢ i).topology ε (S i)) :
    letI : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
    letI : ∀ i, IsTopologicalGroup (σᵢ i).Extension := fun i => (Dᵢ i).isTopologicalGroup
    letI : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
      fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
    letI : ∀ i, LocallyCompactSpace (σᵢ i).Extension := fun i => (Dᵢ i).locallyCompactSpace
    letI : ∀ i, TopologicalSpace (powerFactorPreimage B n κ H c i) :=
      fun i => powerFactorPreimageTopology B n κ H c i (Dᵢ i)
    Representation.Equiv
      (FiniteTensor.external fun i =>
        ((kpNormalizedInduction (σᵢ i) (Dᵢ i) hn ε (S i)).obj (τS i)).obj.representation.comp
          (powerFactorPreimage B n κ H c i).subtype)
      (Induction.smoothInduced (blockPowerParabolic B S hn κ H c Dᵢ)
        (twist ((blockPowerHalfModulus B S hn κ H c Dᵢ).comp
            (blockPowerLeviProjection B S hn κ H c Dᵢ))
          (((FiniteTensor.external fun i => (τS i).obj.representation).comp
            (blockPowerLeviCoordinates B S κ H c)).comp
              (blockPowerLeviProjection B S hn κ H c Dᵢ)))) := by
  let : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  let : ∀ i, IsTopologicalGroup (σᵢ i).Extension := fun i => (Dᵢ i).isTopologicalGroup
  let : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  let : ∀ i, LocallyCompactSpace (σᵢ i).Extension := fun i => (Dᵢ i).locallyCompactSpace
  let : ∀ i, TopologicalSpace (powerFactorPreimage B n κ H c i) :=
    fun i => powerFactorPreimageTopology B n κ H c i (Dᵢ i)
  have h := blockPowerInducing_eq_twist B S hn κ H c Dᵢ ε τS
  exact (blockInductionPowerTensorEquiv B S hn κ H c Dᵢ ε hS τS).trans
    (Induction.smoothInducedCongr rfl fun y => congrArg (fun f => f y) h)


end Langlands.KazhdanPatterson
