import Langlands.Covering.KazhdanPatterson.KPDeterminantPowerInduction
import Langlands.Covering.KazhdanPatterson.AmbientPowerLeviTopology
import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Representation.Induction.FiniteProductTensorBijectiveProof
import Langlands.Representation.Induction.SmoothQuotientInflation
import Langlands.Representation.Tensor.ProductFiltration

/-! # The tensor product of block inductions restricted to the determinant-power preimages -/

noncomputable section

namespace Langlands.Induction

universe uR uG uV

variable {R : Type uR} {G : Type uG} {V : Type uV}
  [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module R V]

/-- Smooth induction from equal subgroups, with inducing actions agreeing along the equality. -/
def smoothInducedCongr {P P' : Subgroup G} (h : P = P') {σ : Representation R P V}
    {σ' : Representation R P' V} (hσ : ∀ p : P, σ p = σ' ⟨p, h ▸ p.property⟩) :
    (smoothInduced P σ).Equiv (smoothInduced P' σ') := by
  subst h
  obtain rfl : σ = σ' := MonoidHom.ext hσ
  exact Representation.Equiv.refl _

end Langlands.Induction

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)
open ClosedSemidirect (trivialRadicalCharacter)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B) (hn : (n : F) ≠ 0)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option quotPrecheck false

local notation "σᵢ" => twistedBlockCocycle B κ H c
local notation "Tᵢ" => fun i => kpParabolicTriple (twistedBlockCocycle B κ H c i) (Dᵢ i) hn (S i)
local notation "N̂" => ∀ i, powerFactorPreimage B n κ H c i

/-- The tuples of elements of the blockwise determinant-power preimages that lie in the covered
parabolics of the refinements of the blocks. -/
def blockPowerParabolic : Subgroup (N̂) :=
  letI : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  Subgroup.pi Set.univ fun i => ((Tᵢ) i).P.comap (powerFactorPreimage B n κ H c i).subtype

theorem mem_blockPowerParabolic_iff (y : N̂) :
    letI : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
    y ∈ blockPowerParabolic B S hn κ H c Dᵢ ↔ ∀ i, ((y i : (σᵢ i).Extension)) ∈ ((Tᵢ) i).P :=
  ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩

/-- The external tensor product of the normalized inducing actions of the blocks, restricted to
the tuples in `blockPowerParabolic`. -/
def blockPowerInducing
    (τS : ∀ i, KPGenuineLeviSmoothRep.{u, u} (σᵢ i) (Dᵢ i).topology ε (S i)) :
    Representation ℂ (blockPowerParabolic B S hn κ H c Dᵢ)
      (PiTensorProduct ℂ fun i => (τS i).obj) :=
  letI : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  letI : ∀ i, IsTopologicalGroup (σᵢ i).Extension := fun i => (Dᵢ i).isTopologicalGroup
  letI : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  letI : ∀ i, LocallyCompactSpace (σᵢ i).Extension := fun i => (Dᵢ i).locallyCompactSpace
  Induction.productInducing
    (fun i => ((Tᵢ) i).P.comap (powerFactorPreimage B n κ H c i).subtype)
    (fun i => Induction.openSubgroupInducingRepresentation ((Tᵢ) i).P
      (determinantPowerPreimageOpenSubgroup n (σᵢ i) hn (Dᵢ i))
      ((trivialRadicalCharacter ((Tᵢ) i)).inducingRepresentation (τS i).obj.representation))

theorem blockPowerInducing_tprod
    (τS : ∀ i, KPGenuineLeviSmoothRep.{u, u} (σᵢ i) (Dᵢ i).topology ε (S i))
    (y : blockPowerParabolic B S hn κ H c Dᵢ) (v : ∀ i, (τS i).obj) :
    letI : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
    letI : ∀ i, IsTopologicalGroup (σᵢ i).Extension := fun i => (Dᵢ i).isTopologicalGroup
    letI : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
      fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
    letI : ∀ i, LocallyCompactSpace (σᵢ i).Extension := fun i => (Dᵢ i).locallyCompactSpace
    blockPowerInducing B S hn κ H c Dᵢ ε τS y (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ fun i =>
        (trivialRadicalCharacter ((Tᵢ) i)).inducingRepresentation (τS i).obj.representation
          ⟨((y : N̂) i : (σᵢ i).Extension), y.property i (Set.mem_univ i)⟩ (v i) :=
  Induction.productInducing_tprod _ _ y v

/-- The product of the blockwise determinant-power preimages, as an open subgroup of the product
of the block covers. -/
def blockPowerProductOpenSubgroup :
    letI : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
    OpenSubgroup (∀ i, (σᵢ i).Extension) :=
  letI : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  ⟨Subgroup.pi Set.univ fun i =>
      (determinantPowerPreimageOpenSubgroup n (σᵢ i) hn (Dᵢ i)).toSubgroup,
    isOpen_set_pi Set.finite_univ fun i _ =>
      (determinantPowerPreimageOpenSubgroup n (σᵢ i) hn (Dᵢ i)).isOpen⟩

/-- The inclusion of the product of the blockwise determinant-power preimages into the product of
the block covers, onto the product open subgroup. -/
def blockPowerProductInclusion :
    letI : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
    (N̂) →* blockPowerProductOpenSubgroup B hn κ H c Dᵢ where
  toFun y := ⟨fun i => (y i : (σᵢ i).Extension), fun i _ => (y i).property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem blockPowerProductInclusion_bijective :
    letI : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
    Function.Bijective (blockPowerProductInclusion B hn κ H c Dᵢ) := by
  let : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  refine ⟨fun y y' h => ?_, fun x => ⟨fun i => ⟨x.val i, x.property i (Set.mem_univ i)⟩, rfl⟩⟩
  funext i
  exact Subtype.ext (congrFun (congrArg Subtype.val h) i)

theorem blockPowerProductInclusion_continuous_isOpenMap :
    letI : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
    letI : ∀ i, TopologicalSpace (powerFactorPreimage B n κ H c i) :=
      fun i => powerFactorPreimageTopology B n κ H c i (Dᵢ i)
    Continuous (blockPowerProductInclusion B hn κ H c Dᵢ) ∧
      IsOpenMap (blockPowerProductInclusion B hn κ H c Dᵢ) := by
  let : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  let : ∀ i, TopologicalSpace (powerFactorPreimage B n κ H c i) :=
    fun i => powerFactorPreimageTopology B n κ H c i (Dᵢ i)
  let f := blockPowerProductInclusion B hn κ H c Dᵢ
  have hc : Continuous f :=
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
  let g : blockPowerProductOpenSubgroup B hn κ H c Dᵢ → N̂ :=
    fun x i => ⟨(x : ∀ i, (σᵢ i).Extension) i, x.property i (Set.mem_univ i)⟩
  have hg : Continuous g :=
    continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  let e : N̂ ≃ₜ _ :=
    { toFun := f
      invFun := g
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := hc
      continuous_invFun := hg }
  exact ⟨hc, e.isOpenMap⟩

/-- The tensor product of the restrictions of the normalized block inductions to the
determinant-power preimages is smooth induction, on the product of these preimages, from the
tuples in the covered parabolics, of the external tensor product of the normalized inducing
actions. -/
def blockInductionPowerTensorEquiv (hS : ∀ i, 0 < B.size i)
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
        (blockPowerInducing B S hn κ H c Dᵢ ε τS)) := by
  let : ∀ i, TopologicalSpace (σᵢ i).Extension := fun i => (Dᵢ i).topology
  let : ∀ i, IsTopologicalGroup (σᵢ i).Extension := fun i => (Dᵢ i).isTopologicalGroup
  let : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  let : ∀ i, LocallyCompactSpace (σᵢ i).Extension := fun i => (Dᵢ i).locallyCompactSpace
  let : ∀ i, NonarchimedeanGroup (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_nonarchimedean F (B.size i)
  let : ∀ i, NonarchimedeanGroup (σᵢ i).Extension := fun i => (Dᵢ i).nonarchimedeanGroup
  let : ∀ i, TopologicalSpace (powerFactorPreimage B n κ H c i) :=
    fun i => powerFactorPreimageTopology B n κ H c i (Dᵢ i)
  let : ∀ i, CompactSpace (Induction.LeftQuotient ((Tᵢ) i).P) :=
    fun i => kpParabolic_compactSpace (σᵢ i) (Dᵢ i) hn (S i)
  let P := fun i => ((Tᵢ) i).P
  let α := fun i =>
    (trivialRadicalCharacter ((Tᵢ) i)).inducingRepresentation (τS i).obj.representation
  let K := blockPowerProductOpenSubgroup B hn κ H c Dᵢ
  let : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup K.toSubgroup)
  have hb := Induction.finiteProductTensorMap_bijective ℂ (Fin B.length)
    (fun i => (σᵢ i).Extension) P (fun i => (τS i).obj) α
  let E₁ := (Induction.finiteProductTensorMap P α).ofBijective hb
  have hPK : ∀ g : ∀ i, (σᵢ i).Extension, ∃ p : Subgroup.pi Set.univ P, ∃ k : K,
      g = (p : ∀ i, (σᵢ i).Extension) * (k : ∀ i, (σᵢ i).Extension) := by
    intro g
    choose p y h using fun i =>
      kpParabolic_factor_determinantPower (σᵢ i) (Dᵢ i) hn (S i) (hS i) (g i)
    exact ⟨⟨fun i => p i, fun i _ => (p i).property⟩,
      ⟨fun i => y i, fun i _ => (y i).property⟩, funext h⟩
  let β := Induction.openSubgroupInducingRepresentation (Subgroup.pi Set.univ P) K
    (Induction.productInducing P α)
  let E₂ := Induction.openSubgroupInductionEquiv (Subgroup.pi Set.univ P) K
    (Induction.productInducing P α) hPK
  let e := blockPowerProductInclusion B hn κ H c Dᵢ
  have he := blockPowerProductInclusion_continuous_isOpenMap B hn κ H c Dᵢ
  let Q := (Subgroup.pi Set.univ P).comap K.toSubgroup.subtype
  let E₃ := Induction.smoothQuotientInductionEquiv e
    (blockPowerProductInclusion_bijective B hn κ H c Dᵢ).2 Q β he.1 he.2
  let e₀ : ∀ i, Representation.Equiv
      (((kpNormalizedInduction (σᵢ i) (Dᵢ i) hn ε (S i)).obj (τS i)).obj.representation.comp
        (powerFactorPreimage B n κ H c i).subtype)
      ((Induction.smoothInduced (P i) (α i)).comp (powerFactorPreimage B n κ H c i).subtype) :=
    fun i => Representation.Equiv.refl _
  let E₀ : Representation.Equiv
      (FiniteTensor.external fun i =>
        (Induction.smoothInduced (P i) (α i)).comp (powerFactorPreimage B n κ H c i).subtype)
      ((FiniteTensor.external fun i => Induction.smoothInduced (P i) (α i)).comp
        (K.toSubgroup.subtype.comp e)) :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun g => LinearMap.ext fun v => rfl
  have hQ : Q.comap e = blockPowerParabolic B S hn κ H c Dᵢ := by
    ext y
    exact Iff.rfl
  let E₄ : Representation.Equiv (Induction.smoothInduced (Q.comap e) (β.comp (e.subgroupComap Q)))
      (Induction.smoothInduced (blockPowerParabolic B S hn κ H c Dᵢ)
        (blockPowerInducing B S hn κ H c Dᵢ ε τS)) :=
    Induction.smoothInducedCongr hQ fun y => rfl
  exact (((FiniteTensorFiltration.externalCongr e₀).trans E₀).trans
    ((FiniteTensorFiltration.compCongr E₁ (K.toSubgroup.subtype.comp e)).trans
      ((FiniteTensorFiltration.compCongr E₂ e).trans E₃))).trans E₄

end Langlands.KazhdanPatterson
