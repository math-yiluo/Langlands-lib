import Langlands.Covering.KazhdanPatterson.RefinedBlockPowerTensor
import Langlands.Covering.KazhdanPatterson.RefinedCoverFirstAdjunction
import Langlands.Covering.KazhdanPatterson.RefinedCoverJacquetRepresentation
import Langlands.Covering.KazhdanPatterson.RefinedPowerLeviAssembly

/-! # Fine power tensors in quotients of the covered relative Jacquet module -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "σ" => (G) r
local notation "C" => B.flatten S
local notation "κ" => fun i => K (B.size i)
local notation "η" => fun i j => K ((S i).size j)
local notation "η₀" => fun k => K ((C).size k)
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "Mᵢ" => fun i => leviPreimage (S i) ((G) (B.size i))
local notation "Uᵢ" => fun i => (blockRadicalSection n hn hA (S i) ((G) (B.size i))).val.range
local notation "Nᵢ" => fun i => coveredLeviPowerSubgroup (S i) n ((G) (B.size i))
local notation "M" => Subgroup.pi Set.univ Mᵢ
local notation "U" => blockCoverRefinedRadical B S n hn hA κ H c
local notation "Q" => (blockCoverPowerSubgroup B n κ H c).subgroupOf M
local notation "R" => refinedCoveredRadical B S n hn hA σ
local notation "L" => (leviPreimage C σ).subgroupOf (leviPreimage B σ)
local notation "N₀" => coveredLeviPowerSubgroup C n σ

variable (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData
    (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((B.flatten S).leviEmbedding F))
  (hB : 0 < B.length) (hS : ∀ i, 0 < (S i).length) (hC : 0 < (B.flatten S).length)
  (π : ∀ i : Fin B.length, letI := (D (B.size i)).topology
      GenuineSmoothRep.{u, u, u} (inl ((K (B.size i)).pointwiseMul (determinantTwist H c))) ε)
  (τ : letI := (D r).topology
    GenuineSmoothRep.{u, u, u}
      (leviPreimageCoefficientInclusion B ((K r).pointwiseMul (determinantTwist H c))) ε)
  (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))

local notation "Dᵢ" => fun i => D (B.size i)
local notation "αᵢ" => nestedRankRep B S K H c ε D α
local notation "E₀" => coveredLeviBlockPowerTensor C n σ hn (D r) ε
  η₀ H c m₀ hA (fun k => D ((C).size k)) hC α
local notation "Eᵢ" => fun i => coveredLeviBlockPowerTensor (S i) n ((G) (B.size i)) hn
  (D (B.size i)) ε ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) (αᵢ i)
local notation "E" => coveredLeviBlockPowerTensor B n σ hn (D r) ε κ H c m hA Dᵢ hB π
local notation "τ₀" => (coveredLeviPowerRestriction B n σ (D r) ε).obj τ

variable
  (hL : (leviPreimage (B.flatten S) ((K r).pointwiseMul (determinantTwist H c))).subgroupOf
      (leviPreimage B ((K r).pointwiseMul (determinantTwist H c))) ≤
    Subgroup.normalizer (refinedCoveredRadical B S n hn (fun a : rootsOfUnity n F => Subtype.ext a.property)
      ((K r).pointwiseMul (determinantTwist H c))))
  (χ : (leviPreimage (B.flatten S) ((K r).pointwiseMul (determinantTwist H c))).subgroupOf
      (leviPreimage B ((K r).pointwiseMul (determinantTwist H c))) →* ℂˣ)
  (χᵢ : ∀ i, leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c)) →* ℂˣ)

local notation "Jᵢ" => fun i => Jacquet.characterTwistedAction (π i).obj.representation
  (Uᵢ i) (Mᵢ i) (innerLevi_le_normalizer B S hn κ H c Dᵢ i) (χᵢ i)
local notation "J" => Jacquet.characterTwistedAction τ.obj.representation R L hL χ
local notation "p" => refinedPowerToFineLevi B S σ κ H c m hB
local notation "p₀" => flattenedPowerLeviProjection B S K H c m₀ hC
local notation "γ" => (Subgroup.subgroupOfEquivOfLe (leviPreimage_flatten_le B S σ)).symm.toMonoidHom

variable
  (hχ : ∀ x : (blockCoverPowerSubgroup B n (fun i => K (B.size i)) H c).subgroupOf
      (Subgroup.pi Set.univ
        (fun i => leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c)))),
    χ (refinedPowerToFineLevi B S ((K r).pointwiseMul (determinantTwist H c))
        (fun i => K (B.size i)) H c m hB x) =
      FiniteTensor.productCharacter
        (fun i => leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c))) χᵢ x.val)
  (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
  (hm₀ : ∀ g, m₀.cochain g = 1)
  (f : letI := (D r).topology
    (coveredLeviBlockPowerTensor B n ((K r).pointwiseMul (determinantTwist H c)) hn (D r) ε
      (fun i => K (B.size i)) H c m (fun a : rootsOfUnity n F => Subtype.ext a.property)
      (fun i => D (B.size i)) hB π).obj ⟶
    ((coveredLeviPowerRestriction B n ((K r).pointwiseMul (determinantTwist H c)) (D r) ε).obj τ).obj)
  (fᵢ : ∀ i : Fin B.length, letI := (D (B.size i)).topology
    IntertwiningMap
      (coveredLeviBlockPowerTensor (S i) n ((K (B.size i)).pointwiseMul (determinantTwist H c)) hn
        (D (B.size i)) ε (fun j => K ((S i).size j)) H c (mᵢ i)
        (fun a : rootsOfUnity n F => Subtype.ext a.property) (fun j => D ((S i).size j)) (hS i)
        (nestedRankRep B S K H c ε D α i)).obj.representation
      ((Jacquet.characterTwistedAction (π i).obj.representation
          (blockRadicalSection n hn (fun a : rootsOfUnity n F => Subtype.ext a.property) (S i)
            ((K (B.size i)).pointwiseMul (determinantTwist H c))).val.range
          (leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c)))
          (innerLevi_le_normalizer B S hn (fun i => K (B.size i)) H c (fun i => D (B.size i)) i)
          (χᵢ i)).comp
        (coveredLeviPowerSubgroup (S i) n
          ((K (B.size i)).pointwiseMul (determinantTwist H c))).subtype))

/-- An external tensor of restricted actions is the external tensor of the
original actions at the coordinatewise images. -/
private theorem external_comp_apply {ι : Type*} {Γ Γ' : ι → Type*} [∀ i, Group (Γ i)]
    [∀ i, Group (Γ' i)] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (Γ i) (V i)) (φ : ∀ i, Γ' i →* Γ i) (g : ∀ i, Γ' i) :
    FiniteTensor.external (fun i => (ρ i).comp (φ i)) g =
      FiniteTensor.external ρ (fun i => φ i (g i)) := rfl

include hχ f fᵢ in
/-- The composite of the nested comparison, the inner Jacquet maps and the
tensor map of inner Jacquet modules into the relative Jacquet module. -/
def refinedJacquetPowerTensorLinearMap :
    letI := (D r).topology
    (E₀).obj →ₗ[ℂ] Jacquet.Coinvariants τ.obj.representation R :=
  letI : TopologicalSpace (σ).Extension := (D r).topology
  letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  (innerJacquetTensorIntertwiner B S σ (D r) hn ε κ H c m Dᵢ hB π τ f hL χ χᵢ hχ).toLinearMap ∘ₗ
    ((FiniteTensor.externalMap fᵢ).toLinearMap ∘ₗ
      (refinedBlockPowerTensorEquiv B S K hn H c ε D α m₀ mᵢ hC hS).toLinearMap)

local notation "Lmap" => refinedJacquetPowerTensorLinearMap B S K hn H c ε D m mᵢ m₀ hB hS hC
  π τ α hL χ χᵢ hχ f fᵢ

set_option maxHeartbeats 850000 in
include hχ hm hmᵢ hm₀ f fᵢ in
/-- On a flat determinant-power tuple, the composite map intertwines the
flat power tensor with the relative Jacquet action. -/
theorem refinedJacquetPowerTensorLinearMap_action
    (y : ∀ k, powerFactorPreimage C n η₀ H c k) (v : letI := (D r).topology; (E₀).obj) :
    letI := (D r).topology
    Lmap ((E₀).obj.representation (p₀ y) v) = J (γ (p₀ y).val) (Lmap v) := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let t := refinedBlockPowerTensorEquiv B S K hn H c ε D α m₀ mᵢ hC hS
  let f' := FiniteTensor.externalMap fᵢ
  let g := innerJacquetTensorIntertwiner B S σ (D r) hn ε κ H c m Dᵢ hB π τ f hL χ χᵢ hχ
  let x := flattenedPowerToRefinedPower B S K H c mᵢ hS y
  let y' := refinedRankPowerTuple B S K n H c y
  let zᵢ : ∀ i, coveredLeviPowerSubgroup (S i) n ((G) (B.size i)) := fun i =>
    coveredLeviPowerEquiv (S i) n ((G) (B.size i))
      ((localAmbientPowerPresentation (S i) n ((η) i) H c ((G) (B.size i))
        (mᵢ i) hA (hS i)).projection (y' i))
  have h1 : t ((E₀).obj.representation (p₀ y) v) =
      FiniteTensor.external (fun i => ((Eᵢ) i).obj.representation) zᵢ (t v) :=
    refinedBlockPowerTensorEquiv_apply_action B S K hn H c ε D α m₀ mᵢ hC hS y v
  have h2 : f' (FiniteTensor.external (fun i => ((Eᵢ) i).obj.representation) zᵢ (t v)) =
      FiniteTensor.external (fun i => ((Jᵢ) i).comp ((Nᵢ) i).subtype) zᵢ (f' (t v)) :=
    LinearMap.congr_fun (f'.isIntertwining' zᵢ) (t v)
  have hcoord : (fun i => ((Nᵢ) i).subtype (zᵢ i)) =
      FiniteTensor.productSubgroupCoordinates Mᵢ x.val :=
    funext fun _ => Subtype.ext rfl
  have h3 : FiniteTensor.external (fun i => ((Jᵢ) i).comp ((Nᵢ) i).subtype) zᵢ (f' (t v)) =
      FiniteTensor.external Jᵢ (FiniteTensor.productSubgroupCoordinates Mᵢ x.val) (f' (t v)) :=
    (LinearMap.congr_fun (external_comp_apply Jᵢ (fun i => ((Nᵢ) i).subtype) zᵢ) (f' (t v))).trans
      (congrArg (fun a => FiniteTensor.external Jᵢ a (f' (t v))) hcoord)
  have h4 : g (FiniteTensor.external Jᵢ (FiniteTensor.productSubgroupCoordinates Mᵢ x.val)
      (f' (t v))) = J (p x) (g (f' (t v))) :=
    LinearMap.congr_fun (g.isIntertwining' x) (f' (t v))
  have h5 : p x = γ (p₀ y).val :=
    refinedPowerToFineLevi_flattenedPowerToRefinedPower B S K H c m mᵢ m₀ hB hS hC hm hmᵢ hm₀ y
  change g (f' (t ((E₀).obj.representation (p₀ y) v))) = J (γ (p₀ y).val) (g (f' (t v)))
  exact (congrArg g ((congrArg f' h1).trans (h2.trans h3))).trans
    (h4.trans (congrArg (fun l => J l (g (f' (t v)))) h5))

set_option maxHeartbeats 400000 in
include hχ hm hmᵢ hm₀ f fᵢ in
/-- The intertwining identity transported along an equality of flat power
elements. -/
theorem refinedJacquetPowerTensorLinearMap_map_of_eq
    (y : ∀ k, powerFactorPreimage C n η₀ H c k) (z : coveredLeviPowerSubgroup C n σ)
    (hy : p₀ y = z) (v : letI := (D r).topology; (E₀).obj) :
    letI := (D r).topology
    Lmap ((E₀).obj.representation z v) = ((J).comp ((γ).comp (N₀).subtype)) z (Lmap v) :=
  letI : TopologicalSpace (σ).Extension := (D r).topology
  (congrArg (fun w => Lmap ((E₀).obj.representation w v)) hy.symm).trans
    ((refinedJacquetPowerTensorLinearMap_action B S K hn H c ε D m mᵢ m₀ hB hS hC π τ α
      hL χ χᵢ hχ hm hmᵢ hm₀ f fᵢ y v).trans
      (congrArg (fun w => ((J).comp ((γ).comp (N₀).subtype)) w (Lmap v)) hy))

set_option maxHeartbeats 400000 in
include hχ hm hmᵢ hm₀ f fᵢ in
/-- The composite map intertwines the flat power tensor with the relative
Jacquet action at every element of the covered flat power subgroup. -/
theorem refinedJacquetPowerTensorLinearMap_map
    (z : coveredLeviPowerSubgroup C n σ) (v : letI := (D r).topology; (E₀).obj) :
    letI := (D r).topology
    Lmap ((E₀).obj.representation z v) = ((J).comp ((γ).comp (N₀).subtype)) z (Lmap v) :=
  (flattenedPowerLeviProjection_surjective B S K H c m₀ hC z).elim fun y hy =>
    refinedJacquetPowerTensorLinearMap_map_of_eq B S K hn H c ε D m mᵢ m₀ hB hS hC π τ α
      hL χ χᵢ hχ hm hmᵢ hm₀ f fᵢ y z hy v

include hχ hm hmᵢ hm₀ f fᵢ in
/-- The maps from the inner power tensors to the inner Jacquet factors
assemble to a map from the flat power tensor to the normalized relative
Jacquet module. -/
def refinedJacquetPowerTensorMap :
    letI := (D r).topology
    IntertwiningMap (E₀).obj.representation ((J).comp ((γ).comp (N₀).subtype)) :=
  letI : TopologicalSpace (σ).Extension := (D r).topology
  { toLinearMap := Lmap
    isIntertwining' := fun z => LinearMap.ext
      (refinedJacquetPowerTensorLinearMap_map B S K hn H c ε D m mᵢ m₀ hB hS hC π τ α
        hL χ χᵢ hχ hm hmᵢ hm₀ f fᵢ z) }

local notation "A" => FiniteTensor.external (fun i => (π i).obj.representation)
local notation "Jprod" => Jacquet.characterTwistedAction A U M
  (FiniteTensor.productSubgroup_le_normalizer Uᵢ Mᵢ (innerLevi_le_normalizer B S hn κ H c Dᵢ))
  (FiniteTensor.productCharacter Mᵢ χᵢ)

set_option maxHeartbeats 850000 in
include hχ hm hmᵢ hm₀ in
/-- Any nonzero quotient of the covered relative Jacquet representation
receives a nonzero map from the flattened power tensor when each inner
power tensor has a nonzero map into its Jacquet factor. -/
theorem exists_refinedJacquetPowerTensorMap_ne_zero
    (hτ : letI := (D r).topology; τ.obj.IsIrreducible)
    (hf : letI := (D r).topology; ∃ v, SmoothRep.hom f v ≠ 0)
    (hᵢ : ∀ i, letI := (D (B.size i)).topology; ∃ v, fᵢ i v ≠ 0)
    (hsource : letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
      (Jprod).IsIrreducible)
    (hχall : ∀ w : M, χ (fineBlockCoverLift B S σ κ H c m w) = FiniteTensor.productCharacter Mᵢ χᵢ w)
    {Y : Type u} [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ L Y)
    (q : letI := (D r).topology; IntertwiningMap J ρ)
    (hq : letI := (D r).topology; q ≠ 0) :
    letI := (D r).topology
    ∃ (f₀ : IntertwiningMap (E₀).obj.representation (ρ.comp ((γ).comp (N₀).subtype))) (v : (E₀).obj),
      f₀ v ≠ 0 := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let t := refinedBlockPowerTensorEquiv B S K hn H c ε D α m₀ mᵢ hC hS
  let t' := FiniteTensor.productJacquetActionEquiv (fun i => (π i).obj.representation)
    Uᵢ Mᵢ (innerLevi_le_normalizer B S hn κ H c Dᵢ) χᵢ
  let rmap := blockTensorRelativeCoinvariantMap B S σ (D r) hn ε κ H c m Dᵢ hB π τ f
  have hspan := span_blockTensorRelativeCoinvariantMap B S σ (D r) hn ε κ H c m Dᵢ hB π τ hτ f hf hL χ
  have hq' := Clifford.comp_ne_zero_of_spanning_image rmap q hq hspan
  choose v hv using hᵢ
  let y := PiTensorProduct.tprod ℂ v
  let x := t'.symm (FiniteTensor.externalMap fᵢ y)
  have hx : x ≠ 0 := by
    intro he
    have hzero : FiniteTensor.externalMap fᵢ y = 0 :=
      t'.symm.toLinearEquiv.injective (he.trans (map_zero _).symm)
    have hzero' : PiTensorProduct.tprod ℂ (fun i => fᵢ i (v i)) = 0 :=
      (FiniteTensor.externalMap_tprod fᵢ v).symm.trans hzero
    choose l hl using fun i => Module.Projective.exists_dual_eq_one ℂ (hv i)
    let L' := PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin B.length) ℂ).compLinearMap l)
    have hOne : L' (PiTensorProduct.tprod ℂ (fun i => fᵢ i (v i))) = 1 := by
      rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiAlgebra_apply]
      exact Finset.prod_eq_one fun i _ => hl i
    exact one_ne_zero (hOne.symm.trans ((congrArg L' hzero').trans (map_zero _)))
  obtain ⟨w, hw⟩ := exists_blockTensorPowerTranslate_ne_zero B S σ (D r) hn ε κ H c m
    Dᵢ hB π τ f hL χ χᵢ hχall ρ q hsource hq' x hx
  let f' := blockTensorPowerTranslate B S σ (D r) hn ε κ H c m Dᵢ hB π τ f w
  let q' : IntertwiningMap ((J).comp ((γ).comp (N₀).subtype)) (ρ.comp ((γ).comp (N₀).subtype)) :=
    ⟨q.toLinearMap, fun z => q.isIntertwining' (γ z.val)⟩
  let g := refinedJacquetPowerTensorMap B S K hn H c ε D m mᵢ m₀ hB hS hC π τ α
    hL χ χᵢ hχ hm hmᵢ hm₀ f' fᵢ
  refine ⟨q'.comp g, t.symm y, ?_⟩
  change q (blockTensorRelativeCoinvariantMap B S σ (D r) hn ε κ H c m Dᵢ hB π τ f'
    (t'.symm (FiniteTensor.externalMap fᵢ (t (t.symm y))))) ≠ 0
  intro h
  exact hw ((congrArg (fun u => q (blockTensorRelativeCoinvariantMap B S σ (D r) hn ε κ H c m Dᵢ
    hB π τ f' (t'.symm (FiniteTensor.externalMap fᵢ u)))) (t.apply_symm_apply y)).symm.trans h)

end Langlands.KazhdanPatterson
