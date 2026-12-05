import Langlands.Covering.KazhdanPatterson.RefinedCoveredTensorQuotient
import Langlands.Covering.KazhdanPatterson.KPCoveredLeviTensorDecomposition
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso
import Langlands.Representation.Tensor.ProductFiltration
import Langlands.Representation.Tensor.SmoothSubquotients
import Langlands.Representation.Filtration.SubsingletonProof
import Langlands.Representation.Exponents.WeylBranchExcessMultiplicity
import Langlands.Representation.Whittaker.FiniteLengthBilinearBounds
import Langlands.Representation.Parabolic.ProductReversalFactorsProof
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Tensor.FiniteProperties
import Langlands.Representation.Clifford.Twist

/-! # Irreducible quotients of relative Jacquet modules of metaplectic tensor products

Let `τ = (π₁ ⊗ ⋯ ⊗ πₖ)_ω` be a metaplectic tensor product on the covered standard Levi of a
block shape `B`, and let `C` be the flattening of a refinement `S` of `B`. Every irreducible
quotient `X` of the normalized relative Jacquet module of `τ` along `C` is a metaplectic tensor
product of a flattened family `α`, and for every block `i` the representations `α` of the
subblocks of `i` form a metaplectic tensor product that is an irreducible subquotient of the
normalized Jacquet module of `πᵢ` along `S i`. -/

noncomputable section

namespace Langlands

namespace ObjectRepFiltration

universe uK uG uV uW

variable {k : Type uK} [Field k] {G : Type uG} [Monoid G] {A : Rep.{uV} k G} {N : ℕ}
  {W : Type uW} [AddCommGroup W] [Module k W]

/-- A nonzero linear map on a filtered representation vanishes on some step of the filtration
but not on the next one. -/
theorem exists_step_vanishing (s : ObjectRepFiltration A N) (Φ : A →ₗ[k] W) (hΦ : Φ ≠ 0) :
    ∃ j : Fin N, (∀ v ∈ (s.subrepresentation j.castSucc).toSubmodule, Φ v = 0) ∧
      ∃ v ∈ (s.subrepresentation j.succ).toSubmodule, Φ v ≠ 0 := by
  classical
  let P : ℕ → Prop := fun i =>
    ∃ h : i < N + 1, ∃ v ∈ (s.subrepresentation ⟨i, h⟩).toSubmodule, Φ v ≠ 0
  have hP : ∃ i, P i := by
    obtain ⟨v, hv⟩ : ∃ v, Φ v ≠ 0 := by
      by_contra! h
      exact hΦ (LinearMap.ext h)
    refine ⟨N, Nat.lt_succ_self N, v, ?_, hv⟩
    have hlast : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N := rfl
    rw [hlast, subrepresentation_last]
    exact Submodule.mem_top
  let i₀ := Nat.find hP
  obtain ⟨hi₀, v, hv, hΦv⟩ := Nat.find_spec hP
  have hpos : i₀ ≠ 0 := by
    intro h0
    have hmem : v ∈ (s.subrepresentation ⟨i₀, hi₀⟩).toSubmodule := hv
    have h0' : (⟨i₀, hi₀⟩ : Fin (N + 1)) = 0 := Fin.ext h0
    rw [h0', subrepresentation_zero] at hmem
    have hv0 : v = 0 := (Submodule.mem_bot k).mp hmem
    exact hΦv (by rw [hv0, map_zero])
  have hlt : i₀ - 1 < N := by omega
  refine ⟨⟨i₀ - 1, hlt⟩, ?_, ?_⟩
  · intro w hw
    by_contra hne
    have hmin := Nat.find_min hP (show i₀ - 1 < i₀ by omega)
    exact hmin ⟨by omega, w, hw, hne⟩
  · have hsucc : (Fin.succ (⟨i₀ - 1, hlt⟩ : Fin N)) = ⟨i₀, hi₀⟩ := Fin.ext (by simp; omega)
    rw [hsucc]
    exact ⟨v, hv, hΦv⟩

theorem gradedLift_ker_le (s : ObjectRepFiltration A N) (j : Fin N) (Φ : A →ₗ[k] W)
    (hΦ : ∀ v ∈ (s.subrepresentation j.castSucc).toSubmodule, Φ v = 0) :
    LinearMap.ker (s.gradedProjection j).hom.toLinearMap ≤
      LinearMap.ker (Φ ∘ₗ (s.subrepresentation j.succ).toSubmodule.subtype) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  exact hΦ _ ((s.gradedProjection_eq_zero_iff j v).mp hv)

/-- A linear map vanishing on the lower step of a graded piece descends to the graded piece. -/
def gradedLift (s : ObjectRepFiltration A N) (j : Fin N) (Φ : A →ₗ[k] W)
    (hΦ : ∀ v ∈ (s.subrepresentation j.castSucc).toSubmodule, Φ v = 0) :
    s.gradedRepresentation j →ₗ[k] W :=
  (LinearMap.ker (s.gradedProjection j).hom.toLinearMap).liftQ
      (Φ ∘ₗ (s.subrepresentation j.succ).toSubmodule.subtype) (gradedLift_ker_le s j Φ hΦ) ∘ₗ
    ((s.gradedProjection j).hom.toLinearMap.quotKerEquivOfSurjective
      (s.gradedProjection_surjective j)).symm.toLinearMap

theorem gradedLift_apply (s : ObjectRepFiltration A N) (j : Fin N) (Φ : A →ₗ[k] W)
    (hΦ : ∀ v ∈ (s.subrepresentation j.castSucc).toSubmodule, Φ v = 0)
    (v : (s.subrepresentation j.succ).toSubmodule) :
    s.gradedLift j Φ hΦ ((s.gradedProjection j).hom v) = Φ v := by
  have h : ((s.gradedProjection j).hom.toLinearMap.quotKerEquivOfSurjective
      (s.gradedProjection_surjective j)).symm ((s.gradedProjection j).hom v) =
        Submodule.Quotient.mk v := by
    apply ((s.gradedProjection j).hom.toLinearMap.quotKerEquivOfSurjective
      (s.gradedProjection_surjective j)).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  simp only [gradedLift, LinearMap.comp_apply, LinearEquiv.coe_coe]
  erw [h, Submodule.liftQ_apply]

/-- The descended map intertwines whenever the original map intertwines. -/
theorem gradedLift_intertwines (s : ObjectRepFiltration A N) (j : Fin N) (Φ : A →ₗ[k] W)
    (hΦ : ∀ v ∈ (s.subrepresentation j.castSucc).toSubmodule, Φ v = 0)
    {Γ : Type*} [Monoid Γ] (a : Γ →* G) (ξ : Representation k Γ W)
    (h : ∀ x v, Φ (A.ρ (a x) v) = ξ x (Φ v)) (x : Γ) (y : s.gradedRepresentation j) :
    s.gradedLift j Φ hΦ ((s.gradedRepresentation j).ρ (a x) y) =
      ξ x (s.gradedLift j Φ hΦ y) := by
  obtain ⟨v, rfl⟩ := s.gradedProjection_surjective j y
  have hi := (s.gradedProjection j).hom.isIntertwining _ _ (a x) v
  rw [← hi, gradedLift_apply, gradedLift_apply]
  exact h x v

/-- Comparison of the descents of two maps related by a translation and a linear map. -/
theorem gradedLift_translate (s : ObjectRepFiltration A N) (j : Fin N) (Φ Φ' : A →ₗ[k] W)
    (hΦ : ∀ v ∈ (s.subrepresentation j.castSucc).toSubmodule, Φ v = 0)
    (hΦ' : ∀ v ∈ (s.subrepresentation j.castSucc).toSubmodule, Φ' v = 0)
    (g : G) (T : W →ₗ[k] W) (h : ∀ v, Φ' v = T (Φ (A.ρ g v)))
    (y : s.gradedRepresentation j) :
    s.gradedLift j Φ' hΦ' y = T (s.gradedLift j Φ hΦ ((s.gradedRepresentation j).ρ g y)) := by
  obtain ⟨v, rfl⟩ := s.gradedProjection_surjective j y
  have hi := (s.gradedProjection j).hom.isIntertwining _ _ g v
  rw [← hi, gradedLift_apply, gradedLift_apply]
  exact h v

section Group

variable {k : Type uK} [Field k] {G : Type uG} [Group G] {A : Rep.{uV} k G} {N : ℕ}
  {W : Type uW} [AddCommGroup W] [Module k W]

/-- If a linear map descends to an irreducible graded piece on which it is nonzero, then it is
nonzero on some translate of any given nonzero vector of that graded piece. -/
theorem exists_gradedLift_apply_ne_zero (s : ObjectRepFiltration A N) (j : Fin N)
    (Φ : A →ₗ[k] W) (hΦ : ∀ v ∈ (s.subrepresentation j.castSucc).toSubmodule, Φ v = 0)
    (hne : ∃ v ∈ (s.subrepresentation j.succ).toSubmodule, Φ v ≠ 0)
    (hirr : (s.gradedRepresentation j).ρ.IsIrreducible) {y : s.gradedRepresentation j}
    (hy : y ≠ 0) :
    ∃ g : G, s.gradedLift j Φ hΦ ((s.gradedRepresentation j).ρ g y) ≠ 0 := by
  by_contra! h
  obtain ⟨v, hv, hΦv⟩ := hne
  have hspan := FiniteIndexRestriction.span_orbit_eq_top (s.gradedRepresentation j).ρ hirr hy
  have hle : Submodule.span k (Set.range fun g => (s.gradedRepresentation j).ρ g y) ≤
      LinearMap.ker (s.gradedLift j Φ hΦ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact h g
  rw [hspan] at hle
  have hmem := hle (Submodule.mem_top (x := (s.gradedProjection j).hom ⟨v, hv⟩))
  rw [LinearMap.mem_ker, gradedLift_apply] at hmem
  exact hΦv hmem

end Group

end ObjectRepFiltration

end Langlands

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

section PowerTensorMap

variable (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData
    (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((B.flatten S).leviEmbedding F))
  (hB : 0 < B.length) (hS : ∀ i, 0 < (S i).length) (hC : 0 < (B.flatten S).length)
  (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))

local notation "αᵢ" => nestedRankRep B S K H c ε D α
local notation "E₀" => coveredLeviBlockPowerTensor C n σ hn (D r) ε
  η₀ H c m₀ hA (fun k => D ((C).size k)) hC α
local notation "Eᵢ" => fun i => coveredLeviBlockPowerTensor (S i) n ((G) (B.size i)) hn
  (D (B.size i)) ε ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) (αᵢ i)
local notation "p" => refinedPowerToFineLevi B S σ κ H c m hB
local notation "p₀" => flattenedPowerLeviProjection B S K H c m₀ hC
local notation "γ" => (Subgroup.subgroupOfEquivOfLe (leviPreimage_flatten_le B S σ)).symm.toMonoidHom

variable {W : Fin B.length → Type u} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  (ρᵢ : ∀ i, Representation ℂ
    (leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c))) (W i))
  {Y : Type u} [AddCommGroup Y] [Module ℂ Y]
  (ρ : Representation ℂ
    ((leviPreimage (B.flatten S) ((K r).pointwiseMul (determinantTwist H c))).subgroupOf
      (leviPreimage B ((K r).pointwiseMul (determinantTwist H c)))) Y)
  (Ψ : IntertwiningMap ((FiniteTensor.external ρᵢ).comp
      ((FiniteTensor.productSubgroupCoordinates
        (fun i => leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c)))).comp
        ((blockCoverPowerSubgroup B n (fun i => K (B.size i)) H c).subgroupOf
          (Subgroup.pi Set.univ
            (fun i => leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c))))).subtype))
    (ρ.comp (refinedPowerToFineLevi B S ((K r).pointwiseMul (determinantTwist H c))
      (fun i => K (B.size i)) H c m hB)))
  (gᵢ : ∀ i : Fin B.length, letI := (D (B.size i)).topology
    IntertwiningMap
      (coveredLeviBlockPowerTensor (S i) n ((K (B.size i)).pointwiseMul (determinantTwist H c)) hn
        (D (B.size i)) ε (fun j => K ((S i).size j)) H c (mᵢ i)
        (fun a : rootsOfUnity n F => Subtype.ext a.property) (fun j => D ((S i).size j)) (hS i)
        (nestedRankRep B S K H c ε D α i)).obj.representation
      ((ρᵢ i).comp (coveredLeviPowerSubgroup (S i) n
          ((K (B.size i)).pointwiseMul (determinantTwist H c))).subtype))

include Ψ gᵢ in
/-- The composite of the nested comparison, the inner power tensor maps and a map of the
external tensor product of the inner targets that intertwines the power subgroup of the
product of the inner Levis. -/
def relativeJacquetPowerTensorLinearMap :
    letI := (D r).topology
    (E₀).obj →ₗ[ℂ] Y :=
  letI : TopologicalSpace (σ).Extension := (D r).topology
  letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  Ψ.toLinearMap ∘ₗ
    ((FiniteTensor.externalMap gᵢ).toLinearMap ∘ₗ
      (refinedBlockPowerTensorEquiv B S K hn H c ε D α m₀ mᵢ hC hS).toLinearMap)

local notation "Lmap" => relativeJacquetPowerTensorLinearMap B S K hn H c ε D m mᵢ m₀ hB hS hC α ρᵢ ρ Ψ gᵢ

set_option maxHeartbeats 850000 in
/-- On a flat determinant-power tuple, the composite map intertwines the flat power tensor
with the representation of the covered fine Levi. -/
theorem relativeJacquetPowerTensorLinearMap_action
    (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
    (hm₀ : ∀ g, m₀.cochain g = 1)
    (y : ∀ k, powerFactorPreimage C n η₀ H c k) (v : letI := (D r).topology; (E₀).obj) :
    letI := (D r).topology
    Lmap ((E₀).obj.representation (p₀ y) v) = ρ (γ (p₀ y).val) (Lmap v) := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let t := refinedBlockPowerTensorEquiv B S K hn H c ε D α m₀ mᵢ hC hS
  let f' := FiniteTensor.externalMap gᵢ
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
      FiniteTensor.external (fun i => (ρᵢ i).comp ((Nᵢ) i).subtype) zᵢ (f' (t v)) :=
    LinearMap.congr_fun (f'.isIntertwining' zᵢ) (t v)
  have hcoord : (fun i => ((Nᵢ) i).subtype (zᵢ i)) =
      FiniteTensor.productSubgroupCoordinates Mᵢ x.val :=
    funext fun _ => Subtype.ext rfl
  have h3 : FiniteTensor.external (fun i => (ρᵢ i).comp ((Nᵢ) i).subtype) zᵢ (f' (t v)) =
      FiniteTensor.external ρᵢ (FiniteTensor.productSubgroupCoordinates Mᵢ x.val) (f' (t v)) :=
    (LinearMap.congr_fun (external_comp_apply ρᵢ (fun i => ((Nᵢ) i).subtype) zᵢ) (f' (t v))).trans
      (congrArg (fun a => FiniteTensor.external ρᵢ a (f' (t v))) hcoord)
  have h4 : Ψ (FiniteTensor.external ρᵢ (FiniteTensor.productSubgroupCoordinates Mᵢ x.val)
      (f' (t v))) = ρ (p x) (Ψ (f' (t v))) :=
    LinearMap.congr_fun (Ψ.isIntertwining' x) (f' (t v))
  have h5 : p x = γ (p₀ y).val :=
    refinedPowerToFineLevi_flattenedPowerToRefinedPower B S K H c m mᵢ m₀ hB hS hC hm hmᵢ hm₀ y
  change Ψ (f' (t ((E₀).obj.representation (p₀ y) v))) = ρ (γ (p₀ y).val) (Ψ (f' (t v)))
  exact (congrArg Ψ ((congrArg f' h1).trans (h2.trans h3))).trans
    (h4.trans (congrArg (fun l => ρ l (Ψ (f' (t v)))) h5))

set_option maxHeartbeats 400000 in
/-- The intertwining identity transported along an equality of flat power elements. -/
theorem relativeJacquetPowerTensorLinearMap_map_of_eq
    (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
    (hm₀ : ∀ g, m₀.cochain g = 1)
    (y : ∀ k, powerFactorPreimage C n η₀ H c k) (z : coveredLeviPowerSubgroup C n σ)
    (hy : p₀ y = z) (v : letI := (D r).topology; (E₀).obj) :
    letI := (D r).topology
    Lmap ((E₀).obj.representation z v) = (ρ.comp ((γ).comp (N₀).subtype)) z (Lmap v) :=
  letI : TopologicalSpace (σ).Extension := (D r).topology
  (congrArg (fun w => Lmap ((E₀).obj.representation w v)) hy.symm).trans
    ((relativeJacquetPowerTensorLinearMap_action B S K hn H c ε D m mᵢ m₀ hB hS hC α ρᵢ ρ Ψ gᵢ
      hm hmᵢ hm₀ y v).trans
      (congrArg (fun w => (ρ.comp ((γ).comp (N₀).subtype)) w (Lmap v)) hy))

set_option maxHeartbeats 400000 in
/-- The composite map intertwines the flat power tensor with the representation of the
covered fine Levi at every element of the covered flat power subgroup. -/
theorem relativeJacquetPowerTensorLinearMap_map
    (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
    (hm₀ : ∀ g, m₀.cochain g = 1)
    (z : coveredLeviPowerSubgroup C n σ) (v : letI := (D r).topology; (E₀).obj) :
    letI := (D r).topology
    Lmap ((E₀).obj.representation z v) = (ρ.comp ((γ).comp (N₀).subtype)) z (Lmap v) :=
  (flattenedPowerLeviProjection_surjective B S K H c m₀ hC z).elim fun y hy =>
    relativeJacquetPowerTensorLinearMap_map_of_eq B S K hn H c ε D m mᵢ m₀ hB hS hC α ρᵢ ρ Ψ gᵢ
      hm hmᵢ hm₀ y z hy v

/-- The maps from the inner power tensors assemble to a map from the flat power tensor to
the representation of the covered fine Levi, read on the covered flat power subgroup. -/
def relativeJacquetPowerTensorMap
    (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
    (hm₀ : ∀ g, m₀.cochain g = 1) :
    letI := (D r).topology
    IntertwiningMap (E₀).obj.representation (ρ.comp ((γ).comp (N₀).subtype)) :=
  letI : TopologicalSpace (σ).Extension := (D r).topology
  { toLinearMap := Lmap
    isIntertwining' := fun z => LinearMap.ext
      (relativeJacquetPowerTensorLinearMap_map B S K hn H c ε D m mᵢ m₀ hB hS hC α ρᵢ ρ Ψ gᵢ
        hm hmᵢ hm₀ z) }

theorem relativeJacquetPowerTensorMap_apply
    (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
    (hm₀ : ∀ g, m₀.cochain g = 1) (v : letI := (D r).topology; (E₀).obj) :
    letI := (D r).topology
    relativeJacquetPowerTensorMap B S K hn H c ε D m mᵢ m₀ hB hS hC α ρᵢ ρ Ψ gᵢ hm hmᵢ hm₀ v =
      Ψ (FiniteTensor.externalMap gᵢ
        (refinedBlockPowerTensorEquiv B S K hn H c ε D α m₀ mᵢ hC hS v)) := rfl

end PowerTensorMap

section JacquetQuotient

variable (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length, letI := (D (B.size i)).topology
      GenuineSmoothRep.{u, u, u} (inl ((K (B.size i)).pointwiseMul (determinantTwist H c))) ε)
  (τ : letI := (D r).topology
    GenuineSmoothRep.{u, u, u}
      (leviPreimageCoefficientInclusion B ((K r).pointwiseMul (determinantTwist H c))) ε)

local notation "Dᵢ" => fun i => D (B.size i)
local notation "E" => coveredLeviBlockPowerTensor B n σ hn (D r) ε κ H c m hA Dᵢ hB π
local notation "τ₀" => (coveredLeviPowerRestriction B n σ (D r) ε).obj τ
local notation "d₀" => refinedCoveredDecomposition B S σ (D r) hn
local notation "χ₀" => refinedCoveredJacquetCharacter B S σ (D r) hn
local notation "χB" => fun i => kpBlockJacquetCharacter (S i) ((G) (B.size i)) (D (B.size i)) hn
local notation "J₀" => Jacquet.characterTwistedAction τ.obj.representation R L
  (d₀).levi_le_normalizer χ₀
local notation "Yᵢ" => fun i =>
  ((kpNormalizedJacquet ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i)).obj
local notation "Jᵢ" => fun i => Jacquet.characterTwistedAction (π i).obj.representation
  (Uᵢ i) (Mᵢ i) (innerLevi_le_normalizer B S hn κ H c Dᵢ i) (χB i)
local notation "A" => FiniteTensor.external (fun i => (π i).obj.representation)
local notation "Jprod" => Jacquet.characterTwistedAction A U M
  (FiniteTensor.productSubgroup_le_normalizer Uᵢ Mᵢ (innerLevi_le_normalizer B S hn κ H c Dᵢ))
  (FiniteTensor.productCharacter Mᵢ χB)
local notation "p" => refinedPowerToFineLevi B S σ κ H c m hB
local notation "lift" => fineBlockCoverLift B S σ κ H c m
local notation "coords" => FiniteTensor.productSubgroupCoordinates Mᵢ

include hB in
/-- The normalizing character of the relative Jacquet module at the lift of an inner Levi
tuple is the product of the normalizing characters of the inner Jacquet modules. -/
theorem refinedCoveredJacquetCharacter_fineBlockCoverLift (w : M) :
    χ₀ (lift w) = FiniteTensor.productCharacter Mᵢ χB w :=
  refinedCoveredInverseHalfCharacter_blockCoverLift B S σ (D r) hn κ H c m Dᵢ hB
    w.val (fun i => w.property i (Set.mem_univ _))

variable {X : Type u} [AddCommGroup X] [Module ℂ X]
  (ξ : Representation ℂ
    ((leviPreimage (B.flatten S) ((K r).pointwiseMul (determinantTwist H c))).subgroupOf
      (leviPreimage B ((K r).pointwiseMul (determinantTwist H c)))) X)
  (q : letI := (D r).topology
    IntertwiningMap
      (Jacquet.characterTwistedAction τ.obj.representation
        (refinedCoveredRadical B S n hn (fun a : rootsOfUnity n F => Subtype.ext a.property)
          ((K r).pointwiseMul (determinantTwist H c)))
        ((leviPreimage (B.flatten S) ((K r).pointwiseMul (determinantTwist H c))).subgroupOf
          (leviPreimage B ((K r).pointwiseMul (determinantTwist H c))))
        (refinedCoveredDecomposition B S ((K r).pointwiseMul (determinantTwist H c)) (D r)
          hn).levi_le_normalizer
        (refinedCoveredJacquetCharacter B S ((K r).pointwiseMul (determinantTwist H c)) (D r) hn))
      ξ)

/-- A map out of the relative Jacquet module, read on the external tensor product of the
inner normalized Jacquet modules through the image of a power tensor map `f`. -/
def blockJacquetTensorMap (f : letI := (D r).topology; (E).obj ⟶ (τ₀).obj) :
    PiTensorProduct ℂ (fun i => ((Yᵢ) i : Type u)) →ₗ[ℂ] X :=
  letI : TopologicalSpace (σ).Extension := (D r).topology
  letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  q.toLinearMap ∘ₗ blockTensorRelativeCoinvariantMap B S σ (D r) hn ε κ H c m Dᵢ hB π τ f ∘ₗ
    (FiniteTensor.productJacquetActionEquiv (fun i => (π i).obj.representation)
      Uᵢ Mᵢ (innerLevi_le_normalizer B S hn κ H c Dᵢ) χB).symm.toLinearEquiv.toLinearMap ∘ₗ
    (FiniteTensorFiltration.externalCongr (fun i =>
      kpNormalizedJacquetCoinvariantEquiv (S i) ((G) (B.size i)) (D (B.size i)) hn ε
        (π i))).toLinearEquiv.toLinearMap

local notation "Φ" => blockJacquetTensorMap B S K hn H c ε D m hB π τ ξ q

theorem blockJacquetTensorMap_isIntertwining (f : letI := (D r).topology; (E).obj ⟶ (τ₀).obj)
    (x : Q) (v : PiTensorProduct ℂ (fun i => ((Yᵢ) i : Type u))) :
    letI := (D r).topology
    letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
    Φ f (FiniteTensor.external (fun i => ((Yᵢ) i).representation) (coords x.val) v) =
      ξ (p x) (Φ f v) := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let t' := FiniteTensor.productJacquetActionEquiv (fun i => (π i).obj.representation)
    Uᵢ Mᵢ (innerLevi_le_normalizer B S hn κ H c Dᵢ) χB
  let g := FiniteTensorFiltration.externalCongr (fun i =>
    kpNormalizedJacquetCoinvariantEquiv (S i) ((G) (B.size i)) (D (B.size i)) hn ε (π i))
  let rmap := blockTensorRelativeCoinvariantMap B S σ (D r) hn ε κ H c m Dᵢ hB π τ f
  have hχ (y : Q) : χ₀ (p y) = FiniteTensor.productCharacter Mᵢ χB y.val :=
    refinedCoveredJacquetCharacter_fineBlockCoverLift B S K hn H c D m hB y.val
  have h1 : g (FiniteTensor.external (fun i => ((Yᵢ) i).representation) (coords x.val) v) =
      FiniteTensor.external Jᵢ (coords x.val) (g v) :=
    IntertwiningMap.isIntertwining _ _ g.toIntertwiningMap (coords x.val) v
  have h2 : t'.symm (FiniteTensor.external Jᵢ (coords x.val) (g v)) =
      Jprod x.val (t'.symm (g v)) :=
    IntertwiningMap.isIntertwining _ _ t'.symm.toIntertwiningMap x.val (g v)
  have h3 : rmap (Jprod x.val (t'.symm (g v))) = J₀ (p x) (rmap (t'.symm (g v))) :=
    blockTensorRelativeCoinvariantMap_isIntertwining B S σ (D r) hn ε κ H c m Dᵢ hB π τ f
      (d₀).levi_le_normalizer χ₀ χB hχ x (t'.symm (g v))
  have h4 : q (J₀ (p x) (rmap (t'.symm (g v)))) = ξ (p x) (q (rmap (t'.symm (g v)))) :=
    IntertwiningMap.isIntertwining _ _ q (p x) _
  change q (rmap (t'.symm (g (FiniteTensor.external (fun i => ((Yᵢ) i).representation)
    (coords x.val) v)))) = ξ (p x) (q (rmap (t'.symm (g v))))
  exact (congrArg (fun u => q (rmap (t'.symm u))) h1).trans
    ((congrArg (fun u => q (rmap u)) h2).trans ((congrArg q h3).trans h4))

theorem blockJacquetTensorMap_translate (f : letI := (D r).topology; (E).obj ⟶ (τ₀).obj)
    (w : M) (v : PiTensorProduct ℂ (fun i => ((Yᵢ) i : Type u))) :
    letI := (D r).topology
    letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
    Φ (blockTensorPowerTranslate B S σ (D r) hn ε κ H c m Dᵢ hB π τ f w) v =
      ξ (lift w) (Φ f (FiniteTensor.external (fun i => ((Yᵢ) i).representation)
        (coords w⁻¹) v)) := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let t' := FiniteTensor.productJacquetActionEquiv (fun i => (π i).obj.representation)
    Uᵢ Mᵢ (innerLevi_le_normalizer B S hn κ H c Dᵢ) χB
  let g := FiniteTensorFiltration.externalCongr (fun i =>
    kpNormalizedJacquetCoinvariantEquiv (S i) ((G) (B.size i)) (D (B.size i)) hn ε (π i))
  let rmap := blockTensorRelativeCoinvariantMap B S σ (D r) hn ε κ H c m Dᵢ hB π τ f
  have h0 := blockTensorRelativeCoinvariantMap_translate B S σ (D r) hn ε κ H c m Dᵢ hB π τ f
    (d₀).levi_le_normalizer χ₀ χB w
    (refinedCoveredJacquetCharacter_fineBlockCoverLift B S K hn H c D m hB w) (t'.symm (g v))
  have h1 : g (FiniteTensor.external (fun i => ((Yᵢ) i).representation) (coords w⁻¹) v) =
      FiniteTensor.external Jᵢ (coords w⁻¹) (g v) :=
    IntertwiningMap.isIntertwining _ _ g.toIntertwiningMap (coords w⁻¹) v
  have h2 : t'.symm (FiniteTensor.external Jᵢ (coords w⁻¹) (g v)) =
      Jprod w⁻¹ (t'.symm (g v)) :=
    IntertwiningMap.isIntertwining _ _ t'.symm.toIntertwiningMap w⁻¹ (g v)
  have h4 : q (J₀ (lift w) (rmap (Jprod w⁻¹ (t'.symm (g v))))) =
      ξ (lift w) (q (rmap (Jprod w⁻¹ (t'.symm (g v))))) :=
    IntertwiningMap.isIntertwining _ _ q (lift w) _
  change q (blockTensorRelativeCoinvariantMap B S σ (D r) hn ε κ H c m Dᵢ hB π τ
      (blockTensorPowerTranslate B S σ (D r) hn ε κ H c m Dᵢ hB π τ f w) (t'.symm (g v))) =
    ξ (lift w) (q (rmap (t'.symm (g (FiniteTensor.external (fun i => ((Yᵢ) i).representation)
      (coords w⁻¹) v)))))
  have h12 : t'.symm (g (FiniteTensor.external (fun i => ((Yᵢ) i).representation)
      (coords w⁻¹) v)) = Jprod w⁻¹ (t'.symm (g v)) := (congrArg t'.symm h1).trans h2
  exact (congrArg q h0).trans
    (h4.trans (congrArg (fun u => ξ (lift w) (q (rmap u))) h12.symm))

set_option maxHeartbeats 800000 in
theorem blockJacquetTensorMap_ne_zero
    (hτ : letI := (D r).topology; τ.obj.IsIrreducible)
    (f : letI := (D r).topology; (E).obj ⟶ (τ₀).obj)
    (hf : letI := (D r).topology; ∃ w, SmoothRep.hom f w ≠ 0)
    (hq : letI := (D r).topology; q ≠ 0) :
    Φ f ≠ 0 := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let t' := FiniteTensor.productJacquetActionEquiv (fun i => (π i).obj.representation)
    Uᵢ Mᵢ (innerLevi_le_normalizer B S hn κ H c Dᵢ) χB
  let g := FiniteTensorFiltration.externalCongr (fun i =>
    kpNormalizedJacquetCoinvariantEquiv (S i) ((G) (B.size i)) (D (B.size i)) hn ε (π i))
  let rmap := blockTensorRelativeCoinvariantMap B S σ (D r) hn ε κ H c m Dᵢ hB π τ f
  have hspan := span_blockTensorRelativeCoinvariantMap B S σ (D r) hn ε κ H c m Dᵢ hB π τ hτ f hf
    (d₀).levi_le_normalizer χ₀
  have hne := Clifford.comp_ne_zero_of_spanning_image rmap q hq hspan
  intro h0
  apply hne
  refine LinearMap.ext fun u => ?_
  have e1 : g (g.symm (t' u)) = t' u := Representation.Equiv.apply_symm_apply g (t' u)
  have e2 : t'.symm (t' u) = u := Representation.Equiv.symm_apply_apply t' u
  have h : q (rmap (t'.symm (g (g.symm (t' u))))) = 0 := LinearMap.congr_fun h0 (g.symm (t' u))
  exact ((congrArg (fun x => q (rmap (t'.symm x))) e1).trans
    (congrArg (fun x => q (rmap x)) e2)).symm.trans h

/-- A translate of a power tensor map still vanishes on every subrepresentation of the external
tensor product of the inner Jacquet modules on which the composite of the original map does. -/
theorem blockJacquetTensorMap_translate_eq_zero (f : letI := (D r).topology; (E).obj ⟶ (τ₀).obj)
    (w : M) (V : letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension :=
        fun i => (D (B.size i)).topology
      Subrepresentation (FiniteTensor.external (fun i => ((Yᵢ) i).representation)))
    (hV : ∀ v ∈ V.toSubmodule, Φ f v = 0) :
    ∀ v ∈ V.toSubmodule,
      Φ (blockTensorPowerTranslate B S σ (D r) hn ε κ H c m Dᵢ hB π τ f w) v = 0 := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  intro v hv
  have h := blockJacquetTensorMap_translate B S K hn H c ε D m hB π τ ξ q f w v
  have h0 : Φ f (FiniteTensor.external (fun i => ((Yᵢ) i).representation) (coords w⁻¹) v) = 0 :=
    hV _ (V.apply_mem_toSubmodule _ hv)
  exact h.trans ((congrArg (ξ (lift w)) h0).trans (map_zero _))

/-- Transport of a genuine representation of the cover family along an equality of ranks is
heterogeneously the identity. -/
private theorem heq_eqRec_kpFamilyRep {s t : ℕ} (h : s = t) (ρ : KPFamilyRep K H c ε D s) :
    HEq (h ▸ ρ : KPFamilyRep K H c ε D t) ρ := by
  subst h
  rfl

set_option maxHeartbeats 4000000 in
/-- **Irreducible quotients of relative Jacquet modules of metaplectic tensor products.**
Let `τ = (π₁ ⊗ ⋯ ⊗ πₖ)_ω` be a metaplectic tensor product on the covered Levi of `B`, and
assume that the normalized Jacquet module of every `πᵢ` along `S i` has finite length and that
irreducible smooth representations of the covered Levis of the `S i` are admissible. Every
irreducible admissible genuine representation `X` of the covered Levi of the flattening `C`
that receives a nonzero map from the normalized relative Jacquet module of `τ` along `C` is a
metaplectic tensor product of a family `α` of irreducible genuine representations, and for every
block `i` the members of `α` in the subblocks of `i` form a metaplectic tensor product `Z i`
that is an irreducible subquotient of the normalized Jacquet module of `πᵢ` along `S i`. -/
theorem exists_isGenuineMetaplecticTensorProduct_of_refinedCoveredJacquet_quotient
    (mᵢ : ∀ i, NormalizedTwoCocycle.MapData
      (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
      ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
      ((S i).leviEmbedding F))
    (m₀ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _)
      ((B.flatten S).leviEmbedding F))
    (hS : ∀ i, 0 < (S i).length) (hC : 0 < (B.flatten S).length)
    (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1)
    (hm₀ : ∀ g, m₀.cochain g = 1)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (hτ : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA Dᵢ hB π ω τ)
    (hY : ∀ i, letI := (D (B.size i)).topology; ((Yᵢ) i).HasFiniteLength)
    (hadm : ∀ i, letI := (D (B.size i)).topology
      ∀ Z : SmoothRep.{0, u, u} ℂ ((Mᵢ) i), Z.IsIrreducible → Z.IsAdmissible)
    (X : KPGenuineLeviSmoothRep.{u, u} σ (D r).topology ε C)
    (hX : letI := (D r).topology; X.obj.IsIrreducible)
    (hXa : letI := (D r).topology; X.obj.IsAdmissible)
    (φ : letI := (D r).topology
      (refinedCoveredFineJacquetFunctor B S σ (D r) hn).obj τ.obj ⟶ X.obj)
    (hφ : φ ≠ 0) :
    ∃ (α : ∀ k : Fin (C).length, KPFamilyRep K H c ε D ((C).size k))
      (ω₀ : Subgroup.center (σ).Extension →* ℂˣ)
      (Z : ∀ i : Fin B.length,
        KPGenuineLeviSmoothRep.{u, u} ((G) (B.size i)) (D (B.size i)).topology ε (S i))
      (ωᵢ : ∀ i : Fin B.length, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ),
      (∀ k, letI := (D ((C).size k)).topology; (α k).obj.IsIrreducible) ∧
      IsGenuineMetaplecticTensorProduct C n σ hn (D r) ε η₀ H c m₀ hA
        (fun k => D ((C).size k)) hC α ω₀ X ∧
      ∀ i, (letI := (D (B.size i)).topology; (Z i).obj.IsSubquotient ((Yᵢ) i)) ∧
        IsGenuineMetaplecticTensorProduct (S i) n ((G) (B.size i)) hn (D (B.size i)) ε
          ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i)
          (nestedRankRep B S K H c ε D α i) (ωᵢ i) (Z i) := by
  classical
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  have : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  obtain ⟨hτirr, -, f₀, v₀, hv₀⟩ := hτ
  -- the quotient map, read on the relative Jacquet module
  let e := Aubert.General.subgroupOfContinuousEquiv (leviPreimage_flatten_le B S σ)
  let ξ := X.obj.representation.comp e.toMonoidHom
  let eJ := refinedCoveredJacquetCoinvariantEquiv B S σ (D r) hn τ.obj
  have hqi (l : L) (v : Jacquet.Coinvariants τ.obj.representation R) :
      SmoothRep.hom φ (eJ.symm (J₀ l v)) = ξ l (SmoothRep.hom φ (eJ.symm v)) := by
    have h1 : eJ.symm (J₀ l v) =
        ((refinedCoveredJacquetFunctor B S σ (D r) hn).obj τ.obj).representation l (eJ.symm v) :=
      IntertwiningMap.isIntertwining _ _ eJ.symm.toIntertwiningMap l v
    rw [h1]
    exact IntertwiningMap.isIntertwining _ _ (SmoothRep.hom φ) (e l) (eJ.symm v)
  let q : IntertwiningMap J₀ ξ :=
    { toLinearMap := (SmoothRep.hom φ).toLinearMap ∘ₗ eJ.symm.toLinearEquiv.toLinearMap
      isIntertwining' := fun l => LinearMap.ext (hqi l) }
  have hq : q ≠ 0 := by
    intro h0
    apply hφ
    have hhom : SmoothRep.hom φ = 0 := by
      refine IntertwiningMap.ext (LinearMap.ext fun x => ?_)
      have hx : q (eJ x) = 0 := congrArg (fun u : IntertwiningMap J₀ ξ => u (eJ x)) h0
      have h2 : eJ.symm (eJ x) = x := Representation.Equiv.symm_apply_apply eJ x
      exact (congrArg (SmoothRep.hom φ) h2).symm.trans hx
    exact congrArg (fun u => SmoothRep.ofHom u) hhom
  let Φq := blockJacquetTensorMap B S K hn H c ε D m hB π τ ξ q
  have hΦ₀ : Φq f₀ ≠ 0 :=
    blockJacquetTensorMap_ne_zero B S K hn H c ε D m hB π τ ξ q hτirr f₀ ⟨v₀, hv₀⟩ hq
  -- composition series of the inner Jacquet modules and the product filtration
  choose rr s hs using fun i =>
    Parabolic.exists_hasSimpleFactors_of_hasFiniteLength ((Yᵢ) i) (hY i)
  obtain ⟨N, fl, E', hgr⟩ := FiniteTensorFiltration.exists_external B.length
    (fun i => Rep.of ((Yᵢ) i).representation) rr s
  obtain ⟨j, hj0, hj1⟩ := ObjectRepFiltration.exists_step_vanishing fl (Φq f₀) hΦ₀
  have hvan (w : M) : ∀ v ∈ (fl.subrepresentation j.castSucc).toSubmodule,
      Φq (blockTensorPowerTranslate B S σ (D r) hn ε κ H c m Dᵢ hB π τ f₀ w) v = 0 :=
    blockJacquetTensorMap_translate_eq_zero B S K hn H c ε D m hB π τ ξ q f₀ w
      (fl.subrepresentation j.castSucc) hj0
  obtain ⟨ψ⟩ := hgr j
  -- the irreducible graded pieces of the inner Jacquet modules
  let P (i : Fin B.length) := (s i).gradedRepresentation (E' j i)
  have hPs (i : Fin B.length) : IsSmooth (P i).ρ :=
    ObjectRepFiltration.isSmooth_gradedRepresentation (s i) ((Yᵢ) i).isSmooth (E' j i)
  let Zs (i : Fin B.length) : SmoothRep.{0, u, u} ℂ ((Mᵢ) i) := SmoothRep.of (P i).ρ (hPs i)
  have hZsub (i : Fin B.length) : (Zs i).IsSubquotient ((Yᵢ) i) :=
    SmoothRep.isSubquotient_iff_representation.mpr
      (WeylBranchPieces.isSubquotient_gradedRepresentation (s i) (E' j i))
  let Z (i : Fin B.length) :
      KPGenuineLeviSmoothRep.{u, u} ((G) (B.size i)) (D (B.size i)).topology ε (S i) :=
    ⟨Zs i, GenuineSmoothRep.property_of_subquotient _ ε (hZsub i)
      ((kpNormalizedJacquet ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i)).property⟩
  have hPirr (i : Fin B.length) : (P i).ρ.IsIrreducible := hs i (E' j i)
  have hZadm (i : Fin B.length) : (Z i).obj.IsAdmissible := hadm i (Zs i) (hPirr i)
  -- the inner metaplectic tensor products
  have hDZ (i : Fin B.length) := exists_isGenuineMetaplecticTensorProduct_of_isAdmissible
    (S i) n ((G) (B.size i)) hn (D (B.size i)) ε ((η) i) H c (mᵢ i) hA
    (fun j => D ((S i).size j)) (hS i) (Z i) (hPirr i) (hZadm i)
  choose β ωᵢ hβ using hDZ
  let eF := B.flattenBlockEquiv S
  let α : ∀ k : Fin (C).length, KPFamilyRep K H c ε D ((C).size k) :=
    fun k => β (eF.symm k).1 (eF.symm k).2
  have hαβ (i : Fin B.length) : nestedRankRep B S K H c ε D α i = β i := by
    funext j
    apply eq_of_heq
    have h1 : HEq (nestedRankRep B S K H c ε D α i j) (α (eF ⟨i, j⟩)) := by
      unfold nestedRankRep
      exact heq_eqRec_kpFamilyRep K H c ε D _ _
    exact h1.trans (congr_arg_heq (fun ij : (i : Fin B.length) × Fin (S i).length => β ij.1 ij.2)
      (eF.symm_apply_apply ⟨i, j⟩))
  have hMTPᵢ (i : Fin B.length) : IsGenuineMetaplecticTensorProduct (S i) n ((G) (B.size i)) hn
      (D (B.size i)) ε ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i)
      (nestedRankRep B S K H c ε D α i) (ωᵢ i) (Z i) := by
    rw [hαβ i]
    exact (hβ i).2
  choose fᵢ vᵢ hvᵢ using fun i => (hMTPᵢ i).2.2
  let gᵢ (i : Fin B.length) := SmoothRep.hom (fᵢ i)
  let y : PiTensorProduct ℂ (fun i => (P i : Type u)) :=
    PiTensorProduct.tprod ℂ (fun i => (gᵢ i (vᵢ i) : P i))
  have hy : y ≠ 0 := TensorDecomposition.tprod_ne_zero _ hvᵢ
  -- the graded piece containing the image is irreducible
  have hext : (FiniteTensor.external fun i => (P i).ρ).IsIrreducible := by
    have : ∀ i, (P i).ρ.IsIrreducible := hPirr
    exact FiniteTensor.isIrreducible_external (fun i => (P i).ρ)
      (fun i φ => (admissibleSchur_scalarEndomorphism _ (hZadm i) (hPirr i) φ).exists)
  have hgrirr : (fl.gradedRepresentation j).ρ.IsIrreducible :=
    Clifford.isIrreducible_of_equiv ψ.symm hext
  have hy' : ψ.symm y ≠ 0 := fun h0 => hy
    ((Representation.Equiv.apply_symm_apply ψ y).symm.trans ((congrArg ψ h0).trans (map_zero _)))
  obtain ⟨g, hg⟩ := ObjectRepFiltration.exists_gradedLift_apply_ne_zero fl j (Φq f₀) hj0 hj1
    hgrirr hy'
  let w₀ : M := ⟨fun i => (g i).val, fun i _ => (g i).property⟩
  let w : M := w₀⁻¹
  have hcw : coords w⁻¹ = g := by
    show coords w₀⁻¹⁻¹ = g
    rw [inv_inv]
    rfl
  let fw := blockTensorPowerTranslate B S σ (D r) hn ε κ H c m Dᵢ hB π τ f₀ w
  let Ψw := fl.gradedLift j (Φq fw) (hvan w)
  have hΨw : Ψw (ψ.symm y) ≠ 0 := by
    have h1 := ObjectRepFiltration.gradedLift_translate fl j (Φq f₀) (Φq fw) hj0 (hvan w)
      g (ξ (lift w))
      (fun v => (blockJacquetTensorMap_translate B S K hn H c ε D m hB π τ ξ q f₀ w v).trans
        (congrArg (fun x => ξ (lift w) (Φq f₀
          (FiniteTensor.external (fun i => ((Yᵢ) i).representation) x v))) hcw)) (ψ.symm y)
    intro h0
    apply hg
    have h2 := congrArg (ξ (lift w)⁻¹) (h1.symm.trans h0)
    exact (Representation.inv_self_apply ξ (lift w) _).symm.trans (h2.trans (map_zero _))
  -- the map on the external tensor product of the graded pieces
  let Ψ : IntertwiningMap ((FiniteTensor.external fun i => (Zs i).representation).comp
      ((coords).comp (Q).subtype)) (ξ.comp p) :=
    { toLinearMap := Ψw ∘ₗ ψ.symm.toLinearEquiv.toLinearMap
      isIntertwining' := fun x => LinearMap.ext fun z => by
        have h1 : ψ.symm (FiniteTensor.external (fun i => (P i).ρ) (coords x.val) z) =
            (fl.gradedRepresentation j).ρ (coords x.val) (ψ.symm z) :=
          IntertwiningMap.isIntertwining _ _ ψ.symm.toIntertwiningMap _ z
        have h2 := ObjectRepFiltration.gradedLift_intertwines fl j (Φq fw) (hvan w)
          ((coords).comp (Q).subtype) (ξ.comp p)
          (fun x v => blockJacquetTensorMap_isIntertwining B S K hn H c ε D m hB π τ ξ q fw x v)
          x (ψ.symm z)
        exact (congrArg Ψw h1).trans h2 }
  let F₀ := relativeJacquetPowerTensorMap B S K hn H c ε D m mᵢ m₀ hB hS hC α
    (fun i => (Zs i).representation) ξ Ψ gᵢ hm hmᵢ hm₀
  let t := refinedBlockPowerTensorEquiv B S K hn H c ε D α m₀ mᵢ hC hS
  let v := t.symm (PiTensorProduct.tprod ℂ vᵢ)
  have hF : F₀ v ≠ 0 := by
    have h1 : F₀ v = Ψ (FiniteTensor.externalMap gᵢ (t v)) :=
      relativeJacquetPowerTensorMap_apply B S K hn H c ε D m mᵢ m₀ hB hS hC α
        (fun i => (Zs i).representation) ξ Ψ gᵢ hm hmᵢ hm₀ v
    have h2 : t v = PiTensorProduct.tprod ℂ vᵢ := t.apply_symm_apply _
    have h3 : FiniteTensor.externalMap gᵢ (PiTensorProduct.tprod ℂ vᵢ) = y :=
      FiniteTensor.externalMap_tprod gᵢ vᵢ
    rw [h1, h2, h3]
    exact hΨw
  -- the central character of `X`
  obtain ⟨πX, ω₀, -, hX₀⟩ := exists_isGenuineMetaplecticTensorProduct_of_isAdmissible C n σ hn
    (D r) ε η₀ H c m₀ hA (fun k => D ((C).size k)) hC X hX hXa
  exact ⟨α, ω₀, Z, ωᵢ, fun k => (hβ (eF.symm k).1).1 (eF.symm k).2,
    ⟨hX, hX₀.2.1, SmoothRep.ofHom F₀, v, hF⟩, fun i => ⟨hZsub i, hMTPᵢ i⟩⟩

end JacquetQuotient

end Langlands.KazhdanPatterson
