import Langlands.Covering.KazhdanPatterson.KPRefinedInductionEndCount
import Langlands.Covering.KazhdanPatterson.BlockTensorTransfer
import Langlands.Representation.Clifford.RestrictionTwistLifting
import Langlands.Representation.Tensor.SmoothSubquotients

/-! # Nonzero intertwiners between a metaplectic tensor product and the relative induction

Let `B` be a block shape of `r`, `S` a refinement of its blocks and `C = B.flatten S`. Let `τB` be
a metaplectic tensor product on the covered fine Levi `L` (of `C`), and let `R` be its relative
normalized induction to the covered coarse Levi `M` (of `B`). Let `N` be the determinant-power
subgroup of `M`, `Z` the ambient centre in `M`, and `q` the power presentation of `N` by the
product of the blockwise determinant-power preimages. Let `τC` be a metaplectic tensor product of
genuine block representations `X i` on `M`, for the same central character as `τB`, and `IS i`
the normalized block induction of `τS i`.

* `Clifford.exists_intertwining_of_restriction_of_le_ker` and its `_symm` form: a nonzero
  intertwiner between restrictions to `N` lifts to a nonzero intertwiner of representations of
  the whole group, when both representations have the same scalars on `Z` and one of them is
  isomorphic to all its twists by characters trivial on `Z ⊔ N`.
* `Clifford.exists_intertwiningMap_ne_zero_of_piEquiv` and its `_symm` form: if `k` copies of
  `ρ` are equivalent to `c > 0` copies of `σ`, nonzero intertwiners into (out of) `σ` give
  nonzero intertwiners into (out of) `ρ`.
* `coveredLeviBlockPowerTensor_coarsePowerQuotient`, `blockPowerTensorDescent` and
  `blockPowerTensorPullback`: along `q`, the block tensor product of the `X i` on `N` pulls back
  to the external tensor product of the restrictions of the `X i`, so intertwiners out of the
  two correspond with the same linear maps.
* `exists_intertwiningMap_refinedInduction_ne_zero_of_injective`: if every `X i` is irreducible
  and embeds in `IS i`, some intertwiner `τC → R` is nonzero.
* `exists_intertwiningMap_refinedInduction_ne_zero_of_surjective`: if every `X i` is a quotient of
  `IS i`, some intertwiner `R → τC` is nonzero.

Both main results start from the equivalence of `exists_refinedInduction_piEquiv_blockInduction`
between `k` copies of `(R|_N) ∘ q` and `c` copies of the external tensor product of the
restrictions of the `IS i`, and finish with the twist invariance `nonempty_equiv_twist_of_le_ker`
of `τC`.
-/

noncomputable section

namespace Langlands.Clifford

open Representation

universe uG uV uW uX

section Lifting

variable {G : Type uG} [Group G]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
variable (N Z : Subgroup G) [N.Normal] [N.FiniteIndex]
  (hcomm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N)
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
  (ω : Z →* ℂˣ) (hω : ∀ (z : Z) (v : V), ρ z v = (ω z : ℂ) • v)
  (hω' : ∀ (z : Z) (w : W), σ z w = (ω z : ℂ) • w)
  (htwist : ∀ χ : G →* ℂˣ, Z ⊔ N ≤ χ.ker → Nonempty (ρ.Equiv (Langlands.twist χ ρ)))

include hcomm hω hω' htwist in
/-- If the first representation is isomorphic to its twists by all characters trivial on
`Z ⊔ N`, a nonzero intertwiner between the restrictions to `N` gives a nonzero intertwiner of
representations of `G`. -/
theorem exists_intertwining_of_restriction_of_le_ker
    (P : IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype)) (hP : P ≠ 0) :
    ∃ T : ρ.IntertwiningMap σ, T ≠ 0 := by
  obtain ⟨χ, hχN, t, ht⟩ := exists_twist_intertwining_of_finiteIndex N ρ σ hcomm P hP
  have hχZ := twist_eq_one_of_intertwining Z ρ σ ω hω hω' χ t ht
  have hK : Z ⊔ N ≤ χ⁻¹.ker := by
    refine sup_le (fun z hz => ?_) (fun x hx => ?_)
    · rw [MonoidHom.mem_ker, MonoidHom.inv_apply, inv_eq_one]
      exact hχZ ⟨z, hz⟩
    · rw [MonoidHom.mem_ker, MonoidHom.inv_apply, inv_eq_one]
      exact hχN hx
  obtain ⟨E⟩ := htwist χ⁻¹ hK
  have hinv (g : G) : (χ⁻¹ g : ℂ) * (χ g : ℂ) = 1 := by
    rw [MonoidHom.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  let u : (Langlands.twist χ⁻¹ ρ).IntertwiningMap σ :=
    { toLinearMap := t.toLinearMap
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro v
        change t ((χ⁻¹ g : ℂ) • ρ g v) = σ g (t v)
        rw [map_smul, IntertwiningMap.isIntertwining ρ (Langlands.twist χ σ) t g v]
        change (χ⁻¹ g : ℂ) • ((χ g : ℂ) • σ g (t v)) = σ g (t v)
        rw [smul_smul, hinv, one_smul] }
  refine ⟨u.comp E.toIntertwiningMap, fun h0 => ht ?_⟩
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have h := congrArg (fun T : ρ.IntertwiningMap σ => T (E.symm v)) h0
  change t (E (E.symm v)) = 0 at h
  rw [Representation.Equiv.apply_symm_apply] at h
  exact h

include hcomm hω hω' htwist in
/-- If the first representation is isomorphic to its twists by all characters trivial on
`Z ⊔ N`, a nonzero intertwiner from the restriction of the second representation to `N` to that
of the first gives a nonzero intertwiner of representations of `G`. -/
theorem exists_intertwining_of_restriction_of_le_ker_symm
    (P : IntertwiningMap (σ.comp N.subtype) (ρ.comp N.subtype)) (hP : P ≠ 0) :
    ∃ T : σ.IntertwiningMap ρ, T ≠ 0 := by
  obtain ⟨χ, hχN, t, ht⟩ := exists_twist_intertwining_of_finiteIndex N σ ρ hcomm P hP
  have hχZ := twist_eq_one_of_intertwining Z σ ρ ω hω' hω χ t ht
  obtain ⟨E⟩ := htwist χ (sup_le (fun z hz => hχZ ⟨z, hz⟩) hχN)
  refine ⟨E.symm.toIntertwiningMap.comp t, fun h0 => ht ?_⟩
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro w
  have h := congrArg (fun T : σ.IntertwiningMap ρ => E (T w)) h0
  change E (E.symm (t w)) = E 0 at h
  rw [Representation.Equiv.apply_symm_apply, map_zero] at h
  exact h

end Lifting

section Powers

variable {G : Type uG} [Group G]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {X : Type uX} [AddCommGroup X] [Module ℂ X]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (τ : Representation ℂ G X) {k c : ℕ}
  (e : (piRepresentation fun _ : Fin k => ρ).Equiv (piRepresentation fun _ : Fin c => σ))

include e in
/-- If `k` copies of `ρ` are equivalent to `c > 0` copies of `σ`, a nonzero intertwiner into `σ`
gives a nonzero intertwiner into `ρ`. -/
theorem exists_intertwiningMap_ne_zero_of_piEquiv (hc : 0 < c) (u : τ.IntertwiningMap σ)
    (hu : u ≠ 0) : ∃ v : τ.IntertwiningMap ρ, v ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, u x ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (IntertwiningMap.ext (LinearMap.ext h))
  let w : τ.IntertwiningMap (piRepresentation fun _ : Fin k => ρ) :=
    e.symm.toIntertwiningMap.comp ((piSingle (fun _ : Fin c => σ) ⟨0, hc⟩).comp u)
  have hw : w x ≠ 0 := by
    intro h0
    apply hx
    have h1 : e.symm (Pi.single (⟨0, hc⟩ : Fin c) (u x)) = e.symm 0 := by
      rw [map_zero]
      exact h0
    have h2 := congrFun (e.symm.injective h1) ⟨0, hc⟩
    simpa using h2
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  exact ⟨(piProj (fun _ : Fin k => ρ) j).comp w, fun h0 => hj (by
    have h := congrArg (fun T : τ.IntertwiningMap ρ => T x) h0
    exact h)⟩

include e in
/-- If `k` copies of `ρ` are equivalent to `c > 0` copies of `σ`, a nonzero intertwiner out of
`σ` gives a nonzero intertwiner out of `ρ`. -/
theorem exists_intertwiningMap_ne_zero_of_piEquiv_symm (hc : 0 < c) (u : σ.IntertwiningMap τ)
    (hu : u ≠ 0) : ∃ v : ρ.IntertwiningMap τ, v ≠ 0 := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, u y ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (IntertwiningMap.ext (LinearMap.ext h))
  let w : (piRepresentation fun _ : Fin k => ρ).IntertwiningMap τ :=
    u.comp ((piProj (fun _ : Fin c => σ) ⟨0, hc⟩).comp e.toIntertwiningMap)
  have hw : w (e.symm (Pi.single (⟨0, hc⟩ : Fin c) y)) ≠ 0 := by
    change u (e (e.symm (Pi.single (⟨0, hc⟩ : Fin c) y)) ⟨0, hc⟩) ≠ 0
    rw [Representation.Equiv.apply_symm_apply, Pi.single_eq_same]
    exact hy
  by_contra h
  push Not at h
  apply hw
  rw [← Finset.univ_sum_single (e.symm (Pi.single (⟨0, hc⟩ : Fin c) y)), map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h' := congrArg (fun T : ρ.IntertwiningMap τ => T (e.symm (Pi.single (⟨0, hc⟩ : Fin c) y) j))
    (h ((w.comp (piSingle (fun _ : Fin k => ρ) j))))
  exact h'

end Powers

end Langlands.Clifford

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open Clifford (piRepresentation)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : Geometric.BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "σ" => (G) r
local notation "C" => B.flatten S
local notation "κ" => fun i => K (B.size i)
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "Mᵢ" => fun i => leviPreimage (S i) ((G) (B.size i))
local notation "Q" => (blockCoverPowerSubgroup B n κ H c).subgroupOf (Subgroup.pi Set.univ Mᵢ)

variable (hn : (n : F) ≠ 0)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)

/-- On the image of a power tuple under the power presentation, the block tensor product acts
as the external tensor product of the block representations on the coordinates of the tuple. -/
theorem coveredLeviBlockPowerTensor_coarsePowerQuotient
    (π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε)
    (y : ∀ i, powerFactorPreimage B n κ H c i) :
    letI : TopologicalSpace (σ).Extension := (D r).topology
    letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
    (coveredLeviBlockPowerTensor B n σ hn (D r) ε κ H c m hA (fun i => D (B.size i)) hB
        π).obj.representation (coarsePowerQuotient B σ (D r) hn κ H c m hB y) =
      FiniteTensor.external (fun i => (π i).obj.representation)
        (fun i => (y i : ((G) (B.size i)).Extension)) := by
  let : TopologicalSpace (σ).Extension := (D r).topology
  exact coveredLeviBlockPowerTensor_apply B n σ hn (D r) ε κ H c m hA (fun i => D (B.size i)) hB
    π y

/-- **Descent to the block tensor product.** An intertwiner from the external tensor product of
the restrictions of the block representations to the blockwise determinant-power preimages into
the pullback, along the power presentation, of a representation of the determinant-power
subgroup is an intertwiner from the block tensor product, with the same linear map. -/
def blockPowerTensorDescent
    (π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (coveredLeviPowerSubgroup B n σ) W)
    (v : letI : TopologicalSpace (σ).Extension := (D r).topology
      letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
      (FiniteTensor.external fun i =>
        (π i).obj.representation.comp (powerFactorPreimage B n κ H c i).subtype).IntertwiningMap
        (ρ.comp (coarsePowerQuotient B σ (D r) hn κ H c m hB))) :
    letI : TopologicalSpace (σ).Extension := (D r).topology
    (coveredLeviBlockPowerTensor B n σ hn (D r) ε κ H c m hA (fun i => D (B.size i)) hB
      π).obj.representation.IntertwiningMap ρ :=
  letI : TopologicalSpace (σ).Extension := (D r).topology
  letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  Clifford.compIntertwiningMapEquivOfSurjective (coarsePowerQuotient B σ (D r) hn κ H c m hB)
    (coarsePowerQuotient_surjective B σ (D r) hn κ H c m hB) _ ρ
    { toLinearMap := v.toLinearMap
      isIntertwining' := fun y => by
        have h := coveredLeviBlockPowerTensor_coarsePowerQuotient B K H c hn D ε m hB π y
        change v.toLinearMap ∘ₗ (coveredLeviBlockPowerTensor B n σ hn (D r) ε κ H c m hA
          (fun i => D (B.size i)) hB π).obj.representation
            (coarsePowerQuotient B σ (D r) hn κ H c m hB y) =
          ρ (coarsePowerQuotient B σ (D r) hn κ H c m hB y) ∘ₗ v.toLinearMap
        rw [h]
        exact v.isIntertwining' y }

/-- The descended intertwiner has the same linear map. -/
theorem blockPowerTensorDescent_apply
    (π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (coveredLeviPowerSubgroup B n σ) W)
    (v : letI : TopologicalSpace (σ).Extension := (D r).topology
      letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
      (FiniteTensor.external fun i =>
        (π i).obj.representation.comp (powerFactorPreimage B n κ H c i).subtype).IntertwiningMap
        (ρ.comp (coarsePowerQuotient B σ (D r) hn κ H c m hB)))
    (x : PiTensorProduct ℂ fun i => (π i).obj) :
    blockPowerTensorDescent B K H c hn D ε m hB π ρ v x = v x :=
  rfl

/-- **Pullback from the block tensor product.** An intertwiner from the block tensor product
into a representation of the determinant-power subgroup is, with the same linear map, an
intertwiner from the external tensor product of the restrictions of the block representations
to the blockwise determinant-power preimages into the pullback along the power presentation. -/
def blockPowerTensorPullback
    (π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (coveredLeviPowerSubgroup B n σ) W)
    (w : letI : TopologicalSpace (σ).Extension := (D r).topology
      (coveredLeviBlockPowerTensor B n σ hn (D r) ε κ H c m hA (fun i => D (B.size i)) hB
        π).obj.representation.IntertwiningMap ρ) :
    letI : TopologicalSpace (σ).Extension := (D r).topology
    letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
    (FiniteTensor.external fun i =>
      (π i).obj.representation.comp (powerFactorPreimage B n κ H c i).subtype).IntertwiningMap
      (ρ.comp (coarsePowerQuotient B σ (D r) hn κ H c m hB)) :=
  letI : TopologicalSpace (σ).Extension := (D r).topology
  letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  { toLinearMap := w.toLinearMap
    isIntertwining' := fun y => by
      have h := coveredLeviBlockPowerTensor_coarsePowerQuotient B K H c hn D ε m hB π y
      change w.toLinearMap ∘ₗ FiniteTensor.external (fun i => (π i).obj.representation)
          (fun i => (y i : ((G) (B.size i)).Extension)) =
        ρ (coarsePowerQuotient B σ (D r) hn κ H c m hB y) ∘ₗ w.toLinearMap
      rw [← h]
      exact w.isIntertwining' _ }

variable (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData
    (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((B.flatten S).leviEmbedding F))
  (hS : ∀ i, 0 < (S i).length) (hC : 0 < (B.flatten S).length)
  (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1) (hm₀ : ∀ g, m₀.cochain g = 1)
  (τS : ∀ i : Fin B.length,
    KPGenuineLeviSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
      (D (B.size i)).topology ε (S i))
  (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))

local notation "η" => fun i j => K ((S i).size j)
local notation "η₀" => fun k => K ((C).size k)
local notation "αᵢ" => nestedRankRep B S K H c ε D α
local notation "φQ" => fineLeviPowerMap B S K H c m hB
local notation "IS" => fun i => (kpNormalizedInduction ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj (τS i)

include hS hC hm hmᵢ hm₀ in
set_option maxHeartbeats 1600000 in
/-- **A nonzero intertwiner into the relative induction.** Under the hypotheses of
`exists_refinedInduction_piEquiv_blockInduction`, let `τC` be a metaplectic tensor product of
irreducible genuine representations `X i` on the covered coarse Levi, for the same character `ω`.
If every `X i` embeds in the normalized block induction of `τS i`, then some intertwiner from
`τC` to the relative normalized induction of `τB` is nonzero. -/
theorem exists_intertwiningMap_refinedInduction_ne_zero_of_injective (hr : 0 < r)
    (hG : ∀ (s : ℕ) (t u : Fin s → Fˣ),
      (G) s (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (ωS : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hτS : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n ((G) (B.size i)) hn (D (B.size i)) ε
      ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) ((αᵢ) i) (ωS i) (τS i))
    (hα : ∀ k, letI := (D ((C).size k)).topology; (α k).obj.IsIrreducible)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τB : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε C)
    (hτB : IsGenuineMetaplecticTensorProduct C n σ hn (D r) ε η₀ H c m₀ hA
      (fun k => D ((C).size k)) hC α ω τB)
    (hcompat : RefinedPowerCentralCompatible B S K H c m hB ε D τS ω)
    (X : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε)
    (hX : ∀ i, letI := (D (B.size i)).topology; (X i).obj.IsIrreducible)
    (τC : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε B)
    (hτC : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA
      (fun i => D (B.size i)) hB X ω τC)
    (ι : ∀ i, letI := (D (B.size i)).topology
      (X i).obj.representation.IntertwiningMap ((IS) i).obj.representation)
    (hι : ∀ i, Function.Injective (ι i)) :
    letI := (D r).topology
    ∃ f : τC.obj.representation.IntertwiningMap
      ((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj τB.obj).representation,
      f ≠ 0 := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  have := finiteIndex_sup_range_fineLeviPowerMap B S K H c m hB hn mᵢ m₀ hS hC hm hmᵢ hm₀
  have hc : 0 < (coveredLeviAmbientCenter C σ ⊔ (φQ).range).index :=
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have : (coveredLeviPowerSubgroup B n σ).FiniteIndex :=
    coveredLeviPowerSubgroup_finiteIndex B n σ hn
  have : (blockCoverPowerSubgroup B n κ H c).FiniteIndex :=
    blockCoverPowerSubgroup_finiteIndex B n κ H c hn
  obtain ⟨k, -, ⟨e⟩⟩ := exists_refinedInduction_piEquiv_blockInduction B S K H c m hB hn ε D
    mᵢ m₀ hS hC hm hmᵢ hm₀ τS α hr hG hskew hrad ωS hτS hα ω τB hτB hcompat
  obtain ⟨hτCirr, hτCω, f₀, x₀, hx₀⟩ := hτC
  let u := FiniteTensor.externalMap fun i =>
    Clifford.restrictIntertwiningMap (powerFactorPreimage B n κ H c i) _ _ (ι i)
  have hu : Function.Injective u :=
    FiniteTensor.piTensorMap_injective (fun i => (ι i).toLinearMap) hι
  have hx₀' : x₀ ≠ 0 := by
    rintro rfl
    exact hx₀ (map_zero _)
  have hu0 : u ≠ 0 := by
    intro h0
    apply hx₀'
    have h1 : u.toLinearMap x₀ = u.toLinearMap 0 := by
      rw [LinearMap.map_zero]
      exact congrArg (fun T => T x₀) h0
    exact hu h1
  obtain ⟨v, hv⟩ := Clifford.exists_intertwiningMap_ne_zero_of_piEquiv _ e hc u hu0
  let v' := blockPowerTensorDescent B K H c hn D ε m hB X
    (((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj τB.obj).representation.comp
      (coveredLeviPowerSubgroup B n σ).subtype) v
  have hv' : v' ≠ 0 := fun h0 =>
    hv (IntertwiningMap.ext (LinearMap.ext fun x => congrArg (fun T => T x) h0))
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have : Finite (rootsOfUnity n F) := inferInstance
  have hext := isIrreducible_blockCoverExternal B ε κ H c (fun i => D (B.size i)) X hX
  have hf₀ : SmoothRep.hom f₀ ≠ 0 := fun h0 => hx₀ (by rw [h0]; rfl)
  obtain ⟨P, hP⟩ := Clifford.exists_intertwining_comp_subtype (coveredLeviPowerSubgroup B n σ)
    (blockCoverPowerSubgroup B n κ H c) _ hext
    (coveredLeviBlockPowerTensor B n σ hn (D r) ε κ H c m hA (fun i => D (B.size i)) hB
      X).obj.representation
    (exists_coveredLeviBlockPowerTensor_eq B n σ hn (D r) ε κ H c m hA (fun i => D (B.size i)) hB
      X)
    (blockCoverLift B κ H c σ m)
    (coveredLeviBlockPowerTensor_conj B n σ hn (D r) ε κ H c m hA (fun i => D (B.size i)) hB X)
    τC.obj.representation hτCirr _ (SmoothRep.hom f₀) hf₀ v' hv'
  exact Clifford.exists_intertwining_of_restriction_of_le_ker (coveredLeviPowerSubgroup B n σ)
    (coveredLeviAmbientCenter B σ) (commutatorElement_mem_coveredLeviPowerSubgroup B n σ)
    τC.obj.representation _ (coveredLeviCenterCharacter B σ ω)
    (fun z v => hτCω ⟨_, Subgroup.mem_subgroupOf.mp z.property⟩ v)
    (refinedCoveredInduction_apply_of_mem_coveredLeviAmbientCenter B S K H c hn D ω τB.obj
      (fun z v => hτB.2.1 z v))
    (fun χ hχ => nonempty_equiv_twist_of_le_ker B K H c hn ε m hr hG hskew hrad
      τC.obj.representation (fun a v => τC.property a v) χ hχ)
    P hP

include hS hC hm hmᵢ hm₀ in
set_option maxHeartbeats 1600000 in
/-- **A nonzero intertwiner out of the relative induction.** Under the hypotheses of
`exists_refinedInduction_piEquiv_blockInduction`, let `τC` be a metaplectic tensor product of
genuine representations `X i` on the covered coarse Levi, for the same character `ω`. If every
`X i` is a quotient of the normalized block induction of `τS i`, then some intertwiner from the
relative normalized induction of `τB` to `τC` is nonzero. -/
theorem exists_intertwiningMap_refinedInduction_ne_zero_of_surjective (hr : 0 < r)
    (hG : ∀ (s : ℕ) (t u : Fin s → Fˣ),
      (G) s (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (ωS : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hτS : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n ((G) (B.size i)) hn (D (B.size i)) ε
      ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) ((αᵢ) i) (ωS i) (τS i))
    (hα : ∀ k, letI := (D ((C).size k)).topology; (α k).obj.IsIrreducible)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τB : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε C)
    (hτB : IsGenuineMetaplecticTensorProduct C n σ hn (D r) ε η₀ H c m₀ hA
      (fun k => D ((C).size k)) hC α ω τB)
    (hcompat : RefinedPowerCentralCompatible B S K H c m hB ε D τS ω)
    (X : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε)
    (τC : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε B)
    (hτC : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA
      (fun i => D (B.size i)) hB X ω τC)
    (p : ∀ i, letI := (D (B.size i)).topology
      ((IS) i).obj.representation.IntertwiningMap (X i).obj.representation)
    (hp : ∀ i, Function.Surjective (p i)) :
    letI := (D r).topology
    ∃ g : ((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj
      τB.obj).representation.IntertwiningMap τC.obj.representation, g ≠ 0 := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  have := finiteIndex_sup_range_fineLeviPowerMap B S K H c m hB hn mᵢ m₀ hS hC hm hmᵢ hm₀
  have hc : 0 < (coveredLeviAmbientCenter C σ ⊔ (φQ).range).index :=
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have : (coveredLeviPowerSubgroup B n σ).FiniteIndex :=
    coveredLeviPowerSubgroup_finiteIndex B n σ hn
  obtain ⟨k, -, ⟨e⟩⟩ := exists_refinedInduction_piEquiv_blockInduction B S K H c m hB hn ε D
    mᵢ m₀ hS hC hm hmᵢ hm₀ τS α hr hG hskew hrad ωS hτS hα ω τB hτB hcompat
  obtain ⟨-, hτCω, f₀, x₀, hx₀⟩ := hτC
  let u := FiniteTensor.externalMap fun i =>
    Clifford.restrictIntertwiningMap (powerFactorPreimage B n κ H c i) _ _ (p i)
  have hu : Function.Surjective u :=
    FiniteTensor.piTensorMap_surjective (fun i => (p i).toLinearMap) hp
  let w₀ := blockPowerTensorPullback B K H c hn D ε m hB X
    (τC.obj.representation.comp (coveredLeviPowerSubgroup B n σ).subtype) (SmoothRep.hom f₀)
  obtain ⟨y₀, hy₀⟩ := hu x₀
  have hw : w₀.comp u ≠ 0 := by
    intro h0
    apply hx₀
    have h := congrArg (fun T => T y₀) h0
    change SmoothRep.hom f₀ (u y₀) = 0 at h
    rw [hy₀] at h
    exact h
  obtain ⟨v, hv⟩ := Clifford.exists_intertwiningMap_ne_zero_of_piEquiv_symm _ e hc (w₀.comp u) hw
  let P := Clifford.compIntertwiningMapEquivOfSurjective
    (coarsePowerQuotient B σ (D r) hn κ H c m hB)
    (coarsePowerQuotient_surjective B σ (D r) hn κ H c m hB)
    (((refinedCoveredInductionFunctor.{u, u} B S σ (D r) hn).obj τB.obj).representation.comp
      (coveredLeviPowerSubgroup B n σ).subtype)
    (τC.obj.representation.comp (coveredLeviPowerSubgroup B n σ).subtype) v
  have hP : P ≠ 0 := fun h0 => hv ((LinearEquiv.map_eq_zero_iff _).mp h0)
  exact Clifford.exists_intertwining_of_restriction_of_le_ker_symm (coveredLeviPowerSubgroup B n σ)
    (coveredLeviAmbientCenter B σ) (commutatorElement_mem_coveredLeviPowerSubgroup B n σ)
    τC.obj.representation _ (coveredLeviCenterCharacter B σ ω)
    (fun z v => hτCω ⟨_, Subgroup.mem_subgroupOf.mp z.property⟩ v)
    (refinedCoveredInduction_apply_of_mem_coveredLeviAmbientCenter B S K H c hn D ω τB.obj
      (fun z v => hτB.2.1 z v))
    (fun χ hχ => nonempty_equiv_twist_of_le_ker B K H c hn ε m hr hG hskew hrad
      τC.obj.representation (fun a v => τC.property a v) χ hχ)
    P hP

end Langlands.KazhdanPatterson
