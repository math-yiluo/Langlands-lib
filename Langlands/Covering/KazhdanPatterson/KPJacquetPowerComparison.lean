import Langlands.Covering.KazhdanPatterson.KPBlockJacquetPowerComparison
import Langlands.Covering.KazhdanPatterson.KPRelativeJacquetTensorSubquotient

/-! # The Jacquet comparison on determinant-power tuples -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)
open Representation

section Coinvariants

variable {G : Type*} [Group G] {ι : Type*} [Fintype ι]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (ρ : ∀ i, Representation ℂ G (V i)) (U : Subgroup G)

/-- Coinvariants by the same subgroup commute with a finite product of representations. -/
private def piCoinvariantsEquiv :
    Jacquet.Coinvariants (Clifford.piRepresentation ρ) U ≃ₗ[ℂ]
      ∀ i, Jacquet.Coinvariants (ρ i) U := by
  classical
  let forward := LinearMap.pi fun i =>
    Coinvariants.map _ _ (Jacquet.restrictMap (Clifford.piProj ρ i) U)
  let backward : (∀ i, Jacquet.Coinvariants (ρ i) U) →ₗ[ℂ]
      Jacquet.Coinvariants (Clifford.piRepresentation ρ) U :=
    ∑ i, (Coinvariants.map _ _ (Jacquet.restrictMap (Clifford.piSingle ρ i) U)) ∘ₗ LinearMap.proj i
  have hforward (v : ∀ i, V i) :
      forward (Jacquet.mk (Clifford.piRepresentation ρ) U v) = fun i => Jacquet.mk (ρ i) U (v i) :=
    rfl
  have hbackward (v : ∀ i, V i) :
      backward (fun i => Jacquet.mk (ρ i) U (v i)) = Jacquet.mk (Clifford.piRepresentation ρ) U v := by
    change (∑ i, (Coinvariants.map _ _ (Jacquet.restrictMap (Clifford.piSingle ρ i) U)) ∘ₗ
      LinearMap.proj i) (fun i => Jacquet.mk (ρ i) U (v i)) = _
    rw [LinearMap.sum_apply]
    change ∑ i, Jacquet.mk (Clifford.piRepresentation ρ) U (Pi.single i (v i)) = _
    rw [← map_sum, Finset.univ_sum_single]
  refine { toLinearMap := forward, invFun := backward, left_inv := ?_, right_inv := ?_ }
  · intro w
    obtain ⟨v, rfl⟩ := Jacquet.mk_surjective _ U w
    change backward (forward (Jacquet.mk _ U v)) = _
    rw [hforward, hbackward]
  · intro w
    choose v hv using fun i => Jacquet.mk_surjective (ρ i) U (w i)
    rw [← funext hv]
    change forward (backward (fun i => Jacquet.mk (ρ i) U (v i))) = _
    rw [hbackward, hforward]

@[simp]
private theorem piCoinvariantsEquiv_mk (v : ∀ i, V i) :
    piCoinvariantsEquiv ρ U (Jacquet.mk (Clifford.piRepresentation ρ) U v) =
      fun i => Jacquet.mk (ρ i) U (v i) := rfl

private def coinvariantsEquivOfEquiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (e : ρ.Equiv σ) :
    Coinvariants ρ ≃ₗ[ℂ] Coinvariants σ where
  toLinearMap := Coinvariants.map _ _ e.toIntertwiningMap
  invFun := Coinvariants.map _ _ e.symm.toIntertwiningMap
  left_inv x := by
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective ρ x
    simp
  right_inv x := by
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective σ x
    simp

end Coinvariants

universe u

attribute [local instance] trivialCoefficientAction

set_option quotPrecheck false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "σ" => (G) r
local notation "κ" => fun i => K (B.size i)
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "Mᵢ" => fun i => leviPreimage (S i) ((G) (B.size i))
local notation "Uᵢ" => fun i => (blockRadicalSection n hn hA (S i) ((G) (B.size i))).val.range
local notation "M" => Subgroup.pi Set.univ Mᵢ
local notation "N̂" => blockCoverPowerSubgroup B n κ H c
local notation "U" => blockCoverRefinedRadical B S n hn hA κ H c
local notation "Q" => (N̂).subgroupOf M
local notation "R" => refinedCoveredRadical B S n hn hA σ
local notation "L" => (leviPreimage (B.flatten S) σ).subgroupOf (leviPreimage B σ)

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
local notation "φ" => coarseLeviPowerMap K H c B m hB
local notation "p" => refinedPowerToFineLevi B S σ κ H c m hB
local notation "χ₀" => refinedCoveredJacquetCharacter B S σ (D r) hn
local notation "χB" => fun i => kpBlockJacquetCharacter (S i) ((G) (B.size i)) (D (B.size i)) hn
local notation "χP" => FiniteTensor.productCharacter Mᵢ χB
local notation "d₀" => refinedCoveredDecomposition B S σ (D r) hn
local notation "ρ" => τ.obj.representation
local notation "A" => FiniteTensor.external (fun i => (π i).obj.representation)
local notation "J₀" => Jacquet.characterTwistedAction ρ R L (d₀).levi_le_normalizer χ₀
local notation "Jprod" => Jacquet.characterTwistedAction A U M
  (FiniteTensor.productSubgroup_le_normalizer Uᵢ Mᵢ (innerLevi_le_normalizer B S hn κ H c Dᵢ)) χP
local notation "Yᵢ" => fun i =>
  ((kpNormalizedJacquet ((G) (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i)).obj
local notation "X" => ((refinedCoveredFineJacquetFunctor B S σ (D r) hn).obj τ.obj).representation
local notation "Y" => (FiniteTensor.external (fun i => ((Yᵢ) i).representation)).comp
  (FiniteTensor.productSubgroupCoordinates Mᵢ)
local notation "hUN" => blockCoverRefinedRadical_le_power B S n hn hA κ H c

set_option maxHeartbeats 1400000 in
private def jacquetPowerCoinvariantEquiv (k l : ℕ)
    (e : letI := (D r).topology
      letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
      (Clifford.piRepresentation fun _ : Fin k => (ρ).comp φ).Equiv
        (Clifford.piRepresentation fun _ : Fin l => (A).comp (N̂).subtype)) :
    letI := (D r).topology
    letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
    (Clifford.piRepresentation fun _ : Fin k => (J₀).comp p).Equiv
      (Clifford.piRepresentation fun _ : Fin l => (Jprod).comp (Q).subtype) := by
  letI : TopologicalSpace (σ).Extension := (D r).topology
  letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let pU := (φ).comp (Subgroup.inclusion hUN)
  have hU : pU.range = R :=
    range_blockCoverPowerProjection_refinedRadical B S n hn hA κ H c σ m hB
  let coarse := Clifford.piRepresentation fun _ : Fin k => ρ
  let block := Clifford.piRepresentation fun _ : Fin l => A
  let eU : Representation.Equiv (coarse.comp pU) (block.comp (U).subtype) :=
    Representation.Equiv.mk e.toLinearEquiv fun u => e.isIntertwining' (Subgroup.inclusion hUN u)
  let ambient := Jacquet.coinvariantsOfRangeEquiv pU coarse R hU
  let lifted := coinvariantsEquivOfEquiv eU
  let source := piCoinvariantsEquiv (fun _ : Fin k => ρ) R
  let target := piCoinvariantsEquiv (fun _ : Fin l => A) U
  let eJ := source.symm.trans (ambient.symm.trans (lifted.trans target))
  have hmk (v : Fin k → τ.obj) :
      eJ (fun i => Jacquet.mk ρ R (v i)) = fun j => Jacquet.mk A U (e v j) := by
    have h₁ : source.symm (fun i => Jacquet.mk ρ R (v i)) = Jacquet.mk coarse R v :=
      source.symm_apply_eq.mpr (piCoinvariantsEquiv_mk (fun _ : Fin k => ρ) R v).symm
    have h₂ : ambient.symm (Jacquet.mk coarse R v) = Coinvariants.mk (coarse.comp pU) v :=
      ambient.symm_apply_eq.mpr (Jacquet.coinvariantsOfRangeEquiv_mk pU coarse R hU v).symm
    have h₃ : lifted (Coinvariants.mk (coarse.comp pU) v) =
        Jacquet.mk block U (e v) := rfl
    exact (congrArg (fun z => target (lifted (ambient.symm z))) h₁).trans
      ((congrArg (fun z => target (lifted z)) h₂).trans
        ((congrArg (fun z => target z) h₃).trans
          (piCoinvariantsEquiv_mk (fun _ : Fin l => A) U (e v))))
  refine Representation.Equiv.mk eJ fun q => ?_
  apply LinearMap.ext
  intro w
  choose v hv using fun i => Jacquet.mk_surjective ρ R (w i)
  rw [← funext hv]
  let q' : N̂ := ⟨q.val.val, q.property⟩
  have he : e (fun i => ρ (p q).val (v i)) = fun j => A q.val.val (e v j) :=
    IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap q' v
  have hχ : χ₀ (p q) = χP q.val :=
    refinedCoveredJacquetCharacter_fineBlockCoverLift B S K hn H c D m hB q.val
  change eJ ((χ₀ (p q) : ℂ) • (fun i => Jacquet.mk ρ R (ρ (p q).val (v i)))) =
    fun j => Jprod q.val (eJ (fun i => Jacquet.mk ρ R (v i)) j)
  let acted := fun i => ρ (p q).val (v i)
  let quotient := fun z : Fin l → PiTensorProduct ℂ (fun i => (π i).obj) =>
    fun j => Jacquet.mk A U (z j)
  have he' : e acted = fun j => A q.val.val (e v j) := he
  have hχ' : (χ₀ (p q) : ℂ) = (χP q.val : ℂ) := congrArg Units.val hχ
  calc
    _ = (χ₀ (p q) : ℂ) • eJ (fun i => Jacquet.mk ρ R (acted i)) := map_smul eJ _ _
    _ = (χ₀ (p q) : ℂ) • quotient (e acted) := congrArg (_ • ·) (hmk acted)
    _ = (χP q.val : ℂ) • quotient (fun j => A q.val.val (e v j)) :=
      congrArg₂ (· • ·) hχ' (congrArg quotient he')
    _ = _ := congrArg (fun z => fun j => Jprod q.val (z j)) (hmk v).symm

set_option maxHeartbeats 1400000 in
/-- An equivalence on the coarse power tuples descends to an equivalence on the fine power tuples
of the same finite powers of the relative normalized Jacquet module and the external product of
the normalized block Jacquet modules. -/
def jacquetPowerEquiv (k l : ℕ)
    (e : letI := (D r).topology
      letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
      (Clifford.piRepresentation fun _ : Fin k => (ρ).comp φ).Equiv
        (Clifford.piRepresentation fun _ : Fin l => (A).comp (N̂).subtype)) :
    letI := (D r).topology
    letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
    (Clifford.piRepresentation fun _ : Fin k => (X).comp (fineLeviPowerMap B S K H c m hB)).Equiv
      (Clifford.piRepresentation fun _ : Fin l => (Y).comp (Q).subtype) := by
  letI : TopologicalSpace (σ).Extension := (D r).topology
  letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let e₀ := refinedCoveredJacquetCoinvariantEquiv B S σ (D r) hn τ.obj
  let e₀' : Representation.Equiv ((X).comp (fineLeviPowerMap B S K H c m hB)) ((J₀).comp p) :=
    Representation.Equiv.mk e₀.toLinearEquiv fun x => e₀.isIntertwining' (p x)
  let eprod := FiniteTensor.productJacquetActionEquiv (fun i => (π i).obj.representation)
    Uᵢ Mᵢ (innerLevi_le_normalizer B S hn κ H c Dᵢ) χB
  let eblocks := FiniteTensorFiltration.externalCongr (fun i =>
    kpNormalizedJacquetCoinvariantEquiv (S i) ((G) (B.size i)) (D (B.size i)) hn ε (π i))
  let ey : Representation.Equiv ((Y).comp (Q).subtype) ((Jprod).comp (Q).subtype) :=
    Representation.Equiv.mk (eblocks.toLinearEquiv.trans eprod.toLinearEquiv.symm) fun x => by
      apply LinearMap.ext
      intro v
      have h₁ := IntertwiningMap.isIntertwining _ _ eblocks.toIntertwiningMap
        (FiniteTensor.productSubgroupCoordinates Mᵢ x.val) v
      have h₂ := IntertwiningMap.isIntertwining _ _ eprod.symm.toIntertwiningMap x.val (eblocks v)
      exact (congrArg eprod.symm h₁).trans h₂
  exact (Clifford.piRepresentationCongr fun _ : Fin k => e₀').trans
    ((jacquetPowerCoinvariantEquiv B S K hn H c ε D m hB π τ k l e).trans
      (Clifford.piRepresentationCongr fun _ : Fin l => ey.symm))

end Langlands.KazhdanPatterson
