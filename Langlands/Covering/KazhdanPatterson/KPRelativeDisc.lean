import Langlands.Covering.KazhdanPatterson.KPUnitDiscTensor
import Langlands.Covering.KazhdanPatterson.KPRelativeJacquetTensorSubquotient

/-! # The unit disc bound on a refined metaplectic tensor product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)

universe u

attribute [local instance] trivialCoefficientAction

private theorem unitDisc_of_tensor_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : ι → Type*} [∀ i, Group (Γ i)] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] {W : Type*} [AddCommGroup W] [Module ℂ W]
    {G : Type*} [Group G] {X : Type*} (ρ : ∀ i, Representation ℂ (Γ i) (V i))
    (z : ∀ i, Γ i) (hT : ∀ i, DiscInduction (ρ i (z i)))
    (J : Representation ℂ G W) (x : G) (hx : x ∈ Subgroup.center G)
    (f : PiTensorProduct ℂ V →ₗ[ℂ] W) (hf : ∀ v, f (FiniteTensor.external ρ z v) = J x (f v))
    (r : X → W) (hr : ∀ u, ∃ v, f v = r u)
    (hspan : Submodule.span ℂ (Set.range fun t : G × X => J t.1 (r t.2)) = ⊤) :
    HasUnitDiscSpectrum (J x) := by
  apply unitDisc_of_submodules
  intro U hU
  suffices ⊤ ≤ U from fun v => this trivial
  rw [← hspan, Submodule.span_le]
  rintro _ ⟨⟨l,u⟩, rfl⟩
  change J l (r u) ∈ U
  obtain ⟨v, hv⟩ := hr u
  rw [← hv]
  refine tensorImage_mem_of_disc (J x) U hU ρ z hT ((J l).comp f) ?_ v
  intro w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hf, ← Module.End.mul_apply, ← map_mul,
    Subgroup.mem_center_iff.mp hx l, map_mul, Module.End.mul_apply]

private theorem unitDisc_of_scalar_mul {G : Type*} [Group G]
    {W : Type*} [AddCommGroup W] [Module ℂ W] (J : Representation ℂ G W)
    {x l y : G} (hp : x = l * y) {a : ℂ} (ha : ‖a‖ = 1) (hl : ∀ v, J l v = a • v)
    (hs : HasUnitDiscSpectrum (J x)) : HasUnitDiscSpectrum (J y) := by
  intro b v hv hvb
  have hb := hs (a * b) v hv (by rw [hp, map_mul, Module.End.mul_apply, hl, hvb, mul_smul])
  rwa [norm_mul, ha, one_mul] at hb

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
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "Mᵢ" => fun i => leviPreimage (S i) ((G) (B.size i))
local notation "Uᵢ" => fun i => (blockRadicalSection n hn hA (S i) ((G) (B.size i))).val.range
local notation "M" => Subgroup.pi Set.univ Mᵢ
local notation "U" => blockCoverRefinedRadical B S n hn hA κ H c
local notation "Q" => (blockCoverPowerSubgroup B n κ H c).subgroupOf M
local notation "R" => refinedCoveredRadical B S n hn hA σ
local notation "L" => (leviPreimage C σ).subgroupOf (leviPreimage B σ)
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

set_option maxHeartbeats 1800000 in
private theorem unitDisc_relative_power
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (hτ : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA Dᵢ hB π ω τ)
    (x : Q) (hx : p x ∈ Subgroup.center L)
    (hinner : ∀ i, letI := (D (B.size i)).topology
      DiscInduction (((Yᵢ) i).representation (coords x.val i))) :
    letI := (D r).topology
    HasUnitDiscSpectrum (J₀ (p x)) := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  obtain ⟨hτirr, -, f, v₀, hv₀⟩ := hτ
  let Φ := blockJacquetTensorMap B S K hn H c ε D m hB π τ J₀ (IntertwiningMap.id _) f
  let t' := FiniteTensor.productJacquetActionEquiv (fun i => (π i).obj.representation)
    Uᵢ Mᵢ (innerLevi_le_normalizer B S hn κ H c Dᵢ) χB
  let g := FiniteTensorFiltration.externalCongr (fun i =>
    kpNormalizedJacquetCoinvariantEquiv (S i) ((G) (B.size i)) (D (B.size i)) hn ε (π i))
  let rmap := blockTensorRelativeCoinvariantMap B S σ (D r) hn ε κ H c m Dᵢ hB π τ f
  have hspan := span_blockTensorRelativeCoinvariantMap B S σ (D r) hn ε κ H c m Dᵢ hB π τ
    hτirr f ⟨v₀, hv₀⟩ (d₀).levi_le_normalizer χ₀
  refine unitDisc_of_tensor_span (fun i => ((Yᵢ) i).representation) (coords x.val) hinner
    J₀ (p x) hx Φ (blockJacquetTensorMap_isIntertwining B S K hn H c ε D m hB π τ J₀
      (IntertwiningMap.id _) f x) rmap ?_ hspan
  intro u
  refine ⟨g.symm (t' u), ?_⟩
  have e1 : g (g.symm (t' u)) = t' u := Representation.Equiv.apply_symm_apply g (t' u)
  have e2 : t'.symm (t' u) = u := Representation.Equiv.symm_apply_apply t' u
  exact (congrArg (fun v => rmap (t'.symm v)) e1).trans (congrArg rmap e2)

set_option maxHeartbeats 1800000 in
/-- The closed disc bound passes to any central lift of the block tuple,
provided that the tuple has power determinants and each factor admits disc induction. -/
theorem unitDisc_refinedCoveredFineJacquet
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (hτ : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA Dᵢ hB π ω τ)
    (z : ∀ i, (Mᵢ) i)
    (hz : ∀ i, projection ((G) (B.size i)) (z i).val ∈ determinantPowerSubgroup n (B.size i) F)
    (hinner : ∀ i, letI := (D (B.size i)).topology
      DiscInduction (((Yᵢ) i).representation (z i)))
    (y : leviPreimage (B.flatten S) σ) (hy : y ∈ Subgroup.center _)
    (hproj : projection σ y.val = B.leviEmbedding F
      (fun i => projection ((G) (B.size i)) (z i).val)) :
    letI := (D r).topology
    HasUnitDiscSpectrum (((refinedCoveredFineJacquetFunctor B S σ (D r) hn).obj τ.obj).representation y) := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let x : Q := ⟨⟨fun i => (z i).val, fun i _ => (z i).property⟩,
    (mem_blockCoverPowerSubgroup_iff B n κ H c _).mpr hz⟩
  let y' : L := ⟨⟨y.val, leviPreimage_flatten_le B S σ y.property⟩, y.property⟩
  have he : projection σ (p x).val.val = projection σ y'.val.val := hproj.symm
  have hk : (p x).val.val * y'.val.val⁻¹ ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hk
  obtain ⟨a, ha⟩ := hk
  let w : Subgroup.center (σ).Extension := ⟨inl σ a, (σ).inl_mem_center a⟩
  let l := refinedJacquetCenterElement B S σ w
  have hp : p x = l * y' := Subtype.ext (Subtype.ext (eq_mul_inv_iff_mul_eq.mp ha).symm)
  have hx : p x ∈ Subgroup.center L := by
    rw [hp]
    apply Subgroup.mul_mem
    · exact Subgroup.mem_center_iff.mpr fun k => Subtype.ext (Subtype.ext
        (Subgroup.mem_center_iff.mp w.property k.val.val))
    · exact Subgroup.mem_center_iff.mpr fun k => Subtype.ext (Subtype.ext
        (congrArg (fun a : leviPreimage (B.flatten S) σ => a.val)
          (Subgroup.mem_center_iff.mp hy ⟨_, k.property⟩)))
  have hs := unitDisc_relative_power B S K hn H c ε D m hB π τ ω hτ x hx hinner
  apply HasUnitDiscSpectrum.of_equiv (refinedCoveredJacquetCoinvariantEquiv B S σ (D r) hn τ.obj) y'
  have hnorm : ‖(ε.val a : ℂ)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := n) _ (fun h => hn (by rw [h, Nat.cast_zero]))
    rw [← Units.val_pow_eq_pow_val, ← map_pow, show a ^ n = 1 from Subtype.ext a.property,
      map_one, Units.val_one]
  have hsc : ∀ v, J₀ l v = (ε.val a : ℂ) • v :=
    refinedCoveredJacquet_center_smul B S σ (D r) hn τ.obj w (ε.val a : ℂ) (τ.property a)
  exact unitDisc_of_scalar_mul J₀ hp hnorm hsc hs

end Langlands.KazhdanPatterson
