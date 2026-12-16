import Langlands.Covering.KazhdanPatterson.KPLeviPowerGeneration
import Langlands.Covering.KazhdanPatterson.BlockTensorTransfer
import Langlands.Representation.Smooth.Admissibility.JacquetCartan

/-! # Weighted spherical evaluation for a genuine metaplectic tensor product -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)
open ProductDetection (powerBlockHom)
open Langlands.Compact FiniteTensor
attribute [local instance] trivialCoefficientAction

/-- The scalar lifts belonging to a given level subgroup. -/
def kpLevelScalars {G L : Type} [Group G] [Group L] (π : G →* L) (K : Subgroup G) : Subgroup G :=
  K ⊓ (Subgroup.center L).comap π

section Compact
variable {G L V : Type} [Group G] [Group L] [AddCommGroup V] [Module ℂ V]

private theorem levelOrbit [TopologicalSpace G] [IsTopologicalGroup G]
    (π : G →* L) {K : Subgroup G} (hc : IsCompact (K : Set G))
    (ρ : Representation ℂ G V) (hs : IsSmooth ρ) (v : V) :
    Finite (orbit (ρ.comp (kpLevelScalars π K).subtype) v) := by
  apply Set.finite_coe_iff.mpr
  apply (JacquetCartanDatum.finite_image_of_isCompact ρ hs hc v).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨g.val,g.property.1,rfl⟩

private theorem fixedTensor {k : ℕ} {B W : Fin k → Type} [∀ i, Group (B i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (π : (∀ i, B i) →* L) (K : ∀ i, Subgroup (B i))
    (ρ : ∀ i, Representation ℂ (B i) (W i))
    (hy : ∀ i, ∃ y, y ≠ 0 ∧ y ∈ fixedVectors (ρ i) (K i)) :
    ∃ y, y ≠ 0 ∧ y ∈ fixedVectors (external ρ) (kpLevelScalars π (Subgroup.pi Set.univ K)) := by
  choose y hn hf using hy
  refine ⟨PiTensorProduct.tprod ℂ y,?_,?_⟩
  · choose ℓ hℓ using fun i => Module.Projective.exists_dual_eq_one ℂ (hn i)
    let f : PiTensorProduct ℂ W →ₗ[ℂ] ℂ :=
      PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compLinearMap ℓ)
    have h : f (PiTensorProduct.tprod ℂ y) = 1 := by simp [f,hℓ]
    intro hz
    rw [hz,map_zero] at h
    exact zero_ne_one h
  · intro g
    change external ρ g.val (PiTensorProduct.tprod ℂ y) = _
    rw [external_tprod]
    apply congrArg (PiTensorProduct.tprod ℂ)
    exact funext fun i => hf i ⟨g.val i,g.property.1 i (Set.mem_univ i)⟩

end Compact

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n] {B : BlockShape r}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {hn : (n : F) ≠ 0} {D : LocalSplitData (projection σ)}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {κ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id _)
    (B.leviEmbedding F)} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {d : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i))}
  {hB : 0 < B.length}
  {π : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (d i).topology
    GenuineSmoothRep.{0,0,0} (inl (twistedBlockCocycle B κ H c i)) ε}
  {ω : Subgroup.center σ.Extension →* ℂˣ}
  {τ : letI := D.topology
    GenuineSmoothRep.{0,0,0} (leviPreimageCoefficientInclusion B σ) ε}

local notation "C" => twistedBlockCocycle B κ H c
local notation "N" => blockCoverPowerSubgroup B n κ H c
local notation "φ" => powerBlockHom B hA κ H c σ m hB
local notation "Product" => IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA d hB π ω τ

omit [NeZero n] in
/-- Pull back the defining tensor product morphism to the product power subgroup. -/
theorem IsGenuineMetaplecticTensorProduct.exists_power_intertwiner (ht : Product) :
    letI := D.topology
    letI : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
    ∃ f : PiTensorProduct ℂ (fun i => (π i).obj) →ₗ[ℂ] τ.obj, (∃ t, f t ≠ 0) ∧
      ∀ (h : N) t, f (external (fun i => (π i).obj.representation) h.val t) = τ.obj.representation (φ h) (f t) := by
  let := D.topology
  let : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
  obtain ⟨f,t,ht'⟩ := ht.2.2
  refine ⟨(SmoothRep.hom f).toLinearMap,⟨t,ht'⟩,?_⟩
  intro h w
  have he := coveredLeviBlockPowerTensor_apply B n σ hn D ε κ H c m hA d hB π
    (blockCoverPowerCoordinates B n κ H c h)
  have hw := (SmoothRep.hom f).isIntertwining _ _
    (blockCoverPowerProjection B n hA κ H c σ m hB h) w
  exact (congrArg (SmoothRep.hom f) (LinearMap.congr_fun he.symm w)).trans hw

/-- An inducing evaluation into an irreducible genuine metaplectic tensor product
has a weighted tensor evaluation, given level scalar factorization of the presentation. -/
theorem IsGenuineMetaplecticTensorProduct.hasTensorMap (ht : Product)
    (h1 : KPMezoAssumptionOne n r c)
    (hκ : ∀ (i : Fin B.length) (t u : Fin (B.size i) → Fˣ),
      C i (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    {G P V : Type} [Group G] [Group P] [AddCommGroup V] [Module ℂ V]
    (J : KPLeviPresentation G (fun i => (C i).Extension) P) (q : P →* leviPreimage B σ)
    (K : Subgroup (leviPreimage B σ)) (Kᵢ : ∀ i, Subgroup (C i).Extension)
    (hf : J.ScalarFactorization q φ (N).subtype
      (kpLevelScalars (coveredLeviBlockProjection B σ) K)
      (kpLevelScalars (blockCoverProjection B κ H c) (Subgroup.pi Set.univ Kᵢ)))
    (ξ : Representation ℂ G V) (x : V) :
    letI := D.topology
    letI : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
    IsCompact (K : Set (leviPreimage B σ)) → (∀ i, IsCompact (Kᵢ i : Set (C i).Extension)) →
    (∀ i, (π i).obj.IsIrreducible) →
    (∀ i, ∃ y, y ≠ 0 ∧ y ∈ fixedVectors (π i).obj.representation (Kᵢ i)) →
    ∀ E : V →ₗ[ℂ] τ.obj,
      (∀ p v, E (ξ (J.j p) v) = (J.w p : ℂ) • τ.obj.representation (q p) (E v)) →
      E x ≠ 0 → E x ∈ fixedVectors τ.obj.representation K →
      J.HasTensorMap ξ (fun i => (π i).obj.representation) x := by
  let := D.topology
  let : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : ∀ i, IsTopologicalGroup (C i).Extension := fun i => (d i).isTopologicalGroup
  intro hK hKi hπ hy E hE hx hxu
  have ha := ambient_isKPLeviPowerMap B hn hA κ H c σ m hB hκ hskew
  have hb := block_isKPLeviPowerMap B hn hA κ H c hκ hskew
  obtain ⟨f,htf,he⟩ := ht.exists_power_intertwiner
  refine hf.hasTensorMap (ha.generation h1) (hb.generation h1) (ha.finiteIndex hn)
    (hb.finiteIndex hn) ht.1 (isIrreducible_blockCoverExternal B ε κ H c d π hπ)
    (fun u => ha.2.2 u.val u.property.2) (fun s => hb.2.2 s.val s.property.2)
    (levelOrbit _ hK _ τ.obj.isSmooth) ?_ (fixedTensor _ Kᵢ _ hy) f htf he E hE x hx ?_
  · have hprod : IsCompact ((Subgroup.pi Set.univ Kᵢ : Subgroup (∀ i, (C i).Extension)) :
        Set (∀ i, (C i).Extension)) := isCompact_univ_pi hKi
    exact levelOrbit _ hprod _ (isSmooth_external _ fun i => (π i).obj.isSmooth)
  · exact fun u => hxu ⟨u.val,u.property.1⟩

end Langlands.KazhdanPatterson
