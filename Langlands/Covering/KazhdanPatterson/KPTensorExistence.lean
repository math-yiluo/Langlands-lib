import Langlands.Covering.KazhdanPatterson.BlockTensorTransfer
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorExistence
import Langlands.Representation.Clifford.CoatomQuotient
import Langlands.Representation.Clifford.Coinduction
import Langlands.Representation.Smooth.Transfer.SubquotientProof

/-! # Existence of the metaplectic tensor product

If some irreducible genuine representation of the covered Levi with central character `ω`
receives a nonzero intertwiner from the block tensor product, then the ambient centre acts on the
block tensor product, where it meets the determinant-power subgroup, through `ω`. Conversely, if
this compatibility holds, an irreducible quotient of the block tensor product extends by `ω` to
the product with the ambient centre, then to an irreducible genuine representation of a subgroup
whose coinduction to the covered Levi is irreducible; this coinduction is a metaplectic tensor
product.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation TopologicalSpace
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u uF uA uV

section Necessity

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{uA, max uF uA, uV} (inl (twistedBlockCocycle B κ H c i)) ε)

/-- If a metaplectic tensor product of irreducible block representations with central character
`ω` exists, then on the block tensor product the ambient centre acts through `ω` wherever it
meets the determinant-power subgroup. -/
theorem centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct [Countable A]
    (hπ : ∀ i : Fin B.length,
      letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      (π i).obj.IsIrreducible)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε)
    (h : IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω τ) :
    letI : TopologicalSpace σ.Extension := D.topology
    CentralCharacterCompatible (coveredLeviAmbientCenter B σ) (coveredLeviPowerSubgroup B e σ)
      (coveredLeviCenterCharacter B σ ω)
      (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj.representation := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
  obtain ⟨-, hω, f, x, hx⟩ := h
  intro z hz v
  let T := (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj.representation
  let zN : coveredLeviPowerSubgroup B e σ := ⟨z, hz⟩
  have hzc : ∀ y : leviPreimage B σ, y * z = z * y := fun y =>
    Subtype.ext (Subgroup.mem_center_iff.mp (Subgroup.mem_subgroupOf.mp z.property) y.val)
  have key := Clifford.eq_smul_of_commute_of_isIrreducible
    (V := (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj)
    (FiniteTensor.external (fun i => (π i).obj.representation))
    (isIrreducible_blockCoverExternal B ε κ H c Dᵢ π hπ) (T zN)
    (coveredLeviCenterCharacter B σ ω z : ℂ)
    (fun w => coveredLeviBlockPowerTensor_conj B e σ he D ε κ H c m hexp Dᵢ hB π w zN zN (by
      change (z : leviPreimage B σ) = _ * z * _
      rw [hzc, mul_inv_cancel_right]))
    (SmoothRep.hom f).toLinearMap
    (fun u => ((SmoothRep.hom f).isIntertwining _ _ zN u).trans
      (hω (coveredLeviAmbientCenterEquiv B σ z) (SmoothRep.hom f u))) x hx v
  exact key

end Necessity

section Existence

/-- Scalar action on the centre–power intersection passes through a surjective intertwiner. -/
private theorem centralCharacterCompatible_of_surjective
    {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {Z N : Subgroup G} {ω : Z →* ℂˣ} {R : Representation ℂ N V}
    {Q : Representation ℂ N W} (q : R.IntertwiningMap Q) (hq : Function.Surjective q)
    (hω : CentralCharacterCompatible Z N ω R) : CentralCharacterCompatible Z N ω Q := by
  intro z hz w
  obtain ⟨v, rfl⟩ := hq w
  rw [← q.isIntertwining _ _ ⟨z, hz⟩ v, hω z hz v, map_smul]

/-- On coinduction, a central element of the inducing subgroup retains its scalar action. -/
private theorem coind_apply_eq_smul_of_central {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] {K : Subgroup G} (ρ : Representation ℂ K V)
    (z : K) (hcomm : ∀ y : G, y * z = z * y) (a : ℂ) (ha : ∀ v, ρ z v = a • v)
    (f : coindV K.subtype ρ) : ρ.coind K.subtype (z : G) f = a • f := by
  apply Subtype.ext
  funext y
  change f.1 (y * z) = a • f.1 y
  rw [hcomm y]
  exact (f.2 z y).trans (ha (f.1 y))

/-- Composing with extension by zero gives an intertwiner into the restricted coinduction.
Evaluation at one recovers the first map. -/
private theorem exists_intertwining_coind_of_ne_zero
    {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {N K : Subgroup G} (hNK : N ≤ K) (S : Representation ℂ N V) (ρ : Representation ℂ K W)
    (q : V →ₗ[ℂ] W) (hq : ∀ (h : N) v, q (S h v) = ρ (Subgroup.inclusion hNK h) (q v))
    (x : V) (hx : q x ≠ 0) :
    ∃ f : S.IntertwiningMap ((ρ.coind K.subtype).comp N.subtype), f x ≠ 0 := by
  let ψ := Clifford.extendByZero K ρ ∘ₗ q
  have hψ (h : N) (v : V) : ψ (S h v) = ((ρ.coind K.subtype).comp N.subtype) h (ψ v) := by
    change Clifford.extendByZero K ρ (q (S h v)) =
      ρ.coind K.subtype (Subgroup.inclusion hNK h : G) (Clifford.extendByZero K ρ (q v))
    rw [Clifford.coind_extendByZero, hq h v]
  refine ⟨ψ.intertwiningMap_of_isIntertwiningMap _ _ hψ, ?_⟩
  change ψ x ≠ 0
  intro h0
  apply hx
  calc
    q x = (ψ x).1 1 := (Clifford.extendByZero_apply_one (q x)).symm
    _ = 0 := congrArg (fun f : coindV K.subtype ρ => f.1 1) h0

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type u} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{u, u, u} (inl (twistedBlockCocycle B κ H c i)) ε)

set_option maxHeartbeats 600000 in
/-- If the ambient centre acts on the block tensor product of irreducible block representations
through `ω` wherever it meets the determinant-power subgroup, then a metaplectic tensor product
with central character `ω` exists. -/
theorem exists_isGenuineMetaplecticTensorProduct [Countable A]
    (hπ : ∀ i : Fin B.length,
      letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      (π i).obj.IsIrreducible)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (hω : letI : TopologicalSpace σ.Extension := D.topology
      CentralCharacterCompatible (coveredLeviAmbientCenter B σ) (coveredLeviPowerSubgroup B e σ)
        (coveredLeviCenterCharacter B σ ω)
        (coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π).obj.representation) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ τ : GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B σ) ε,
      IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω τ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
  have : SecondCountableTopology σ.Extension := localSplit_secondCountableTopology σ D
  have : SecondCountableTopology (leviPreimage B σ) := Subtype.secondCountableTopology _
  have : SecondCountableTopology (coveredLeviPowerSubgroup B e σ) :=
    Subtype.secondCountableTopology _
  unfold IsGenuineMetaplecticTensorProduct
  generalize hT : coveredLeviBlockPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB π = T at hω ⊢
  have : (blockCoverPowerSubgroup B e κ H c).FiniteIndex :=
    blockCoverPowerSubgroup_finiteIndex B e κ H c he
  have hMexists : ∃ M : Subrepresentation T.obj.representation, IsCoatom M := by
    rw [← hT]
    exact Clifford.exists_isCoatom_of_finiteIndex (blockCoverPowerSubgroup B e κ H c)
      (FiniteTensor.external (fun i => (π i).obj.representation))
      (isIrreducible_blockCoverExternal B ε κ H c Dᵢ π hπ) _
      (exists_blockCoverPowerSubgroup_eq B e σ he D ε κ H c m hexp Dᵢ hB π)
      (exists_coveredLeviBlockPowerTensor_eq B e σ he D ε κ H c m hexp Dᵢ hB π)
  obtain ⟨M, hM⟩ := hMexists
  clear hT
  let q : T.obj.representation.IntertwiningMap M.quotient := Clifford.quotientIntertwining M
  have hq : Function.Surjective q := Clifford.quotientIntertwining_surjective M
  have hQirr := Clifford.isIrreducible_quotient_of_isCoatom M hM
  have hQs := isSmooth_of_surjective q hq T.obj.isSmooth
  let Q : SmoothRep.{0, u, u} ℂ (coveredLeviPowerSubgroup B e σ) := SmoothRep.of M.quotient hQs
  let p : T.obj ⟶ Q := SmoothRep.ofHom q
  have hgen₀ := GenuineSmoothRep.property_of_surjective (coveredLeviPowerCoefficientInclusion B e σ)
    ε p hq T.property
  let τ₀ : GenuineSmoothRep.{u, u, u} (coveredLeviPowerCoefficientInclusion B e σ) ε :=
    ⟨Q, hgen₀⟩
  have hτ₀ : ∀ (g : coveredLeviPowerSubgroup B e σ) (u : T.obj),
      τ₀.obj.representation g (q u) = q (T.obj.representation g u) := fun g u =>
    (q.isIntertwining _ _ g u).symm
  obtain ⟨w₀, hw₀⟩ := FiniteIndexRestriction.exists_ne_zero M.quotient hQirr
  obtain ⟨u₀, hu₀⟩ := hq w₀
  have : Nontrivial τ₀.obj := nontrivial_of_ne w₀ 0 hw₀
  have hcompat : CentralCharacterCompatible (coveredLeviAmbientCenter B σ)
      (coveredLeviPowerSubgroup B e σ) (coveredLeviCenterCharacter B σ ω)
      τ₀.obj.representation :=
    centralCharacterCompatible_of_surjective q hq hω
  have hS : HasScalarSelfIntertwiners τ₀.obj.representation := fun φ =>
    (countableDimensionalSchur τ₀.obj.representation
      (Whittaker.MirabolicRigidity.rank_le_aleph0 τ₀.obj.representation hQs hQirr) hQirr φ).exists
  obtain ⟨K, hNK, ρ, hρ, hgen, hres, -, hcoind⟩ :=
    exists_irreducible_coveredLeviCoinduction B e σ he D ε ω τ₀ hcompat hQirr hS
  have hρN : ∀ h : coveredLeviPowerSubgroup B e σ,
      ρ (Subgroup.inclusion (le_sup_right.trans hNK) h) = τ₀.obj.representation h := fun h =>
    (DFunLike.congr_fun hres (Subgroup.inclusion le_sup_right h)).trans
      (coveredLeviCentralExtension_power B e σ _ ε ω τ₀ hcompat h)
  refine ⟨coveredLeviCoinduction B e σ he D ε K (le_sup_right.trans hNK)
    ⟨SmoothRep.of ρ hρ, hgen⟩, hcoind, ?_, ?_⟩
  · intro z v
    let zL : leviPreimage B σ := ⟨z, center_le_leviPreimage B σ z.property⟩
    let z' : coveredLeviAmbientCenter B σ := ⟨zL, Subgroup.mem_subgroupOf.mpr z.property⟩
    let zK : K := Subgroup.inclusion (le_sup_left.trans hNK) z'
    have hcomm (y : leviPreimage B σ) : y * (zK : leviPreimage B σ) = zK * y :=
      Subtype.ext (Subgroup.mem_center_iff.mp z.property y.val)
    exact coind_apply_eq_smul_of_central ρ zK hcomm (ω z : ℂ) (fun w =>
      (LinearMap.congr_fun (DFunLike.congr_fun hres (Subgroup.inclusion le_sup_left z')) w).trans
        (coveredLeviCentralExtension_center B e σ _ ε ω τ₀ hcompat z' w)) v
  · obtain ⟨f, hf⟩ := exists_intertwining_coind_of_ne_zero (le_sup_right.trans hNK)
      T.obj.representation ρ q.toLinearMap
      (fun h v => (hτ₀ h v).symm.trans (LinearMap.congr_fun (hρN h) (q v)).symm)
      u₀ (hu₀ ▸ hw₀)
    exact ⟨SmoothRep.ofHom f, u₀, hf⟩

end Existence

end Langlands.KazhdanPatterson
