import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductRealTwist

/-! # Postcomposition of block determinant powers in metaplectic tensor products -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape determinant)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open scoped BigOperators

attribute [local instance] trivialCoefficientAction

universe uF uA uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)


theorem isOpen_ker_postcompose {L : Type*} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] (u : ℂˣ →* ℂˣ) (χ : L →* ℂˣ) (ho : IsOpen (χ.ker : Set L)) :
    IsOpen ((u.comp χ).ker : Set L) := by
  apply Subgroup.isOpen_mono _ ho
  intro x hx
  simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp hx]

theorem isOpen_ker_composedPower (a : Fin B.length → ℝ) (u : ℂˣ →* ℂˣ) :
    letI := D.topology
    IsOpen ((u.comp (coveredLeviBlockRealPowerCharacter B σ a)).ker : Set (leviPreimage B σ)) := by
  let := D.topology
  let := D.isTopologicalGroup
  exact isOpen_ker_postcompose u _ (isOpen_ker_coveredLeviBlockRealPowerCharacter B σ D a)

/-- Twist the Levi by a character of the values of its block power character. -/
def coveredLeviBlockComposedPowerTwist (a : Fin B.length → ℝ) (u : ℂˣ →* ℂˣ) :
    letI := D.topology
    GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε ⥤
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε :=
  letI := D.topology
  GenuineSmoothRep.twistFunctor _ ε (u.comp (coveredLeviBlockRealPowerCharacter B σ a))
    (isOpen_ker_composedPower B σ D a u)
    (fun z => by rw [MonoidHom.comp_apply, coveredLeviBlockRealPowerCharacter_coefficient, map_one])

variable (e : ℕ) (he : (e : F) ≠ 0)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ z : A, z ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)

local notation "blockCocycle" i => twistedBlockCocycle B κ H c i

/-- Twist each block by the same homomorphism applied to its determinant power. -/
def kpBlockComposedPowerTwist
    (π : ∀ i : Fin B.length,
      letI : TopologicalSpace (blockCocycle i).Extension := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max uF uA, uV} (inl (blockCocycle i)) ε)
    (a : Fin B.length → ℝ) (u : ℂˣ →* ℂˣ) (i : Fin B.length) :
    letI : TopologicalSpace (blockCocycle i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{uA, max uF uA, uV} (inl (blockCocycle i)) ε :=
  letI : TopologicalSpace (blockCocycle i).Extension := (Dᵢ i).topology
  letI := (Dᵢ i).isTopologicalGroup
  (GenuineSmoothRep.twistFunctor _ ε
    (u.comp (kpRealPowerCharacter (projection (blockCocycle i)) (a i)))
    (isOpen_ker_postcompose u _ (isOpen_ker_kpRealPowerCharacter _ (Dᵢ i).continuous_projection _))
    (fun z => by rw [MonoidHom.comp_apply, kpRealPowerCharacter_coefficient _ _
      (projection_inl (blockCocycle i)), map_one])).obj (π i)

local notation "IsProduct" => IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The postcomposed block determinant twist takes a metaplectic tensor product to a metaplectic tensor
product of the twisted factors, with the corresponding twist of its central character. -/
theorem IsGenuineMetaplecticTensorProduct.blockComposedPowerTwist
    (π : ∀ i : Fin B.length,
      letI : TopologicalSpace (blockCocycle i).Extension := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max uF uA, uV} (inl (blockCocycle i)) ε)
    (a : Fin B.length → ℝ) (u : ℂˣ →* ℂˣ) (ω : Subgroup.center σ.Extension →* ℂˣ)
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε)
    (hτ : IsProduct π ω τ) :
    IsProduct (kpBlockComposedPowerTwist B ε κ H c Dᵢ π a u)
      ((u.comp (coveredLeviBlockRealPowerCharacter B σ a)).comp
        (Subgroup.inclusion (center_le_leviPreimage B σ)) * ω)
      ((coveredLeviBlockComposedPowerTwist B σ D ε a u).obj τ) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  let χ := u.comp (coveredLeviBlockRealPowerCharacter B σ a)
  let X := (coveredLeviBlockComposedPowerTwist B σ D ε a u).obj τ
  let R := coveredLeviPowerRestriction B e σ D ε
  let π' := kpBlockComposedPowerTwist B ε κ H c Dᵢ π a u
  let V := fun i => (blockPowerRestriction B e ε κ H c Dᵢ i).obj (π i)
  let V' := fun i => (blockPowerRestriction B e ε κ H c Dᵢ i).obj (π' i)
  let T := (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj
  let T' := (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V').obj
  obtain ⟨hirr, hcenter, f, v, hv⟩ := hτ
  refine ⟨(SmoothRep.isIrreducible_twist_iff χ
    (isOpen_ker_composedPower B σ D a u) τ.obj).mpr hirr, ?_, ?_⟩
  · intro z w
    let w₀ : τ.obj := w
    let z₀ : leviPreimage B σ := ⟨z.val, center_le_leviPreimage B σ z.property⟩
    change (χ z₀ : ℂ) • τ.obj.representation z₀ w₀ = ((χ z₀ * ω z : ℂˣ) : ℂ) • w₀
    rw [hcenter z w₀, smul_smul, Units.val_mul]
  · let W : Type uV := PiTensorProduct ℂ (fun i : Fin B.length => (π i).obj)
    let actionBefore : Representation ℂ (coveredLeviPowerSubgroup B e σ) W := T.representation
    let actionAfter : Representation ℂ (coveredLeviPowerSubgroup B e σ) W := T'.representation
    have action (x : coveredLeviPowerSubgroup B e σ) (w : W) :
        actionAfter x w = (χ x.val : ℂ) • actionBefore x w := by
      let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
      let j := coveredLeviPowerEquiv B e σ
      obtain ⟨y, hy⟩ := p.surjective (j.symm x)
      have hx : j (p.projection y) = x := (congrArg j hy).trans (j.apply_symm_apply x)
      rw [← hx]
      have hpr : coveredLeviBlockProjection B σ (j (p.projection y)).val = fun i => (y i).val.right := by
        apply B.leviEmbedding_injective F
        rw [leviEmbedding_coveredLeviBlockProjection]
        rfl
      let scalar (i : Fin B.length) : ℂ :=
        (u (kpRealPowerCharacter (projection (blockCocycle i)) (a i) (y i).val) : ℂ)
      have hχ : (χ (j (p.projection y)).val : ℂ) = ∏ i, scalar i := by
        simp only [χ, kpRealPowerCharacter, MonoidHom.comp_apply, coveredLeviBlockRealPowerCharacter,
          MonoidHom.finsetProd_apply, map_prod, Units.coe_prod, Pi.evalMonoidHom_apply, hpr]
        rfl
      change (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V').obj.representation
        (j (p.projection y)) w = (χ (j (p.projection y)).val : ℂ) •
        (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj.representation
          (j (p.projection y)) w
      rw [coveredLeviPowerTensor_projection, coveredLeviPowerTensor_projection, hχ]
      let ρ (i : Fin B.length) : Representation ℂ (powerFactorPreimage B e κ H c i) (π i).obj :=
        (V i).obj.representation
      let ρ' (i : Fin B.length) : Representation ℂ (powerFactorPreimage B e κ H c i) (π i).obj :=
        (V' i).obj.representation
      change FiniteTensor.external ρ' y w = (∏ i, scalar i) • FiniteTensor.external ρ y w
      induction w using PiTensorProduct.induction_on with
      | smul_tprod t w =>
        simp only [map_smul, FiniteTensor.external_tprod]
        have hscalar : (fun i => ρ' i (y i) (w i)) = fun i => scalar i • ρ i (y i) (w i) := rfl
        rw [hscalar, MultilinearMap.map_smul_univ]
        exact smul_comm _ _ _
      | add v w hv hw => simp only [map_add, hv, hw, smul_add]
    let f₀ : W →ₗ[ℂ] τ.obj := (SmoothRep.hom f).toLinearMap
    let g : T'.representation.IntertwiningMap (R.obj X).obj.representation :=
      { toLinearMap := f₀
        isIntertwining' := fun x => by
          apply LinearMap.ext
          intro w
          change f₀ (actionAfter x w) = (χ x.val : ℂ) • τ.obj.representation x.val (f₀ w)
          rw [action, map_smul]
          exact congrArg ((χ x.val : ℂ) • ·) ((SmoothRep.hom f).isIntertwining _ _ x w) }
    exact ⟨SmoothRep.ofHom g, v, hv⟩

end Langlands.KazhdanPatterson
