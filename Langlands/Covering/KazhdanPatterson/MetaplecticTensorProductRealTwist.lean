import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProduct
import Langlands.Covering.KazhdanPatterson.OrderedLeviAssembly

/-! # Block determinant twists of metaplectic tensor products -/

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

local notation "blockProjection" i =>
  MonoidHom.comp (Pi.evalMonoidHom (fun j => GeneralLinear (B.size j) F) i)
    (coveredLeviBlockProjection B σ)

/-- Multiply the real powers of the determinant norms of the individual blocks. -/
def coveredLeviBlockRealPowerCharacter (a : Fin B.length → ℝ) : leviPreimage B σ →* ℂˣ :=
  ∏ i : Fin B.length, kpRealPowerCharacter (blockProjection i) (a i)

theorem coe_coveredLeviBlockRealPowerCharacter (a : Fin B.length → ℝ) (x : leviPreimage B σ) :
    (coveredLeviBlockRealPowerCharacter B σ a x : ℂ) =
      ((∏ i : Fin B.length, (LocalField.residueNormalizedAbsoluteValue F
        (determinant (coveredLeviBlockProjection B σ x i) : F)) ^ a i : ℝ) : ℂ) := by
  simp only [coveredLeviBlockRealPowerCharacter, MonoidHom.finsetProd_apply, Units.coe_prod,
    coe_kpRealPowerCharacter, MonoidHom.comp_apply, Pi.evalMonoidHom_apply, Complex.ofReal_prod]

theorem coveredLeviBlockRealPowerCharacter_coefficient
    (a : Fin B.length → ℝ) (z : A) :
    coveredLeviBlockRealPowerCharacter B σ a (leviPreimageCoefficientInclusion B σ z) = 1 := by
  have hp : coveredLeviBlockProjection B σ (leviPreimageCoefficientInclusion B σ z) = 1 := by
    apply B.leviEmbedding_injective F
    rw [leviEmbedding_coveredLeviBlockProjection, map_one]
    exact projection_inl σ z
  apply Units.ext
  simp [coe_coveredLeviBlockRealPowerCharacter, hp]

theorem isOpen_ker_coveredLeviBlockRealPowerCharacter (a : Fin B.length → ℝ) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsOpen ((coveredLeviBlockRealPowerCharacter B σ a).ker : Set (leviPreimage B σ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have hc : Continuous (coveredLeviBlockProjection B σ) :=
    (B.leviEquivContinuous F).symm.continuous.comp
      ((D.continuous_projection.comp continuous_subtype_val).subtype_mk _)
  let S := ⨅ i : Fin B.length, (kpRealPowerCharacter (blockProjection i) (a i)).ker
  have hS : IsOpen (S : Set (leviPreimage B σ)) := by
    rw [show (S : Set (leviPreimage B σ)) =
      ⋂ i : Fin B.length, ((kpRealPowerCharacter (blockProjection i) (a i)).ker :
        Set (leviPreimage B σ)) by simp only [S, Subgroup.coe_iInf]]
    exact isOpen_iInter_of_finite fun i => isOpen_ker_kpRealPowerCharacter _ ((continuous_apply i).comp hc) _
  apply Subgroup.isOpen_mono (H₁ := S) _ hS
  intro x hx
  rw [MonoidHom.mem_ker, coveredLeviBlockRealPowerCharacter, MonoidHom.finsetProd_apply]
  exact Finset.prod_eq_one fun i _ =>
    MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hx i)

/-- The blockwise character with common exponent is the restriction of the ambient character. -/
theorem coveredLeviBlockRealPowerCharacter_const (s : ℝ) :
    coveredLeviBlockRealPowerCharacter B σ (fun _ => s) =
      (kpRealPowerCharacter (projection σ) s).comp (leviPreimage B σ).subtype := by
  apply MonoidHom.ext
  intro x
  let χ := realPowerCharacter (Plancherel.fieldNormUnits F) s
  change coveredLeviBlockRealPowerCharacter B σ (fun _ => s) x =
    χ (determinant (projection σ x.val))
  rw [← leviEmbedding_coveredLeviBlockProjection B σ x, determinant_leviEmbedding_eq_prod, map_prod]
  simp only [coveredLeviBlockRealPowerCharacter, MonoidHom.finsetProd_apply]
  rfl

/-- Twist a genuine Levi representation by the block determinant powers. -/
def coveredLeviBlockRealPowerTwist (a : Fin B.length → ℝ) :
    letI : TopologicalSpace σ.Extension := D.topology
    GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε ⥤
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε :=
  letI : TopologicalSpace σ.Extension := D.topology
  GenuineSmoothRep.twistFunctor _ ε (coveredLeviBlockRealPowerCharacter B σ a)
    (isOpen_ker_coveredLeviBlockRealPowerCharacter B σ D a)
    (coveredLeviBlockRealPowerCharacter_coefficient B σ a)

variable (e : ℕ) (he : (e : F) ≠ 0)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ z : A, z ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)

local notation "blockCocycle" i => twistedBlockCocycle B κ H c i

/-- Apply powers of the corresponding determinant norms to the block representations. -/
def kpBlockRealPowerTwist
    (π : ∀ i : Fin B.length,
      letI : TopologicalSpace (blockCocycle i).Extension := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max uF uA, uV} (inl (blockCocycle i)) ε)
    (a : Fin B.length → ℝ) (i : Fin B.length) :
    letI : TopologicalSpace (blockCocycle i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{uA, max uF uA, uV} (inl (blockCocycle i)) ε :=
  letI : TopologicalSpace (blockCocycle i).Extension := (Dᵢ i).topology
  (kpRealPowerTwist (inl (blockCocycle i)) (projection (blockCocycle i))
    (Dᵢ i).continuous_projection (projection_inl (blockCocycle i)) ε (a i)).obj (π i)

local notation "IsProduct" => IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The block determinant twist takes a metaplectic tensor product to a metaplectic tensor
product of the twisted factors, with the corresponding twist of its central character. -/
theorem IsGenuineMetaplecticTensorProduct.blockRealPowerTwist
    (π : ∀ i : Fin B.length,
      letI : TopologicalSpace (blockCocycle i).Extension := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max uF uA, uV} (inl (blockCocycle i)) ε)
    (a : Fin B.length → ℝ) (ω : Subgroup.center σ.Extension →* ℂˣ)
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε)
    (hτ : IsProduct π ω τ) :
    IsProduct (kpBlockRealPowerTwist B ε κ H c Dᵢ π a)
      ((coveredLeviBlockRealPowerCharacter B σ a).comp
        (Subgroup.inclusion (center_le_leviPreimage B σ)) * ω)
      ((coveredLeviBlockRealPowerTwist B σ D ε a).obj τ) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i : Fin B.length, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  let χ := coveredLeviBlockRealPowerCharacter B σ a
  let X := (coveredLeviBlockRealPowerTwist B σ D ε a).obj τ
  let R := coveredLeviPowerRestriction B e σ D ε
  let π' := kpBlockRealPowerTwist B ε κ H c Dᵢ π a
  let V := fun i => (blockPowerRestriction B e ε κ H c Dᵢ i).obj (π i)
  let V' := fun i => (blockPowerRestriction B e ε κ H c Dᵢ i).obj (π' i)
  let T := (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj
  let T' := (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V').obj
  obtain ⟨hirr, hcenter, f, v, hv⟩ := hτ
  refine ⟨(SmoothRep.isIrreducible_twist_iff χ
    (isOpen_ker_coveredLeviBlockRealPowerCharacter B σ D a) τ.obj).mpr hirr, ?_, ?_⟩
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
        kpRealPowerCharacter (projection (blockCocycle i)) (a i) (y i).val
      have hχ : (χ (j (p.projection y)).val : ℂ) = ∏ i, scalar i := by
        simp only [χ, coe_coveredLeviBlockRealPowerCharacter, hpr, scalar, coe_kpRealPowerCharacter,
          Complex.ofReal_prod]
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
