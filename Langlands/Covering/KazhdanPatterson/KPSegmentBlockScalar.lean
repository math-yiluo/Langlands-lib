import Langlands.Covering.KazhdanPatterson.CoveredLeviIndividualBlock
import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Representation.Tensor.FiniteProperties

/-! # Central block scalar powers in a covered Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape determinant scalar)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe uF uA uV

section Powers

variable {G : Type*} [Group G] {A : Type uA} [CommGroup A]

private theorem conjugate_power_of_projection_eq (σ : CentralTwoCocycle G A)
    {e : ℕ} (hexp : ∀ a : A, a ^ e = 1) (g x y : σ.Extension)
    (h : projection σ g * projection σ x * (projection σ g)⁻¹ = projection σ y) :
    g * x ^ e * g⁻¹ = y ^ e := by
  rw [← conj_pow]
  apply pow_eq_of_map_eq_of_central_kernel e (projection σ) σ.ker_projection_le_center
    (σ.ker_projection_pow e hexp)
  simpa only [map_mul, map_inv] using h

private theorem commute_power_of_projection_commute (σ : CentralTwoCocycle G A)
    {e : ℕ} (hexp : ∀ a : A, a ^ e = 1) (x g : σ.Extension)
    (h : Commute (projection σ g) (projection σ x)) : Commute g (x ^ e) := by
  have hconj := conjugate_power_of_projection_eq σ hexp g x x (by
    rw [h.eq, mul_assoc, mul_inv_cancel, mul_one])
  exact (mul_inv_eq_iff_eq_mul.mp hconj)

end Powers

section BlockScalar

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F))

/-- Take the `e`-th power of the lift with unit coefficient of a scalar matrix. -/
def coverScalarPower (γ : CentralTwoCocycle (GeneralLinear r F) A) (e : ℕ) (a : Fˣ) :
    γ.Extension :=
  (⟨1, scalar a⟩ : γ.Extension) ^ e

@[simp]
theorem projection_coverScalarPower (γ : CentralTwoCocycle (GeneralLinear r F) A)
    (e : ℕ) (a : Fˣ) :
    projection γ (coverScalarPower γ e a) = scalar (a ^ e) := by
  rw [coverScalarPower, map_pow, map_pow]
  rfl

/-- If the coefficients are killed by `e`, a scalar power is central in the block cover. -/
theorem coverScalarPower_mem_center (γ : CentralTwoCocycle (GeneralLinear r F) A)
    (e : ℕ) (hexp : ∀ z : A, z ^ e = 1) (a : Fˣ) :
    coverScalarPower γ e a ∈ Subgroup.center γ.Extension := by
  refine Subgroup.mem_center_iff.mpr fun g => commute_power_of_projection_commute γ hexp _ g ?_
  exact (Matrix.GeneralLinearGroup.scalar_commute a (projection γ g)).symm

/-- The power of a lifted scalar supported in block `i`, viewed in the covered Levi. -/
def coveredLeviBlockScalarPower (e : ℕ) (i : Fin B.length) (a : Fˣ) :
    leviPreimage B σ :=
  coveredLeviBlockInclusion B σ κ H c m i
    (coverScalarPower (twistedBlockCocycle B κ H c i) e a)

private theorem projection_blockLift (i : Fin B.length) (x : (twistedBlockCocycle B κ H c i).Extension) :
    projection σ (coveredLeviBlockInclusion B σ κ H c m i x).val =
      B.leviEmbedding F (leviBlockInclusion B i x.right) := rfl

/-- The power test projects to the scalar `a ^ e` in block `i`. -/
theorem projection_coveredLeviBlockScalarPower (e : ℕ) (i : Fin B.length) (a : Fˣ) :
    projection σ (coveredLeviBlockScalarPower B σ κ H c m e i a).val =
      B.leviEmbedding F (leviBlockInclusion B i (scalar (a ^ e))) := by
  rw [coveredLeviBlockScalarPower, projection_blockLift]
  exact congrArg (fun x => B.leviEmbedding F (leviBlockInclusion B i x))
    (projection_coverScalarPower _ e a)

/-- A permutation or other conjugation carrying one block scalar to another in the base
group carries the indicated powers of their lifts to one another in the cover. -/
theorem coveredLeviBlockScalarPower_conj (e : ℕ) (hexp : ∀ z : A, z ^ e = 1)
    (g : σ.Extension) (i j : Fin B.length) (a : Fˣ)
    (h : projection σ g * B.leviEmbedding F (leviBlockInclusion B i (scalar a)) *
        (projection σ g)⁻¹ = B.leviEmbedding F (leviBlockInclusion B j (scalar a))) :
    g * (coveredLeviBlockScalarPower B σ κ H c m e i a).val * g⁻¹ =
      (coveredLeviBlockScalarPower B σ κ H c m e j a).val := by
  unfold coveredLeviBlockScalarPower coverScalarPower
  rw [map_pow, map_pow, Subgroup.coe_pow, Subgroup.coe_pow]
  exact conjugate_power_of_projection_eq σ hexp g _ _ h

/-- A lifted block scalar to the coefficient exponent is central in the covered Levi. -/
theorem coveredLeviBlockScalarPower_mem_center (e : ℕ) (hexp : ∀ z : A, z ^ e = 1)
    (i : Fin B.length) (a : Fˣ) :
    coveredLeviBlockScalarPower B σ κ H c m e i a ∈ Subgroup.center (leviPreimage B σ) := by
  refine Subgroup.mem_center_iff.mpr fun g => ?_
  apply Subtype.ext
  unfold coveredLeviBlockScalarPower coverScalarPower
  simp only [map_pow, Subgroup.coe_mul, Subgroup.coe_pow]
  apply commute_power_of_projection_commute σ hexp
  rw [projection_blockLift, ← leviEmbedding_coveredLeviBlockProjection B σ g]
  have h : Commute (coveredLeviBlockProjection B σ g) (Pi.mulSingle i (scalar a)) := by
    change _ * _ = _ * _
    funext j
    by_cases hj : j = i
    · subst j
      simpa only [Pi.mul_apply, Pi.mulSingle_eq_same] using
        (Matrix.GeneralLinearGroup.scalar_commute a (coveredLeviBlockProjection B σ g i)).symm
    · simp [Pi.mulSingle_eq_of_ne hj]
  exact h.map (B.leviEmbedding F)

end BlockScalar

section Action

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

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The scalar by which a block power acts on that factor is also its scalar on the
metaplectic tensor product. -/
theorem IsGenuineMetaplecticTensorProduct.blockScalarPower_action
    {π : ∀ i : Fin B.length,
      letI := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max uF uA, uV} (inl (twistedBlockCocycle B κ H c i)) ε}
    {ω : Subgroup.center σ.Extension →* ℂˣ}
    {τ : letI := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε}
    (hτ : IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω τ)
    (i : Fin B.length) (a : Fˣ) (z : ℂ)
    (hπ : letI := (Dᵢ i).topology
      ∀ v : (π i).obj,
        (π i).obj.representation (coverScalarPower (twistedBlockCocycle B κ H c i) e a) v =
          z • v) :
    letI := D.topology
    ∀ v : τ.obj, τ.obj.representation (coveredLeviBlockScalarPower B σ κ H c m e i a) v =
      z • v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ j : Fin B.length, TopologicalSpace (twistedBlockCocycle B κ H c j).Extension :=
    fun j => (Dᵢ j).topology
  let : ∀ j, TopologicalSpace (powerFactorPreimage B e κ H c j) :=
    fun j => powerFactorPreimageTopology B e κ H c j (Dᵢ j)
  let s := coverScalarPower (twistedBlockCocycle B κ H c i) e a
  let t : powerFactorPreimage B e κ H c i :=
    ⟨s, (mem_determinantPowerSubgroup e _ _).mpr ⟨determinant (scalar a), by
      change _ = determinant (projection _ s)
      rw [projection_coverScalarPower, map_pow, map_pow]⟩⟩
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  let y := coveredLeviPowerEquiv B e σ (p.projection (Pi.mulSingle i t))
  let b := coveredLeviBlockScalarPower B σ κ H c m e i a
  have hy : y.val = b := coveredLeviPowerEquiv_projection_mulSingle B σ κ H c m e hexp hB i t
  let V := fun j => (blockPowerRestriction B e ε κ H c Dᵢ j).obj (π j)
  let T := (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj
  have ht (w : T) : T.representation y w = z • w := by
    change (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj.representation
      (coveredLeviPowerEquiv B e σ (p.projection (Pi.mulSingle i t))) w = _
    rw [coveredLeviPowerTensor_projection]
    change (FiniteTensor.external (fun j => (V j).obj.representation) (Pi.mulSingle i t))
      (w : PiTensorProduct ℂ fun j => (V j).obj) = z • (w : PiTensorProduct ℂ fun j => (V j).obj)
    rw [FiniteTensor.external_mulSingle]
    have hslot : (V i).obj.representation t = z • LinearMap.id := LinearMap.ext hπ
    rw [hslot, FiniteTensor.slot, PiTensorProduct.map_update_smul, Function.update_eq_self,
      PiTensorProduct.map_id]
    rfl
  obtain ⟨hirr, _, f, x, hx⟩ := hτ
  have hex : τ.obj.representation b (SmoothRep.hom f x) = z • SmoothRep.hom f x := by
    rw [← hy]
    have h := (SmoothRep.hom f).isIntertwining _ _ y x
    change SmoothRep.hom f (T.representation y x) =
      τ.obj.representation y.val (SmoothRep.hom f x) at h
    rw [ht, map_smul] at h
    exact h.symm
  have hb : b ∈ Subgroup.center (leviPreimage B σ) :=
    coveredLeviBlockScalarPower_mem_center B σ κ H c m e hexp i a
  let L : τ.obj.representation.IntertwiningMap τ.obj.representation :=
    { toLinearMap := τ.obj.representation b - z • LinearMap.id
      isIntertwining' := fun g => by
        have hbg : Commute g b := Subgroup.mem_center_iff.mp hb g
        have hcomm := hbg.map τ.obj.representation
        ext w
        change τ.obj.representation b (τ.obj.representation g w) -
            z • τ.obj.representation g w =
          τ.obj.representation g (τ.obj.representation b w - z • w)
        rw [map_sub, map_smul]
        exact congrArg (· - z • τ.obj.representation g w)
          (LinearMap.congr_fun hcomm.eq.symm w) }
  have hL : L (SmoothRep.hom f x) = 0 := sub_eq_zero.mpr hex
  let : Representation.IsIrreducible τ.obj.representation := hirr
  have hzero := (Representation.IsIrreducible.bijective_or_eq_zero L).resolve_left
    (fun h => hx (h.1 (hL.trans (map_zero L).symm)))
  intro v
  exact sub_eq_zero.mp (show L v = 0 by rw [hzero]; rfl)

end Action

end Langlands.KazhdanPatterson
