import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Representation.Filtration.CentralEigenspaceSplitting

/-! # Scalar action on determinant-power block tensors -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant scalar)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open scoped BigOperators commutatorElement

attribute [local instance] trivialCoefficientAction

universe uF uA uV

section Scalar

variable {G : Type*} [Group G] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V)

private theorem scalar_action_of_central_eigenvector (hirr : ρ.IsIrreducible)
    {z : G} (hz : z ∈ Subgroup.center G) {a : ℂ} {v : V} (hv : v ≠ 0)
    (he : ρ z v = a • v) : ∀ x, ρ z x = a • x := by
  let : ρ.IsIrreducible := hirr
  let E := CentralEigenspaceSplitting.eigenSubrep ρ z
    (fun g => (Subgroup.mem_center_iff.mp hz g).symm) a
  have hvE : v ∈ E := CentralEigenspaceSplitting.mem_eigenSubrep.mpr he
  have hE : E = ⊤ := (eq_bot_or_eq_top E).resolve_left (fun e => by
    rw [e] at hvE
    exact hv (CentralEigenspaceSplitting.mem_bot_iff.mp hvE))
  intro x
  have hx : x ∈ E := by
    rw [hE]
    exact CentralEigenspaceSplitting.mem_top x
  exact CentralEigenspaceSplitting.mem_eigenSubrep.mp hx

/-- If a vector satisfies an eigenvalue equation for an element of a subgroup,
then its image under an intertwiner into the restriction of a representation
satisfies the same eigenvalue equation for that element in the ambient group.
The image may be zero. -/
theorem restrictSubgroup_hom_eigen {G : Type*} [Group G] [TopologicalSpace G]
    {N : Subgroup G} {T : SmoothRep.{0, _, uV} ℂ N} {A : SmoothRep.{0, _, uV} ℂ G}
    (f : T ⟶ SmoothRep.restrictSubgroup N A) {y : N} {a : ℂ} {v : T}
    (hv : T.representation y v = a • v) :
    A.representation (y : G) (SmoothRep.hom f v) = a • SmoothRep.hom f v := by
  rw [← map_smul, ← hv]
  exact ((SmoothRep.hom f).isIntertwining _ _ y v).symm

end Scalar

private theorem external_apply_of_scalar {k : ℕ} {Γ : Fin k → Type uF} [∀ i, Group (Γ i)]
    {W : Fin k → Type uV} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i, Representation ℂ (Γ i) (W i)) (x : ∀ i, Γ i) (a : Fin k → ℂ)
    (h : ∀ i v, ρ i (x i) v = a i • v) (v : PiTensorProduct ℂ W) :
    FiniteTensor.external ρ x v = (∏ i, a i) • v := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod t v =>
    simp only [map_smul, FiniteTensor.external_tprod]
    rw [show (fun i => ρ i (x i) (v i)) = (fun i => a i • v i) from funext (fun i => h i (v i)),
      MultilinearMap.map_smul_univ]
    exact smul_comm _ _ _
  | add v w hv hw => simp only [map_add, hv, hw, smul_add]

section Power

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}

/-- The `e`-th powers of a tuple of block scalars as elements of the
blockwise determinant-power subgroup. -/
def blockScalarPowerLevi (B : BlockShape r) (e : ℕ) (a : Fin B.length → Fˣ) :
    BlockPowerLevi B e F :=
  fun i => ⟨scalar (a i) ^ e, (mem_determinantPowerSubgroup e (B.size i) _).mpr
    ⟨determinant (scalar (a i)), (map_pow determinant (scalar (a i)) e).symm⟩⟩

/-- Every lift of a scalar matrix of `e`-th power is central when
the coefficient group has exponent dividing `e`. -/
theorem mem_center_of_projection_eq_scalar_power
    (σ : CentralTwoCocycle (GeneralLinear r F) A) (e : ℕ) (hA : ∀ a : A, a ^ e = 1)
    {x : σ.Extension} {a : Fˣ} (hx : projection σ x = scalar a ^ e) :
    x ∈ Subgroup.center σ.Extension := by
  obtain ⟨y, hy⟩ := projection_surjective σ (scalar a)
  have hyc : y ^ e ∈ Subgroup.center σ.Extension := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hker : projection σ ⁅y, g⁆ = 1 := by
      rw [map_commutatorElement, hy, commutatorElement_eq_one_iff_commute]
      exact Matrix.GeneralLinearGroup.scalar_commute _ _
    exact (pow_mul_eq_mul_pow_of_commutator_mem_center e (σ.ker_projection_le_center hker)
      (σ.ker_projection_pow e hA _ hker)).symm
  have hker : x * (y ^ e)⁻¹ ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hx, hy, mul_inv_cancel]
  simpa only [inv_mul_cancel_right] using
    (Subgroup.center σ.Extension).mul_mem (σ.ker_projection_le_center hker) hyc

end Power

section Tensor

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hA : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  (π : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{uA, max uF uA, uV}
      (NormalizedTwoCocycle.Extension.inl (twistedBlockCocycle B κ H c i)) ε)
  (ω : Subgroup.center σ.Extension →* ℂˣ)
  (τ : letI : TopologicalSpace σ.Extension := D.topology
    GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε)

/-- A central element of the covered Levi over blockwise scalar powers acts
on the metaplectic tensor with modulus the product of the block moduli. -/
theorem IsGenuineMetaplecticTensorProduct.scalar_norm_of_blockScalarPower
    (hτ : IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hA Dᵢ hB π ω τ)
    (z : Subgroup.center (leviPreimage B σ)) (a : Fin B.length → Fˣ)
    (hz : ∀ i, coveredLeviBlockProjection B σ z.val i = scalar (a i) ^ e)
    (b : Fin B.length → ℝ)
    (hb : ∀ (i : Fin B.length) (x : (twistedBlockCocycle B κ H c i).Extension),
      projection (twistedBlockCocycle B κ H c i) x = scalar (a i) ^ e →
      letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      ∃ t : ℂ, ‖t‖ = b i ∧ ∀ v : (π i).obj, (π i).obj.representation x v = t • v) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ t : ℂ, ‖t‖ = ∏ i, b i ∧ ∀ v : τ.obj, τ.obj.representation z.val v = t • v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension :=
    fun i => (Dᵢ i).topology
  let : ∀ i, TopologicalSpace (powerFactorPreimage B e κ H c i) :=
    fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
  let zp : powerLeviPreimage B e σ := ⟨z.val.val, blockScalarPowerLevi B e a, by
    change B.leviEmbedding F (blockPowerInclusion B e (blockScalarPowerLevi B e a)) =
      projection σ z.val.val
    rw [← leviEmbedding_coveredLeviBlockProjection]
    exact congrArg (B.leviEmbedding F) (funext fun i => (hz i).symm)⟩
  let P := localAmbientPowerPresentation B e κ H c σ m hA hB
  obtain ⟨x, hx⟩ := P.surjective zp
  have hproj := congrArg (fun y : powerLeviPreimage B e σ => y.val.right) hx
  change B.leviEmbedding F (fun i => (x i).val.right) = projection σ z.val.val at hproj
  rw [← leviEmbedding_coveredLeviBlockProjection] at hproj
  have hxBlock (i : Fin B.length) :
      projection (twistedBlockCocycle B κ H c i) (x i).val = scalar (a i) ^ e :=
    (congrFun (B.leviEmbedding_injective F hproj) i).trans (hz i)
  choose t htnorm hteig using fun i => hb i (x i).val (hxBlock i)
  let V := fun i => (blockPowerRestriction B e ε κ H c Dᵢ i).obj (π i)
  let T := coveredLeviBlockPowerTensor B e σ he D ε κ H c m hA Dᵢ hB π
  obtain ⟨hirr, _, f, v, hv⟩ := hτ
  let y := coveredLeviPowerEquiv B e σ zp
  have hact : T.obj.representation y v = (∏ i, t i) • v := by
    rw [show y = coveredLeviPowerEquiv B e σ (P.projection x) from
      congrArg (coveredLeviPowerEquiv B e σ) hx.symm]
    change (coveredLeviPowerTensor B e σ he D ε κ H c m hA Dᵢ hB V).obj.representation
      (coveredLeviPowerEquiv B e σ (P.projection x)) v = _
    rw [coveredLeviPowerTensor_projection B e σ he D ε κ H c m hA Dᵢ hB V x]
    exact external_apply_of_scalar (fun i => (V i).obj.representation) x t hteig v
  have hw : τ.obj.representation z.val (SmoothRep.hom f v) =
      (∏ i, t i) • SmoothRep.hom f v :=
    restrictSubgroup_hom_eigen (N := coveredLeviPowerSubgroup B e σ) (A := τ.obj) f hact
  refine ⟨∏ i, t i, by simp only [norm_prod, htnorm], ?_⟩
  exact scalar_action_of_central_eigenvector τ.obj.representation hirr z.property hv hw

end Tensor

end Langlands.KazhdanPatterson
