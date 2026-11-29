import Langlands.Covering.KazhdanPatterson.DeterminantPowerProduct
import Langlands.Covering.KazhdanPatterson.GenuineSmooth
import Langlands.Representation.Tensor.Finite

/-! # Descent of genuine tensors to the determinant-power central product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl)
open FiniteTensor (external external_tprod isSmooth_external)

universe uF uA uG uE uV

section CentralProduct

variable {k : ℕ} {A : Type uA} [CommGroup A]
  {G : Fin k → Type uG} [∀ i, Group (G i)] {E : Type uE} [Group E]
  (ι : ∀ i, A →* G i) (j : A →* E)

/-- A quotient of the product acting groups that identifies the block coefficients. -/
structure CentralProductPresentation where
  projection : (∀ i, G i) →* E
  surjective : Function.Surjective projection
  project_coefficients : ∀ a : Fin k → A, projection (fun i => ι i (a i)) = j (∏ i, a i)
  kernel_coefficients : ∀ x ∈ projection.ker,
    ∃ a : Fin k → A, (∏ i, a i) = 1 ∧ x = fun i => ι i (a i)

variable (p : CentralProductPresentation ι j)
  {V : Fin k → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (ρ : ∀ i, Representation ℂ (G i) (V i)) (ε : FaithfulCoefficientCharacter A)
  (hρ : ∀ i a v, ρ i (ι i a) v = (ε.val a : ℂ) • v)

include hρ in
/-- A tuple of block scalars acts through the character of their product. -/
theorem external_scalar_product (a : Fin k → A) (v : PiTensorProduct ℂ V) :
    external ρ (fun i => ι i (a i)) v = (ε.val (∏ i, a i) : ℂ) • v := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod t w =>
    simp only [map_smul, external_tprod]
    have hw : (fun i => ρ i (ι i (a i)) (w i)) = fun i => (ε.val (a i) : ℂ) • w i :=
      funext (fun i => hρ i (a i) (w i))
    rw [hw, MultilinearMap.map_smul_univ, map_prod, Units.coe_prod]
    exact smul_comm _ _ _
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

include hρ in
private theorem external_kills_centralProductKernel : p.projection.ker ≤ (external ρ).asGroupHom.ker := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := p.kernel_coefficients x hx
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  rw [Representation.asGroupHom_apply, Units.val_one]
  apply LinearMap.ext
  intro v
  rw [external_scalar_product ι ρ ε hρ, ha, map_one, Units.val_one, one_smul]
  rfl

/-- The external tensor of genuine block actions descends through the central product. -/
def centralProductTensorAction : Representation ℂ E (PiTensorProduct ℂ V) :=
  (Units.coeHom _).comp (p.projection.liftOfSurjective p.surjective
    ⟨(external ρ).asGroupHom, external_kills_centralProductKernel ι j p ρ ε hρ⟩)

@[simp]
theorem centralProductTensorAction_projection (x : ∀ i, G i) :
    centralProductTensorAction ι j p ρ ε hρ (p.projection x) = external ρ x := by
  simp only [centralProductTensorAction, MonoidHom.comp_apply,
    MonoidHom.liftOfRightInverse_comp_apply, Units.coeHom_apply, Representation.asGroupHom_apply]

/-- The descended representation has the prescribed genuine coefficient action. -/
theorem centralProductTensorAction_coefficient (hk : 0 < k) (a : A) (v : PiTensorProduct ℂ V) :
    centralProductTensorAction ι j p ρ ε hρ (j a) v = (ε.val a : ℂ) • v := by
  let i₀ : Fin k := ⟨0, hk⟩
  let t : Fin k → A := Pi.mulSingle i₀ a
  have ht : (∏ i, t i) = a := Fintype.prod_pi_mulSingle' i₀ a
  have hq := p.project_coefficients t
  rw [ht] at hq
  rw [← hq, centralProductTensorAction_projection, external_scalar_product ι ρ ε hρ, ht]

section Smooth

variable [∀ i, TopologicalSpace (G i)] [TopologicalSpace E]
  (hOpen : IsOpenMap p.projection) (hSmooth : ∀ i, IsSmooth (ρ i))

include hOpen hSmooth in
/-- The tensor descent is smooth for an open projection of the acting groups. -/
theorem isSmooth_centralProductTensorAction : IsSmooth (centralProductTensorAction ι j p ρ ε hρ) := by
  intro v
  obtain ⟨K, hK⟩ := (isSmooth_external ρ hSmooth) v
  refine ⟨⟨K.toSubgroup.map p.projection, hOpen _ K.isOpen⟩, ?_⟩
  rintro ⟨_, x, hx, rfl⟩
  change centralProductTensorAction ι j p ρ ε hρ (p.projection x) v = v
  rw [centralProductTensorAction_projection]
  exact hK ⟨x, hx⟩

/-- The smooth genuine tensor on the quotient. -/
def centralProductGenuineTensor (hk : 0 < k) : GenuineSmoothRep.{uA, uE, uV} j ε :=
  ⟨SmoothRep.of (centralProductTensorAction ι j p ρ ε hρ)
      (isSmooth_centralProductTensorAction ι j p ρ ε hρ hOpen hSmooth),
    fun a v => centralProductTensorAction_coefficient ι j p ρ ε hρ hk a v⟩

end Smooth
end CentralProduct

section PowerBlocks

attribute [local instance] trivialCoefficientAction

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ) (hexp : ∀ a : A, a ^ e = 1)

/-- The determinant-power block map gives the central product for tensor descent. -/
def blockPowerCentralProductPresentation (hB : 0 < B.length) :
    CentralProductPresentation (fun i => inl (blockPowerFactorCocycle B e κ H c i))
      (inl (blockPowerLeviCocycle B e κ H c)) where
  projection := blockPowerProductHom B e κ H c hexp
  surjective := blockPowerProductHom_surjective B e κ H c hexp hB
  project_coefficients a := by
    apply NormalizedTwoCocycle.Extension.ext
    · rfl
    · rfl
  kernel_coefficients x hx := by
    change x ∈ (blockPowerProductHom B e κ H c hexp).ker at hx
    rw [ker_blockPowerProductHom B e κ H c hexp] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, MonoidHom.mem_ker.mp ha, rfl⟩

end PowerBlocks
end Langlands.KazhdanPatterson
