import Langlands.Covering.KazhdanPatterson.BlockTensorTransfer
import Langlands.Covering.KazhdanPatterson.CoveredLeviIndividualBlock
import Langlands.Covering.KazhdanPatterson.KPSegment
import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair
import Langlands.Representation.Tensor.PairSlotMap

/-!
# The power tensor of two blocks inside a uniform metaplectic tensor

Let `τ` be a metaplectic tensor product of genuine representations `π i` of the cover of `GL_r`
on the covered Levi of the uniform shape `(r, …, r)` of `GL_{tr}`, and let `a ≠ b` be two blocks.
Suppose a homomorphism `ι` from the covered Levi of the two-block shape `(r, r)` of `GL_s`
(`r + r = s`) to the uniform covered Levi carries the inclusions of the two blocks to the
inclusions of blocks `a` and `b`, at least on the determinant-power preimages. Then the power
tensor of `(π a, π b)` maps nonzero and equivariantly into the restriction of `τ ∘ ι` to the
determinant-power subgroup: hold the factors of the other blocks at vectors where the witnessing
intertwiner of `τ` is nonzero.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

private theorem fin_ofPair_cases {r s : ℕ} (hr : 0 < r) (hs : r + r = s)
    (i : Fin (BlockShape.ofPair r r hr hr hs).length) :
    i = ⟨0, Nat.zero_lt_two⟩ ∨ i = ⟨1, Nat.one_lt_two⟩ := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl
  | ⟨k + 2, hk⟩ => exact absurd hk (by change ¬ (k + 2 < 2); omega)

set_option maxHeartbeats 20000000 in
/-- The power tensor of the factors of two distinct blocks `a, b` of a uniform metaplectic tensor
`τ` maps nonzero and equivariantly into the restriction of `τ ∘ ι` to the determinant-power
subgroup of the covered Levi of the shape `(r, r)`, for a homomorphism `ι` carrying the two block
inclusions, on determinant-power preimages, to the inclusions of blocks `a` and `b`. -/
theorem exists_blockPairPowerTensor_intertwining
    {t r s : ℕ} (hr : 0 < r) (ht : 0 < (BlockShape.uniform t r hr).length) (hs : r + r = s)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform t r hr)
        (fun i => K ((BlockShape.uniform t r hr).size i)) H c) (G (t * r))
      (MonoidHom.id _) ((BlockShape.uniform t r hr).leviEmbedding F))
    (m₂ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair r r hr hr hs)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c) (G s)
      (MonoidHom.id _) ((BlockShape.ofPair r r hr hr hs).leviEmbedding F))
    (π : ∀ i : Fin (BlockShape.uniform t r hr).length,
      KPGenuineSmoothRep.{u, u} (G ((BlockShape.uniform t r hr).size i))
        (D ((BlockShape.uniform t r hr).size i)).topology ε)
    (ω : Subgroup.center (G (t * r)).Extension →* ℂˣ)
    (τ : letI := (D (t * r)).topology
      GenuineSmoothRep.{u, u, u}
        (leviPreimageCoefficientInclusion (BlockShape.uniform t r hr) (G (t * r))) ε)
    (hτ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform t r hr) n (G (t * r)) hn
      (D (t * r)) ε (fun i => K ((BlockShape.uniform t r hr).size i)) H c m hA
      (fun i => D ((BlockShape.uniform t r hr).size i)) ht π ω τ)
    (a b : Fin (BlockShape.uniform t r hr).length) (hab : a ≠ b)
    (ι : leviPreimage (BlockShape.ofPair r r hr hr hs) (G s) →*
      leviPreimage (BlockShape.uniform t r hr) (G (t * r)))
    (hι₀ : ∀ x : (G r).Extension, x ∈ determinantPowerPreimage (G r) n →
      ((ι (coveredLeviBlockInclusion (BlockShape.ofPair r r hr hr hs) (G s)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ (0 : Fin 2) x)) :
          (G (t * r)).Extension) =
        coveredLeviBlockInclusion (BlockShape.uniform t r hr) (G (t * r))
          (fun i => K ((BlockShape.uniform t r hr).size i)) H c m a x)
    (hι₁ : ∀ x : (G r).Extension, x ∈ determinantPowerPreimage (G r) n →
      ((ι (coveredLeviBlockInclusion (BlockShape.ofPair r r hr hr hs) (G s)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ (1 : Fin 2) x)) :
          (G (t * r)).Extension) =
        coveredLeviBlockInclusion (BlockShape.uniform t r hr) (G (t * r))
          (fun i => K ((BlockShape.uniform t r hr).size i)) H c m b x) :
    letI := (D (t * r)).topology
    letI := (D s).topology
    ∃ P : Representation.IntertwiningMap
        (coveredLeviBlockPowerTensor (BlockShape.ofPair r r hr hr hs) n (G s) hn (D s) ε
          (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ hA
          (fun i => D ((BlockShape.ofPair r r hr hr hs).size i)) Nat.zero_lt_two
          (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
            hr hr hs (π a) (π b))).obj.representation
        ((τ.obj.representation.comp ι).comp
          (coveredLeviPowerSubgroup (BlockShape.ofPair r r hr hr hs) n (G s)).subtype),
      P ≠ 0 := by
  classical
  let : TopologicalSpace (G (t * r)).Extension := (D (t * r)).topology
  let : TopologicalSpace (G s).Extension := (D s).topology
  let : TopologicalSpace (G r).Extension := (D r).topology
  let : ∀ i : Fin (BlockShape.uniform t r hr).length,
      TopologicalSpace (G ((BlockShape.uniform t r hr).size i)).Extension :=
    fun i => (D ((BlockShape.uniform t r hr).size i)).topology
  let : ∀ i : Fin (BlockShape.ofPair r r hr hr hs).length,
      TopologicalSpace (G ((BlockShape.ofPair r r hr hr hs).size i)).Extension :=
    fun i => (D ((BlockShape.ofPair r r hr hr hs).size i)).topology
  let : ∀ i : Fin 2, TopologicalSpace (G ((BlockShape.ofPair r r hr hr hs).size i)).Extension :=
    fun i => (D ((BlockShape.ofPair r r hr hr hs).size i)).topology
  let B := BlockShape.uniform t r hr
  let B₂ := BlockShape.ofPair r r hr hr hs
  let κ := fun i : Fin B.length => K (B.size i)
  let κ₂ := fun i : Fin B₂.length => K (B₂.size i)
  let fam := blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
    hr hr hs (π a) (π b)
  let p := localAmbientPowerPresentation B n κ H c (G (t * r)) m hA ht
  let p₂ := localAmbientPowerPresentation B₂ n κ₂ H c (G s) m₂ hA Nat.zero_lt_two
  let V : Fin B.length → Type u := fun i => (π i).obj
  let W : Fin 2 → Type u := fun i => (fam i).obj
  let i₀ : Fin B₂.length := ⟨0, Nat.zero_lt_two⟩
  let i₁ : Fin B₂.length := ⟨1, Nat.one_lt_two⟩
  obtain ⟨-, -, f, x, hx⟩ := hτ
  let fl : PiTensorProduct ℂ V →ₗ[ℂ] _ := (SmoothRep.hom f).toLinearMap
  -- a pure tensor on which the witnessing intertwiner is nonzero
  have hpure : ∃ w : ∀ i, V i, fl (PiTensorProduct.tprod ℂ w) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hx
    have key : ∀ z : PiTensorProduct ℂ V, fl z = 0 := by
      intro z
      induction z using PiTensorProduct.induction_on with
      | smul_tprod r v => rw [map_smul, hcon v, smul_zero]
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
    exact key x
  obtain ⟨w, hw⟩ := hpure
  let Φ : PiTensorProduct ℂ W →ₗ[ℂ] PiTensorProduct ℂ V :=
    FiniteTensor.pairSlotMap w hab (LinearMap.id : V a →ₗ[ℂ] V a) (LinearMap.id : V b →ₗ[ℂ] V b)
  -- the image of a power tuple of the two blocks
  have hmove : ∀ y : ∀ i, powerFactorPreimage B₂ n κ₂ H c i,
      ∃ q : coveredLeviPowerSubgroup B n (G (t * r)),
        ι (coveredLeviPowerEquiv B₂ n (G s) (p₂.projection y)).val = q.val ∧
        ∀ z : PiTensorProduct ℂ W,
          Φ (FiniteTensor.external (fun i => (fam i).obj.representation)
              (fun i => (y i : (twistedBlockCocycle B₂ κ₂ H c i).Extension)) z) =
            (coveredLeviBlockPowerTensor B n (G (t * r)) hn (D (t * r)) ε κ H c m hA
              (fun i => D (B.size i)) ht π).obj.representation q (Φ z) := by
    intro y
    let y₀ : powerFactorPreimage B n κ H c a := ⟨(y i₀).val, (y i₀).property⟩
    let y₁ : powerFactorPreimage B n κ H c b := ⟨(y i₁).val, (y i₁).property⟩
    let ye : ∀ i, powerFactorPreimage B n κ H c i :=
      Pi.mulSingle (M := fun i => powerFactorPreimage B n κ H c i) a y₀ *
        Pi.mulSingle (M := fun i => powerFactorPreimage B n κ H c i) b y₁
    refine ⟨coveredLeviPowerEquiv B n (G (t * r)) (p.projection ye), ?_, ?_⟩
    · have hy : y = Pi.mulSingle (M := fun i => powerFactorPreimage B₂ n κ₂ H c i) i₀ (y i₀) *
          Pi.mulSingle (M := fun i => powerFactorPreimage B₂ n κ₂ H c i) i₁ (y i₁) := by
        have h01 : i₀ ≠ i₁ := fun h => absurd (congrArg Fin.val h) (by simp [i₀, i₁])
        funext i
        rcases fin_ofPair_cases hr hs i with rfl | rfl
        · show y i₀ = (Pi.mulSingle (M := fun i => powerFactorPreimage B₂ n κ₂ H c i) i₀ (y i₀) *
            Pi.mulSingle (M := fun i => powerFactorPreimage B₂ n κ₂ H c i) i₁ (y i₁)) i₀
          rw [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h01, mul_one]
        · show y i₁ = (Pi.mulSingle (M := fun i => powerFactorPreimage B₂ n κ₂ H c i) i₀ (y i₀) *
            Pi.mulSingle (M := fun i => powerFactorPreimage B₂ n κ₂ H c i) i₁ (y i₁)) i₁
          rw [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h01.symm, one_mul]
      have hy' : p₂.projection y =
          p₂.projection (Pi.mulSingle (M := fun i => powerFactorPreimage B₂ n κ₂ H c i) i₀ (y i₀)) *
            p₂.projection (Pi.mulSingle (M := fun i => powerFactorPreimage B₂ n κ₂ H c i) i₁
              (y i₁)) := by
        rw [← map_mul, ← hy]
      have e1 : (coveredLeviPowerEquiv B₂ n (G s) (p₂.projection y)).val =
          coveredLeviBlockInclusion B₂ (G s) κ₂ H c m₂ i₀ (y i₀).val *
            coveredLeviBlockInclusion B₂ (G s) κ₂ H c m₂ i₁ (y i₁).val := by
        rw [hy', map_mul, Subgroup.coe_mul,
          coveredLeviPowerEquiv_projection_mulSingle B₂ (G s) κ₂ H c m₂ n hA Nat.zero_lt_two,
          coveredLeviPowerEquiv_projection_mulSingle B₂ (G s) κ₂ H c m₂ n hA Nat.zero_lt_two]
      have e2 : (coveredLeviPowerEquiv B n (G (t * r)) (p.projection ye)).val =
          coveredLeviBlockInclusion B (G (t * r)) κ H c m a y₀.val *
            coveredLeviBlockInclusion B (G (t * r)) κ H c m b y₁.val := by
        rw [map_mul p.projection, map_mul, Subgroup.coe_mul,
          coveredLeviPowerEquiv_projection_mulSingle B (G (t * r)) κ H c m n hA ht,
          coveredLeviPowerEquiv_projection_mulSingle B (G (t * r)) κ H c m n hA ht]
      apply Subtype.ext
      rw [e1, e2, map_mul, Subgroup.coe_mul]
      exact congrArg₂ (· * ·) (hι₀ _ (y i₀).property) (hι₁ _ (y i₁).property)
    · intro z
      have hq := coveredLeviBlockPowerTensor_apply B n (G (t * r)) hn (D (t * r)) ε κ H c m hA
        (fun i => D (B.size i)) ht π ye
      rw [hq]
      have hya : (ye a).val = (y i₀).val := by
        change (Pi.mulSingle (M := fun i => powerFactorPreimage B n κ H c i) a y₀ a *
          Pi.mulSingle (M := fun i => powerFactorPreimage B n κ H c i) b y₁ a).val = _
        rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hab, mul_one]
      have hyb : (ye b).val = (y i₁).val := by
        change (Pi.mulSingle (M := fun i => powerFactorPreimage B n κ H c i) a y₀ b *
          Pi.mulSingle (M := fun i => powerFactorPreimage B n κ H c i) b y₁ b).val = _
        rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hab.symm, one_mul]
      refine FiniteTensor.pairSlotMap_comp w hab LinearMap.id LinearMap.id _ _
        (fun i => (fam i).obj.representation (y i : (twistedBlockCocycle B₂ κ₂ H c i).Extension))
        (fun i => (π i).obj.representation (ye i : (twistedBlockCocycle B κ H c i).Extension))
        (fun v => FiniteTensor.external_tprod _ _ v) (fun v => FiniteTensor.external_tprod _ _ v)
        ?_ ?_ ?_ z
      · intro i hia hib
        have h1 : ye i = 1 := by
          change Pi.mulSingle (M := fun i => powerFactorPreimage B n κ H c i) a y₀ i *
            Pi.mulSingle (M := fun i => powerFactorPreimage B n κ H c i) b y₁ i = 1
          rw [Pi.mulSingle_eq_of_ne hia, Pi.mulSingle_eq_of_ne hib, mul_one]
        change (π i).obj.representation (ye i).val (w i) = w i
        rw [h1, OneMemClass.coe_one, map_one, Module.End.one_apply]
      · intro v
        change (π a).obj.representation (ye a).val v =
          (π a).obj.representation (y i₀).val v
        rw [hya]
      · intro v
        change (π b).obj.representation (ye b).val v =
          (π b).obj.representation (y i₁).val v
        rw [hyb]
  let P := (fl ∘ₗ Φ).intertwiningMap_of_isIntertwiningMap
    (ρ := (coveredLeviBlockPowerTensor B₂ n (G s) hn (D s) ε κ₂ H c m₂ hA
      (fun i => D (B₂.size i)) Nat.zero_lt_two fam).obj.representation)
    (σ := (τ.obj.representation.comp ι).comp (coveredLeviPowerSubgroup B₂ n (G s)).subtype)
    (fun g z => by
      obtain ⟨y, rfl⟩ := ((coveredLeviPowerEquiv B₂ n (G s)).surjective.comp p₂.surjective) g
      obtain ⟨q, hq, hz⟩ := hmove y
      have happ := coveredLeviBlockPowerTensor_apply B₂ n (G s) hn (D s) ε κ₂ H c m₂ hA
        (fun i => D (B₂.size i)) Nat.zero_lt_two fam y
      change fl (Φ ((coveredLeviBlockPowerTensor B₂ n (G s) hn (D s) ε κ₂ H c m₂ hA
          (fun i => D (B₂.size i)) Nat.zero_lt_two fam).obj.representation
            (coveredLeviPowerEquiv B₂ n (G s) (p₂.projection y)) z)) =
        τ.obj.representation (ι (coveredLeviPowerEquiv B₂ n (G s) (p₂.projection y)).val)
          (fl (Φ z))
      rw [happ]
      exact (congrArg fl (hz z)).trans
        (((SmoothRep.hom f).isIntertwining _ _ q (Φ z)).trans (by rw [hq]; rfl)))
  refine ⟨P, fun h0 => hw ?_⟩
  let v₂ : ∀ i, W i := Fin.cons (w a) (Fin.cons (w b) finZeroElim)
  have hv : Φ (PiTensorProduct.tprod ℂ v₂) = PiTensorProduct.tprod ℂ w :=
    FiniteTensor.pairSlotMap_tprod_of_eq w hab _ _ v₂ rfl rfl
  have h1 : (fl ∘ₗ Φ) (PiTensorProduct.tprod ℂ v₂) = 0 :=
    LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap h0)
      (PiTensorProduct.tprod ℂ v₂)
  rw [LinearMap.comp_apply, hv] at h1
  exact h1

end Langlands.KazhdanPatterson
