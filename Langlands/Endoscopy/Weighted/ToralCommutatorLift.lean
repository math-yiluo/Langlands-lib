import Langlands.Endoscopy.Weighted.AmbientTorusCharacter

/-! # Lifting a commutator with a rational torus element -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.TorusAbelianization
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Principal GeometricLie
open LeviCoverIndexProof
open scoped _root_.CategoryTheory.MonObj

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private theorem commutator_cancel {H : Type*} [Group H] {x y z t : H}
    (hz : ∀ u, Commute z u) (ht : ∀ u, Commute t u) :
    z * x * (t * y) * (z * x)⁻¹ * (t * y)⁻¹ = x * y * x⁻¹ * y⁻¹ := by
  have h (a b c : H) (hc : ∀ u, Commute c u) : c * a * b * (c * a)⁻¹ = a * b * a⁻¹ := by
    rw [(hc a).eq, mul_assoc a c b, (hc b).eq]
    group
  rw [h _ _ _ hz, mul_inv_rev, ← mul_assoc x t, ← (ht x).eq, ← mul_assoc,
    mul_assoc t, mul_assoc t, mul_assoc t, (ht _).eq, mul_inv_cancel_right]

private theorem fixed_commutator {H : Type*} [Group H] {x y x' y' : H}
    (hx : Commute (x⁻¹ * x') y) (hy : ∀ u, Commute (y⁻¹ * y') u) :
    x' * y' * x'⁻¹ * y'⁻¹ = x * y * x⁻¹ * y⁻¹ := by
  have h : x' * y * x'⁻¹ = x * y * x⁻¹ := by
    calc
      _ = x * (x⁻¹ * x' * y) * x'⁻¹ := by group
      _ = _ := by rw [hx.eq]; group
  calc
    _ = x' * y * (y⁻¹ * y') * x'⁻¹ * y'⁻¹ := by group
    _ = _ := by rw [mul_assoc (x' * y), (hy _).eq, ← mul_assoc, h]; group

variable {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)

local notation "Γ" => K ≃ₐ[F] K

private theorem center_le_torus {z : Points K G} (hz : z ∈ (center G).carrier _) :
    z ∈ (ambient K a).torus.range := by
  have hm : z ∈ (SubgroupFunctor.range a.inclusion).carrier _ := by
    rw [← maximalTorusCentralizer F G a.isCover.isConnectedReductive a.torus a.inclusion a.isMaximal]
    exact center_le_torusCentralizer a.inclusion _ hz
  exact SubgroupFunctor.mem_range.mp hm

private theorem commute_of_toral {u v : Points K a.cover}
    (hu : projection K a u ∈ (ambient K a).torus.range)
    (hv : projection K a v ∈ (ambient K a).torus.range) : Commute u v := by
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hv
  obtain ⟨u₀, rfl⟩ := (ambient K a).preimage _ _ hx.symm
  obtain ⟨v₀, rfl⟩ := (ambient K a).preimage _ _ hy.symm
  exact (Commute.all u₀ v₀).map _

variable [IsAlgClosed K]

/-- A rational torus element and a geometric transporter whose Galois
cocycle lies in this torus give a commutator with a fixed lift. -/
theorem exists_commutator_lift (g b : Points K G)
    (hg : ∀ σ : Γ, g⁻¹ * σ • g ∈ (ambient K a).torus.range)
    (hb : b ∈ (ambient K a).torus.range) (hf : ∀ σ : Γ, σ • b = b) :
    ∃ h : Points K a.cover, (∀ σ : Γ, σ • h = h) ∧
      g * b * g⁻¹ * b⁻¹ = projection K a h := by
  obtain ⟨x, z, hz, hx⟩ := a.isCover.exists_central_mul_lift (K := K) g
  obtain ⟨y, t, ht, hy⟩ := a.isCover.exists_central_mul_lift (K := K) b
  change g = z * projection K a x at hx
  change b = t * projection K a y at hy
  have hx' : projection K a x = z⁻¹ * g := (inv_mul_eq_iff_eq_mul.mpr hx).symm
  have hy' : projection K a y = t⁻¹ * b := (inv_mul_eq_iff_eq_mul.mpr hy).symm
  have he (σ : Γ) (u : Points K a.cover) : projection K a (σ • u) = σ • projection K a u :=
    (conjugate_comp _ σ u).symm
  refine ⟨x * y * x⁻¹ * y⁻¹, ?_, ?_⟩
  · intro σ
    simp only [smul_mul', smul_inv']
    apply fixed_commutator
    · apply commute_of_toral K a
      · have hu : z * (σ • z)⁻¹ ∈ (center G).carrier _ :=
          Subgroup.mul_mem _ hz (Subgroup.inv_mem _ ((center G).comp_mem _ hz))
        rw [map_mul, map_inv, he, hx', smul_mul', smul_inv', mul_inv_rev, inv_inv,
          mul_assoc, ← mul_assoc z, ← mul_assoc, ← (commute_of_mem_center hu g⁻¹).eq,
          mul_assoc]
        exact Subgroup.mul_mem _ (center_le_torus K a hu) (hg σ)
      · rw [hy']
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (center_le_torus K a ht)) hb
    · have hc : y⁻¹ * σ • y ∈ Subgroup.center (Points K a.cover) := by
        apply central_of_projection K a
        rw [map_mul, map_inv, he, hy', smul_mul', smul_inv', hf,
          mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc t]
        have hu : t * (σ • t)⁻¹ ∈ (center G).carrier _ :=
          Subgroup.mul_mem _ ht (Subgroup.inv_mem _ ((center G).comp_mem _ ht))
        rw [(commute_of_mem_center hu b).eq, inv_mul_cancel_left]
        exact hu
      exact fun u => (Subgroup.mem_center_iff.mp hc u).symm
  · rw [hx, hy, map_mul, map_mul, map_mul, map_inv, map_inv]
    exact commutator_cancel (commute_of_mem_center hz) (commute_of_mem_center ht)

/-- The lift of a commutator in the simply connected cover of the group
containing the torus. -/
def toralCommutatorLift (g b : Points K G)
    (hg : ∀ σ : Γ, g⁻¹ * σ • g ∈ (ambient K a).torus.range)
    (hb : b ∈ (ambient K a).torus.range) (hf : ∀ σ : Γ, σ • b = b) :
    {h : Points K a.cover // (∀ σ : Γ, σ • h = h) ∧
      g * b * g⁻¹ * b⁻¹ = projection K a h} :=
  ⟨_, (exists_commutator_lift K a g b hg hb hf).choose_spec⟩

variable {W B N : Type*} [Group W] [CommGroup B] [CommGroup N] {D : TorusComplex W B N}
  {P : TorusComplex.Pairing (ambientComplex K a) D} {y : (W → B) × N}
  {χ : rationalPoints G →* ℂˣ}

/-- The change of a rational exponential by a toral commutator does not
change its character value, even with a common residual factor on the right. -/
theorem character_eq_of_toral_commutator (hχ : (ambient K a).HasParameter χ P y)
    (g b : Points K G)
    (hg : ∀ σ : Γ, g⁻¹ * σ • g ∈ (ambient K a).torus.range)
    (hb : b ∈ (ambient K a).torus.range) (hf : ∀ σ : Γ, σ • b = b)
    (u v : rationalPoints G) (t : Points K G)
    (hu : (ambient K a).rat u = g * b * g⁻¹ * t) (hv : (ambient K a).rat v = b * t) :
    χ u = χ v := by
  let l := toralCommutatorLift K a g b hg hb hf
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul]
  apply (ambient K a).trivial_on_sc hχ (IsLocallyConstant.const 1) l.property.1
  rw [map_mul, map_inv, hu, hv, ← l.property.2]
  group

end Langlands.Endoscopy.Weighted.TorusAbelianization
