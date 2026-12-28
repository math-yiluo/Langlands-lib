import Langlands.Endoscopy.Weighted.ToralCommutatorLift
import Langlands.Endoscopy.Rigid.InnerTwistClassificationIff

/-! # Commutator descent for points rational up to the centre -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.TorusAbelianization
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Principal GeometricLie
open LeviCoverIndexProof Rigid
open scoped _root_.CategoryTheory.MonObj

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Group
variable {H : Type*} [Group H]

private theorem commutator_iff {x y u v : H} (hv : y⁻¹ * v ∈ Subgroup.center H) :
    u * v * u⁻¹ * v⁻¹ = x * y * x⁻¹ * y⁻¹ ↔ Commute (x⁻¹ * u) y := by
  have he : u * v * u⁻¹ * v⁻¹ = u * y * u⁻¹ * y⁻¹ := by
    calc
      _ = u * y * (y⁻¹ * v) * u⁻¹ * v⁻¹ := by group
      _ = _ := by rw [mul_assoc (u * y), ← Subgroup.mem_center_iff.mp hv]; group
  rw [he, mul_right_cancel_iff]
  constructor
  · intro h
    change x⁻¹ * u * y = y * (x⁻¹ * u)
    calc
      _ = x⁻¹ * (u * y * u⁻¹) * u := by group
      _ = _ := by rw [h]; group
  · intro h
    calc
      _ = x * (x⁻¹ * u * y) * u⁻¹ := by group
      _ = _ := by rw [h.eq]; group

private theorem center_difference {t b : H} (ht : t ∈ Subgroup.center H) :
    (t * b)⁻¹ * b ∈ Subgroup.center H := by
  rw [mul_inv_rev, mul_assoc, ← Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ ht),
    inv_mul_cancel_left]
  exact Subgroup.inv_mem _ ht

end Group

variable {F : Type} [Field F] (K : Type) [Field K] [Algebra F K] [IsAlgClosed K]
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)

local notation "Γ" => K ≃ₐ[F] K

private theorem geometric_center (hG : IsConnectedReductive G) (x : Points K G)
    (hx : x ∈ Subgroup.center (Points K G)) : x ∈ (center G).carrier (pointTest F K) := by
  have := hG.smooth
  have := hG.isAffineHom
  let e : LocalGroupIso G G (pointTest F K) := ⟨fun _ => MulEquiv.refl _, fun _ _ _ => rfl⟩
  have he : localConjComposite e e x = e := by
    apply localGroupIso_eq_of_isoPoints
    intro u
    change (𝟙 _ ≫ x) * u * (𝟙 _ ≫ x)⁻¹ = u
    rw [Category.id_comp, ← Subgroup.mem_center_iff.mp hx, mul_inv_cancel_right]
  intro T b g
  have h := congrArg (fun f : LocalGroupIso G G (pointTest F K) => f.toFun b g) he
  change (b ≫ x) * g * (b ≫ x)⁻¹ = g at h
  exact mul_inv_eq_iff_eq_mul.mp h

private theorem commute_over_conjugate (k : Points K G) {x y : Points K a.cover}
    (hx : MulAut.conj k (projection K a x) ∈ (ambient K a).torus.range)
    (hy : MulAut.conj k (projection K a y) ∈ (ambient K a).torus.range) : Commute x y := by
  obtain ⟨l, z, hz, hl⟩ := a.isCover.exists_central_mul_lift (K := K) k
  have he (w : Points K a.cover) : MulAut.conj k (projection K a w) =
      projection K a (MulAut.conj l w) := by
    change k = z * projection K a l at hl
    rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, hl, mul_inv_rev,
      mul_assoc z, mul_assoc z, ← mul_assoc (projection K a l * _),
      (commute_of_mem_center hz _).eq, inv_mul_cancel_right]
  rw [he] at hx hy
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  obtain ⟨u₀, hu₀⟩ := (ambient K a).preimage _ _ hu.symm
  obtain ⟨v₀, hv₀⟩ := (ambient K a).preimage _ _ hv.symm
  have h : Commute (MulAut.conj l x) (MulAut.conj l y) := by
    rw [← hu₀, ← hv₀]
    exact (Commute.all u₀ v₀).map _
  exact (MulAut.conj l).injective (by rw [map_mul, map_mul, h.eq])

/-- A fixed commutator lifts if the second argument is rational up to the
centre and its centralizer is contained in a geometric conjugate of the torus. -/
theorem exists_stable_commutator (g b k : Points K G)
    (hr : ∀ w, Commute w b → MulAut.conj k w ∈ (ambient K a).torus.range)
    (hc : ∀ σ : Γ, b⁻¹ * σ • b ∈ Subgroup.center (Points K G))
    (hf : ∀ σ : Γ, σ • (g * b * g⁻¹ * b⁻¹) = g * b * g⁻¹ * b⁻¹) :
    ∃ h : Points K a.cover, (∀ σ : Γ, σ • h = h) ∧
      projection K a h = g * b * g⁻¹ * b⁻¹ := by
  obtain ⟨x, z, hz, hx⟩ := a.isCover.exists_central_mul_lift (K := K) g
  obtain ⟨y, t, ht, hy⟩ := a.isCover.exists_central_mul_lift (K := K) b
  change g = z * projection K a x at hx
  change b = t * projection K a y at hy
  have htz : t ∈ Subgroup.center (Points K G) :=
    Subgroup.mem_center_iff.mpr fun u => (commute_of_mem_center ht u).symm.eq
  have hz' : z ∈ Subgroup.center (Points K G) :=
    Subgroup.mem_center_iff.mpr fun u => (commute_of_mem_center hz u).symm.eq
  have he (σ : Γ) (u : Points K a.cover) : projection K a (σ • u) = σ • projection K a u :=
    (conjugate_comp _ σ u).symm
  have hp : projection K a (x * y * x⁻¹ * y⁻¹) = g * b * g⁻¹ * b⁻¹ := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hx, hy]
    apply (commutator_iff (center_difference htz)).mpr
    exact (Subgroup.mem_center_iff.mp (center_difference hz') _).symm
  refine ⟨_, ?_, hp⟩
  intro σ
  have hcy : projection K a (y⁻¹ * σ • y) ∈ Subgroup.center (Points K G) := by
    have h := hc σ
    rw [hy, smul_mul', mul_inv_rev, mul_assoc, ← mul_assoc t⁻¹] at h
    have hσ : σ • t ∈ Subgroup.center (Points K G) :=
      Subgroup.mem_center_iff.mpr fun u => (commute_of_mem_center ((center G).comp_mem _ ht) u).symm.eq
    have hd := Subgroup.mul_mem _ (Subgroup.inv_mem _ htz) hσ
    rw [← mul_assoc, Subgroup.mem_center_iff.mp hd, mul_assoc] at h
    rw [map_mul, map_inv, he]
    exact (Subgroup.mul_mem_cancel_left _ hd).mp h
  have hxy : Commute ((projection K a x)⁻¹ * projection K a (σ • x)) (projection K a y) := by
    rw [map_mul, map_inv] at hcy
    apply (commutator_iff hcy).mp
    have h : σ • projection K a (x * y * x⁻¹ * y⁻¹) = projection K a (x * y * x⁻¹ * y⁻¹) := by
      rw [hp, hf]
    simpa only [map_mul, map_inv, smul_mul', smul_inv', he] using h
  rw [smul_mul', smul_mul', smul_mul', smul_inv', smul_inv']
  apply (commutator_iff (central_of_projection K a _
    (geometric_center K a.isCover.isConnectedReductive _ hcy))).mpr
  apply commute_over_conjugate K a k
  · apply hr
    rw [hy, map_mul, map_inv]
    exact (show Commute _ t from Subgroup.mem_center_iff.mp htz _).mul_right hxy
  · apply hr
    rw [hy]
    exact (show Commute _ t from Subgroup.mem_center_iff.mp htz _).mul_right (Commute.refl _)

/-- A lift in the given derived cover, fixed under the entire Galois action. -/
def stableCommutatorLift (g b k : Points K G)
    (hr : ∀ w, Commute w b → MulAut.conj k w ∈ (ambient K a).torus.range)
    (hc : ∀ σ : Γ, b⁻¹ * σ • b ∈ Subgroup.center (Points K G))
    (hf : ∀ σ : Γ, σ • (g * b * g⁻¹ * b⁻¹) = g * b * g⁻¹ * b⁻¹) :
    {h : Points K a.cover // (∀ σ : Γ, σ • h = h) ∧
      projection K a h = g * b * g⁻¹ * b⁻¹} :=
  Classical.indefiniteDescription _ (exists_stable_commutator K a g b k hr hc hf)

end Langlands.Endoscopy.Weighted.TorusAbelianization
