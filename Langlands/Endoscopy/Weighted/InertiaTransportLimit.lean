import Langlands.Endoscopy.Weighted.InertiaDefectPower
import Langlands.Endoscopy.Weighted.RamifiedRootLattice
import Langlands.GroupScheme.IntegralModel.LocalCompactPoints
import Mathlib.Topology.Ultrafilter

/-! # Integral descent for a two-element inertia orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Filter _root_.Topology
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable GeometricLie
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
local notation "Ω" => SeparableClosure F

namespace RamifiedRootStage

/-- Add a point to the finite field without changing the inertia kernel. -/
theorem extend_point (Q : RamifiedRootStage F) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (x : Points Ω G) (hx : ∀ σ ∈ separableInertia F, σ Q.root = Q.root → σ • x = x) :
    ∃ R : RamifiedRootStage F, R.root = Q.root ∧ Q.K ≤ R.K ∧
      ∃ g : rationalPoints (baseChanged F R.K G), towerPoint Ω G g = x := by
  let H := Q.K.fixingSubgroup ⊓ MulAction.stabilizer Gal(Ω/F) x
  have ho : IsOpen (H : Set Gal(Ω/F)) :=
    Q.K.fixingSubgroup_isOpen.inter (Facet.OriginFibre.isOpen_point_stabilizer G x)
  let L := IntermediateField.fixedField H
  have he : L.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField
    (⟨H, H.isClosed_of_isOpen ho⟩ : ClosedSubgroup Gal(Ω/F))
  have : FiniteDimensional F L := (InfiniteGalois.isOpen_iff_finite L).mp (he ▸ ho)
  have hL : Q.K ≤ L := fun y hy => (IntermediateField.mem_fixedField_iff _ _).mpr fun σ h =>
    (IntermediateField.mem_fixingSubgroup_iff _ σ).mp h.1 y hy
  have hf : ∀ σ ∈ separableInertia F, σ Q.root = Q.root → σ ∈ L.fixingSubgroup := by
    rw [he]
    exact fun σ hσ hr => ⟨Q.fixed _ hσ hr, hx _ hσ hr⟩
  refine ⟨⟨L, Q.root, hL Q.mem, Q.half, Q.square, hf⟩, rfl, hL, ?_⟩
  exact exists_towerPoint_of_fixed (E := L) fun σ hσ => (show σ ∈ H from he ▸ hσ).2

/-- Inertia either fixes both translates of the point or interchanges them. -/
theorem translates (Q : RamifiedRootStage F) {x : Points Ω G}
    (hx : ∀ σ ∈ separableInertia F, σ Q.root = Q.root → σ • x = x)
    {τ : Gal(Ω/F)} (hτ : τ ∈ separableInertia F) (hn : τ Q.root ≠ Q.root)
    {σ : Gal(Ω/F)} (hσ : σ ∈ separableInertia F) :
    (σ • x = x ∧ σ • (τ • x) = τ • x) ∨ (σ • x = τ • x ∧ σ • (τ • x) = x) := by
  have ht := (Q.sign hτ).resolve_left hn
  rcases Q.sign hσ with he | he
  · refine Or.inl ⟨hx _ hσ he, ?_⟩
    rw [← mul_smul, ← inv_smul_eq_iff, ← mul_smul]
    apply hx _ (mul_mem (inv_mem hτ) (mul_mem hσ hτ))
    change τ.symm (σ (τ Q.root)) = Q.root
    rw [ht, map_neg, he, ← ht, τ.symm_apply_apply]
  · refine Or.inr ⟨?_, ?_⟩
    · rw [← inv_smul_eq_iff, ← mul_smul]
      apply hx _ (mul_mem (inv_mem hτ) hσ)
      change τ.symm (σ Q.root) = Q.root
      rw [he, ← ht, τ.symm_apply_apply]
    · rw [← mul_smul]
      apply hx _ (mul_mem hσ hτ)
      change σ (τ Q.root) = Q.root
      rw [ht, map_neg, he, neg_neg]

end RamifiedRootStage

namespace GeometricLie
attribute [local instance] GeometricLie.normed GeometricLie.pointTopology
  Facet.splitNormedField Facet.splitUltrametric Facet.splitComplete
variable (M : IntegralModel ↥𝒪[F] F G) (Q : RamifiedRootStage F)

/-- The integral subgroup at a finite ramified stage, inside the geometric group. -/
def ramifiedIntegralPoints : Subgroup (Points Ω G) :=
  (M.baseChangeValued Q.K).integralPoints.map (towerPoint Ω G)

variable [IsAffine G.X.left]

theorem ramifiedIntegralPoints_le : ramifiedIntegralPoints M Q ≤ modelPoints M := by
  rintro _ ⟨x, hx, rfl⟩
  exact (towerPoint_ramified_integral_iff M Q x).mpr hx

private theorem continuous_val {E : Type u} [Field E] [Algebra F E] [FiniteDimensional F E]
    (j : E →ₐ[F] Ω) :
    letI := LocalField.FiniteExtension.normedField F E
    Continuous j := by
  let := LocalField.FiniteExtension.normedField F E
  have hi : Isometry j := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    change spectralNorm F Ω (j (x - y)) = spectralNorm F E (x - y)
    rw [spectralNorm, minpoly.algHom_eq j j.injective, ← spectralNorm]
  exact hi.continuous

theorem continuous_geometric_smul (σ : Gal(Ω/F)) :
    Continuous (fun x : Points Ω G => σ • x) := by
  have hc : Continuous σ := by
    apply Isometry.continuous
    apply Isometry.of_dist_eq
    intro b c
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (spectralNorm_eq_of_equiv σ (b-c)).symm
  exact G.continuous_affinePointMap (CommAlgCat.ofHom σ.toAlgHom) hc

theorem isCompact_ramifiedIntegralPoints :
    IsCompact (ramifiedIntegralPoints M Q : Set (Points Ω G)) := by
  let : IsAffine (baseChanged F Q.K G).X.left := by
    change IsAffine (Limits.pullback G.X.hom (baseMap F Q.K))
    infer_instance
  let : TopologicalSpace (rationalPoints (baseChanged F Q.K G)) :=
    rationalPointTopology Q.K (baseChanged F Q.K G).X
  let : TopologicalSpace (Points Q.K G) := G.affinePointsTopologicalSpace _
  have hc : Continuous (towerPoint (E := Q.K) Ω G) := by
    have h := G.continuous_affinePointMap (CommAlgCat.ofHom Q.K.val) (continuous_val Q.K.val)
    have he := h.comp (isHomeomorph_baseChangeCoeffEquiv F Q.K G).continuous
    exact he.congr (fun g => (towerPoint_val Q.K g).symm)
  have hi := (M.baseChangeValued Q.K).isCompact_integralPoints_localField
  have ht := hi.image hc
  exact ht

private theorem correction_limit {p : ℕ} (hp : Odd p) {d : Points Ω G}
    (hd : PowerDecay p d) (hQ : d ∈ ramifiedIntegralPoints M Q)
    (H : Subgroup (Points Ω G)) (hc : IsClosed (H : Set (Points Ω G))) (hh : d ∈ H) :
    ∃ c ∈ modelPoints M, c ∈ H ∧ c ^ 2 = d⁻¹ ∧
      ∀ σ : Gal(Ω/F), (σ • d = d → σ • c = c) ∧ (σ • d = d⁻¹ → σ • c = c⁻¹) := by
  let : IsTopologicalGroup (Points Ω G) := G.affinePointsIsTopologicalGroup _
  let : T2Space (Points Ω G) := G.affinePointsT2Space _
  choose m hm using (fun n : ℕ => show ∃ m : ℕ, p ^ n = 2 * m + 1 from hp.pow)
  let u := fun n : ℕ => d ^ (m n)
  have hu : ∀ n, u n ∈ ramifiedIntegralPoints M Q := fun _ => Subgroup.pow_mem _ hQ _
  obtain ⟨c, hck, hcl⟩ := (isCompact_ramifiedIntegralPoints M Q).exists_mapClusterPt_of_frequently
    (l := atTop) (f := u) (Eventually.of_forall hu).frequently
  obtain ⟨U, hU, ht⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  refine ⟨c, ramifiedIntegralPoints_le M Q hck,
    hc.mem_of_tendsto ht (Eventually.of_forall fun _ => H.pow_mem hh _), ?_, ?_⟩
  · have h := ((show Tendsto (fun n : ℕ => d ^ (p ^ n)) atTop (𝓝 1) from hd).mono_left hU).mul_const d⁻¹
    rw [one_mul] at h
    apply tendsto_nhds_unique (ht.pow 2)
    apply h.congr
    intro n
    change d ^ (p ^ n) * d⁻¹ = (d ^ m n) ^ 2
    rw [hm n, pow_succ, mul_inv_cancel_right, mul_comm 2, pow_mul]
  · intro σ
    have ht' := ((continuous_geometric_smul (G := G) σ).tendsto c).comp ht
    constructor
    · intro he
      apply tendsto_nhds_unique ht'
      apply ht.congr
      intro n
      change d ^ m n = σ • (d ^ m n)
      rw [smul_pow', he]
    · intro he
      apply tendsto_nhds_unique ht'
      apply ht.inv.congr
      intro n
      change (d ^ m n)⁻¹ = σ • (d ^ m n)
      rw [smul_pow', he, inv_pow]

/-- Correct an integral point in a closed left coset by an integral element
of the subgroup, so that the resulting point is fixed by inertia. -/
theorem exists_fixed_mul [LocallyOfFiniteType G.X.hom] (p : ℕ) [CharP F p] (hp : Odd p)
    {x : Points Ω G} (hi : x ∈ modelPoints M)
    (hx : ∀ σ ∈ separableInertia F, σ Q.root = Q.root → σ • x = x)
    (H : Subgroup (Points Ω G)) (hc : IsClosed (H : Set (Points Ω G)))
    (hh : ∀ τ ∈ separableInertia F, x * (τ • x)⁻¹ ∈ H) :
    ∃ c ∈ modelPoints M, c ∈ H ∧ ∀ σ ∈ separableInertia F, σ • (c * x) = c * x := by
  obtain ⟨τ, hτ, hn⟩ := Q.moved
  let d := x * (τ • x)⁻¹
  have hs : ∀ σ ∈ separableInertia F, σ Q.root = Q.root → σ • d = d := by
    intro σ hσ he
    have he' := (Q.translates hx hτ hn hσ).elim (fun h => h.2)
      (fun h => h.2.trans ((hx _ hσ he).symm.trans h.1))
    unfold d
    rw [smul_mul', smul_inv', hx _ hσ he, he']
  obtain ⟨R, _, _, g, hg⟩ := Q.extend_point d hs
  have hd : d ∈ ramifiedIntegralPoints M R := by
    refine ⟨g, (towerPoint_ramified_integral_iff M R g).mp ?_, hg⟩
    rw [hg]
    exact mul_mem hi (inv_mem (smul_mem_modelPoints M hi τ))
  obtain ⟨c, hci, hch, h2, ha⟩ := correction_limit M R hp
    (powerDecay_inertia_defect M p τ hτ hi) hd H hc (hh _ hτ)
  refine ⟨c, hci, hch, fun σ hσ => ?_⟩
  rw [smul_mul']
  rcases Q.translates hx hτ hn hσ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have he : σ • d = d := by simp only [d, smul_mul', smul_inv', h₁, h₂]
    rw [(ha σ).1 he, h₁]
  · have he : σ • d = d⁻¹ := by
      unfold d
      rw [smul_mul', smul_inv', h₁, h₂, mul_inv_rev, inv_inv]
    rw [(ha σ).2 he, h₁, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← pow_two, h2]
    simp only [mul_inv_rev, inv_inv, inv_mul_cancel_right]

end GeometricLie
end Langlands.Endoscopy.Weighted
