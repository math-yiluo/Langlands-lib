import Langlands.Stabilization.Descent.DescentOrbit

/-! # Construction and local comparison of the geometric representative -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit DescentOrbit

universe u v

namespace DescentOrbit

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {P : DescentPrimitive Γ} {M : Model P}

private theorem torus (hm : M.Laws) (L : Place M) (hl : L.Laws) : L.ev M.z * L.t ∈ L.I := by
  obtain ⟨he,_,_,hi,ht,hz,ht',hr,hg,hk⟩ := hl
  apply ht _ (L.T.mul_mem hz ht')
  have hw : L.k • L.loc M.d = L.loc M.d := by
    have h := hi _ hk
    rw [← hr, mul_smul, inv_smul_smul, mul_smul] at h
    exact MulAction.injective L.r h
  obtain ⟨_, _, _, _, _, _, hconj⟩ := hm
  have h := congrArg L.loc hconj
  rw [he, he, hg, map_inv, mul_smul, hw, mul_smul, hr] at h
  rw [mul_smul, h, smul_inv_smul]

private theorem representative (hm : M.Laws) (a : P.B) (r : P.S) (h : fixedGroup Γ P.A)
    (hg : P.g = P.j a * P.ambient.j r * h.val) :
    M.z * M.π (P.ambient.j r) = (M.π (P.j a))⁻¹ * M.z * M.π P.g * (M.π h.val)⁻¹ := by
  obtain ⟨_, _, _, central, _⟩ := hm
  have hz := Subgroup.mem_center_iff.mp central (M.π (P.j a))⁻¹
  rw [hg, map_mul, map_mul, hz]
  group

private theorem orbit (hm : M.Laws) (L : Place M) (hl : L.Laws) (a : P.B) (r : P.S)
    (h : fixedGroup Γ P.A) (hg : P.g = P.j a * P.ambient.j r * h.val) :
    L.Matches (M.z * M.π (P.ambient.j r)) := by
  have hzt := torus hm L hl
  obtain ⟨_,ha,hf,_,_,_,_,_,hg',hk⟩ := hl
  refine ⟨_, L.I.mul_mem (L.I.mul_mem (L.I.inv_mem (ha a)) hzt) hk,
    _, L.F.inv_mem (hf h), ?_⟩
  rw [representative hm a r h hg, map_mul, map_mul, map_mul, map_inv, map_inv, hg']
  group

omit [TopologicalSpace Γ] in
private theorem smul_central {G : Type u} [Group G] [MulDistribMulAction Γ G]
    {z : G} (hz : z ∈ Subgroup.center G) (σ : Γ) : σ • z ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro b
  have h := congrArg (fun x => σ • x) (Subgroup.mem_center_iff.mp hz (σ⁻¹ • b))
  simpa only [smul_mul', smul_inv_smul] using h

private theorem inner (hp : P.Points) (hm : M.Laws) (r : P.S)
    (h : ∀ σ : Γ, ∃ b ∈ P.geometric, P.u σ * (σ • P.ambient.j r) * (P.ambient.j r)⁻¹ = P.j b) :
    M.Inner (M.z * M.π (P.ambient.j r)) := by
  intro σ
  obtain ⟨b,hb,he⟩ := h σ
  obtain ⟨_, _, _, _, _, _, hx, stable⟩ := hp
  have hc : boundary Γ P.x σ ∈ P.geometric :=
    P.geometric.mul_mem hx (P.geometric.inv_mem (stable σ _ hx))
  refine ⟨_, P.geometric.mul_mem (P.geometric.inv_mem hc) hb, fun y _ => ?_⟩
  let c := M.π (P.j (boundary Γ P.x σ))
  let w := c⁻¹ * M.π (P.j b)
  let d := (σ • M.z) * M.z⁻¹
  obtain ⟨equiv, _, _, hz, _⟩ := hm
  have hd : d ∈ Subgroup.center M.G := (Subgroup.center M.G).mul_mem
    (smul_central hz σ) ((Subgroup.center M.G).inv_mem hz)
  have hw : M.π ((P.j (boundary Γ P.x σ))⁻¹ * P.u σ) * (σ • (M.z * M.π (P.ambient.j r))) *
      (M.z * M.π (P.ambient.j r))⁻¹ = w * d := by
    dsimp only [w,c,d]
    rw [← he, smul_mul', ← equiv, map_mul, map_inv, map_mul, map_mul, map_inv, mul_inv_rev]
    have hcomm := Subgroup.mem_center_iff.mp (smul_central hz σ)
      (M.π (σ • P.ambient.j r) * (M.π (P.ambient.j r))⁻¹)
    simp only [mul_assoc] at hcomm ⊢
    rw [← mul_assoc (M.π (P.ambient.j r))⁻¹ (σ • M.z),
      ← mul_assoc (M.π (σ • P.ambient.j r)) (_ * (σ • M.z)) M.z⁻¹, hcomm]
    simp only [mul_assoc]
  dsimp only
  rw [hw, map_mul P.j, map_inv P.j, map_mul, map_inv]
  change w * d * y * (w * d)⁻¹ = w * y * w⁻¹
  rw [mul_assoc w d y, ← Subgroup.mem_center_iff.mp hd y]
  group

end DescentOrbit

/-- MW VII.6.9 (14), with the geometric hypotheses stated on the actions. -/
theorem descentOrbit : DescentOrbitStatement.{u,v} := by
  intro prim Γ _ _ P M ι V hp hc hpr hm hv
  obtain ⟨a,r,h,hg,he⟩ := (prim P hp hc).2.2 hpr
  have laws := hm
  obtain ⟨equiv, geometric, hz, _, stabilizes, fixed, hconj⟩ := laws
  have hd : (M.z * M.π (P.ambient.j r))⁻¹ • M.η = M.π h.val • M.d := by
    rw [DescentOrbit.representative hm a r h hg, mul_inv_rev, mul_inv_rev, mul_inv_rev,
      inv_inv, inv_inv, mul_smul, mul_smul, mul_smul, stabilizes, ← hconj,
      inv_smul_smul]
  refine ⟨fun i => DescentOrbit.torus hm _ (hv i), a,r,h,hg,hd,
    M.geometric.mul_mem hz (geometric r), fun σ => ?_,
    DescentOrbit.inner hp hm r (fun σ => (he σ).2.2),
    fun i => DescentOrbit.orbit hm _ (hv i) a r h hg⟩
  rw [hd, smul_distrib_smul, ← equiv, show σ • h.val = h.val from h.property σ, fixed]

end Langlands.Stabilization.Descent
