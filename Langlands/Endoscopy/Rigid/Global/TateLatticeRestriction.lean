import Langlands.Endoscopy.Rigid.Global.TateLatticeForms
import Langlands.Endoscopy.Rigid.Global.TateLatticeInduction

/-! # Applying lattice duality to a restricted two-cocycle -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.TateLattice

open _root_.CategoryTheory Limits Tate groupCohomology

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G D H X J : Type u} [Group G] [Group D] [Group H] [Fintype H]
  [AddCommGroup X] [DistribMulAction G X] [AddCommGroup J] [DistribMulAction G J]
  (δ : D →* G) (P : J →+ J) (z : G → G → X →+ J)

/-- An invariant integral weight and a local cochain realizing a projected cocycle. -/
def Expression (k : D → D → J) : Prop :=
  ∃ (l : X →+ ℤ) (b : D → X →+ J), (∀ d x, l ((δ d)⁻¹ • x) = l x) ∧
    ∀ d e x, P (z (δ d) (δ e) x) = l x • k d e +
      (δ d • b e ((δ d)⁻¹ • x) - b (d*e) x + b d x)

/-- Apply the local cup theorem after identifying the decomposition group and
projecting the coefficients. The returning map may include a retraction. -/
theorem resolve [Module.Free ℤ X] [Module.Finite ℤ X] (hz : Cocycle z) (k : D → D → J)
    (e : D ≃* H) (M : Rep.{u} IntegralScalar.{u} H) (c : cocycles₂ M)
    (hc : IsTateClass M (H2π M c)) (p : J →+ M) (j : M →+ J)
    (hp : ∀ d a, p (δ d • a) = M.ρ (e d) (p a))
    (hj : ∀ d a, j (M.ρ (e d) a) = δ d • j a)
    (hjp : ∀ d f x, j (p (z (δ d) (δ f) x)) = P (z (δ d) (δ f) x))
    (hk : ∃ u : H → J, ∀ d f, j (c (e d,e f)) = k d f +
      (δ d • u (e f) - u (e (d*f)) + u (e d))) : Expression δ P z k := by
  let τ := δ.comp e.symm.toMonoidHom
  have hτ (d) : τ (e d) = δ d := by simp [τ]
  let := DistribMulAction.compHom X τ
  let Z (g h : H) := p.comp (z (τ g) (τ h))
  have hZ (g h t : H) (x : X) : M.ρ g (Z h t (g⁻¹ • x)) + Z g (h*t) x =
      Z (g*h) t x + Z g h x := by
    have h := congrArg p (hz (τ g) (τ h) (τ t) x)
    rw [map_add, map_add, ← map_mul, ← map_mul, ← map_inv] at h
    have hp' (a) : p (τ g • a) = M.ρ g (p a) := by
      simpa only [e.apply_symm_apply] using! hp (e.symm g) a
    rw [hp'] at h
    exact h
  obtain ⟨l,b,hl,hb⟩ := forms M c hc Z hZ
  have ht (g : H) (x : X) : g⁻¹ • x = (τ g)⁻¹ • x := by
    change τ g⁻¹ • x = _
    rw [map_inv]
  have hl' (d : D) (x : X) : l ((δ d)⁻¹ • x) = l x := by
    simpa only [ht, hτ] using hl (e d) x
  obtain ⟨u,hu⟩ := hk
  refine ⟨l, fun d => j.comp (b (e d)) + times l (u (e d)), hl', ?_⟩
  intro d f x
  have h := congrArg j (hb (e d) (e f) x)
  simp only [Z, AddMonoidHom.comp_apply, ht, hτ, hjp, map_add, map_zsmul, map_sub, hj,
    hu, ← map_mul e, smul_add, smul_sub] at h
  rw [h]
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, times_apply, smul_add,
    hl', smul_comm (δ d) (l x)]
  abel

omit [Fintype H] in
/-- A morphism to coefficients with vanishing second cohomology sends any
factor set to a differential. -/
theorem retract_boundary {M U : Rep.{u} IntegralScalar.{u} H} (r : M ⟶ U)
    (h : IsZero (groupCohomology U 2)) (c : cocycles₂ M) :
    ∃ u : H → U, ∀ g t, r.hom (c (g,t)) = U.ρ g (u t) - u (g*t) + u g := by
  let d := mapCocycles₂ (MonoidHom.id H) r c
  have hd : H2π U d = 0 := (ModuleCat.isZero_iff_subsingleton.mp h).elim _ _
  obtain ⟨u,hu⟩ := (H2π_eq_zero_iff d).mp hd
  exact ⟨u,fun g t => (congrFun hu (g,t)).symm⟩

end Langlands.Endoscopy.Rigid.Global.TateLattice
