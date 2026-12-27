import Langlands.Endoscopy.Weighted.OrthogonalTorusBlock

/-! # Reflection on the simply connected torus -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.AbsoluteTorus
open Principal Multiplicative
open scoped Classical

variable {J X Y K : Type} [AddCommGroup X] [AddCommGroup Y] [CommGroup K]
  {Λ M N : Type*} [Group Λ] [CommGroup M] [CommGroup N] {Z : TorusComplex Λ M N}
  {Q : RootDatum J X Y} {U : AbsoluteTorus Q Z K}

/-- Projection of the simply connected torus to the adjoint torus,
with the pairing on coroot generators. -/
structure Cover (U : AbsoluteTorus Q Z K) where
  π : M →* N
  cartan : ∀ j k t, U.root j (π (U.coroot k t)) = t ^ Q.pairing j k
  generate : ∀ u, ∃ (s : Finset J) (t : J → K), u = ∏ j ∈ s, U.coroot j (t j)

namespace Cover
variable (p : U.Cover)

include p in
theorem ext {V : Type*} [CommGroup V] {f g : M →* V}
    (hc : ∀ j t, f (U.coroot j t) = g (U.coroot j t)) : f = g := by
  apply MonoidHom.ext
  intro u
  obtain ⟨s,t,rfl⟩ := p.generate u
  rw [map_prod,map_prod]
  exact Finset.prod_congr rfl fun j _ => hc j _

theorem diff (j : J) (u : M) : U.root j (Z.d u) = U.root j (p.π u) / U.root (U.τ j) (p.π u) := by
  have he : (U.root j).comp Z.d = (U.root j).comp p.π / (U.root (U.τ j)).comp p.π := by
    apply p.ext
    intro k t
    simp only [MonoidHom.div_apply,MonoidHom.comp_apply,p.cartan]
    exact U.diff j k t
  exact DFunLike.congr_fun he u

variable {h : Λ} {f : X ≃ₗ[ℤ] X} {g : Y ≃ₗ[ℤ] Y} (ha : U.Acts h f g)
  {s : Finset J} (hg : ∀ y, g y = y - ∑ j ∈ s, (Q.root' j y) • Q.coroot j)

include ha hg in
private theorem on_coroot (k : J) (t : K) : Z.act₀ h (U.coroot k t) =
    U.coroot k t / U.coroots s (U.roots s (p.π (U.coroot k t))) := by
  let y := Q.flip.rootSpanMem ℤ k
  let z := y - ∑ j ∈ s, Q.pairing j k • Q.flip.rootSpanMem ℤ j
  have he : g y.val = z.val := by
    rw [hg]
    simp only [z,Submodule.coe_sub,Submodule.coe_sum,Submodule.coe_smul]
    rfl
  change Z.act₀ h (U.eval y t) = _
  rw [ha.co _ _ he]
  change ((U.co t).toAdd z).toMul = U.coroot k t / ∏ j : s, U.coroot j.val (U.root j.val (p.π (U.coroot k t)))
  unfold z
  rw [map_sub,toMul_sub,map_sum,toMul_sum]
  refine congrArg (U.coroot k t / ·) ?_
  rw [← Finset.prod_attach]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_zsmul,toMul_zsmul,p.cartan,map_zpow]
  rfl

include ha hg in
/-- The entire reflection in degree zero, including its effect above
the kernel of the projection to the adjoint torus. -/
theorem reflect (u : M) : Z.act₀ h u = u / U.coroots s (U.roots s (p.π u)) := by
  have he : (Z.act₀ h).toMonoidHom = MonoidHom.id M /
      (U.coroots s).comp ((U.roots s).comp p.π) :=
    p.ext (p.on_coroot ha hg)
  exact DFunLike.congr_fun he u

include ha hg in
theorem fixed (u : M) (hu : U.roots s (p.π u) = 1) : Z.act₀ h u = u := by
  rw [p.reflect ha hg,hu,map_one,div_one]

theorem roots_product {O : Type} [Fintype O] (k : O → J) (j : J) (t : O → K) :
    U.root j (p.π (∏ o, U.coroot (k o) (t o))) = ∏ o, t o ^ Q.pairing j (k o) := by
  simp only [map_prod,p.cartan]

end Cover

variable {h : Λ} {f : X ≃ₗ[ℤ] X} {g : Y ≃ₗ[ℤ] Y} (ha : U.Acts h f g)
include ha

theorem Acts.coroot_inv {a b : J} (he : g (Q.coroot a) = -Q.coroot b) (t : K) :
    Z.act₀ h (U.coroot a t) = (U.coroot b t)⁻¹ := by
  unfold coroot
  rw [ha.co _ (-Q.flip.rootSpanMem ℤ b) he,U.eval_neg]

theorem Acts.root_inv {a b : J} (he : f (Q.root a) = -Q.root b) (v : N) :
    U.root a (Z.act₁ h v) = (U.root b v)⁻¹ := by
  change U.ad (Z.act₁ h v) (ofAdd (Q.rootSpanMem ℤ a)) = _
  rw [ha.ad _ (-Q.rootSpanMem ℤ b) he,ofAdd_neg,map_inv]
  rfl

end Langlands.Endoscopy.Weighted.WeylCup.AbsoluteTorus
