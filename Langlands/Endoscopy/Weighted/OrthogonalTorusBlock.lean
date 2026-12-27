import Langlands.Endoscopy.Weighted.DiagramWallReflection

/-! # A reflection block in absolute torus coordinates -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal Multiplicative
open scoped Classical

variable {J X Y K : Type} [AddCommGroup X] [AddCommGroup Y] [CommGroup K]
  {Λ M N : Type*} [Group Λ] [CommGroup M] [CommGroup N] {Z : TorusComplex Λ M N}
  {Q : RootDatum J X Y}

/-- Cocharacters in degree zero, adjoint coordinates in degree one,
and the differential on the coroot torus. The permutation is written
in the pullback direction on characters. -/
structure AbsoluteTorus (Q : RootDatum J X Y) (Z : TorusComplex Λ M N) (K : Type) [CommGroup K] where
  co : K →* Multiplicative (Q.flip.rootSpan ℤ →+ Additive M)
  ad : N ≃* (Multiplicative (Q.rootSpan ℤ) →* K)
  τ : Equiv.Perm J
  diff : ∀ j k t, ad (Z.d (((co t).toAdd (Q.flip.rootSpanMem ℤ k)).toMul))
    (ofAdd (Q.rootSpanMem ℤ j)) = t ^ Q.pairing j k / t ^ Q.pairing (τ j) k

namespace AbsoluteTorus
variable (A : AbsoluteTorus Q Z K) {h : Λ}

def eval (y : Q.flip.rootSpan ℤ) : K →* M where
  toFun t := ((A.co t).toAdd y).toMul
  map_one' := by rw [map_one]; rfl
  map_mul' t u := by rw [map_mul]; rfl

theorem eval_add (y z : Q.flip.rootSpan ℤ) (t : K) : A.eval (y + z) t = A.eval y t * A.eval z t := by
  change ((A.co t).toAdd (y + z)).toMul = _
  rw [map_add]; rfl

theorem eval_neg (y : Q.flip.rootSpan ℤ) (t : K) : A.eval (-y) t = (A.eval y t)⁻¹ := by
  change ((A.co t).toAdd (-y)).toMul = _
  rw [map_neg]; rfl

def root (j : J) : N →* K := (MonoidHom.eval (ofAdd (Q.rootSpanMem ℤ j))).comp A.ad.toMonoidHom

def coroot (j : J) : K →* M := A.eval (Q.flip.rootSpanMem ℤ j)

/-- Action of a scalar-trivial element on the cocharacter lattice and
by pullback on the character lattice. -/
structure Acts (h : Λ) (p : X ≃ₗ[ℤ] X) (q : Y ≃ₗ[ℤ] Y) : Prop where
  co : ∀ y z : Q.flip.rootSpan ℤ, q y.val = z.val → ∀ t, Z.act₀ h (A.eval y t) = A.eval z t
  ad : ∀ x z : Q.rootSpan ℤ, p x.val = z.val → ∀ v, A.ad (Z.act₁ h v) (ofAdd x) = A.ad v (ofAdd z)

variable (s : Finset J)

def roots : N →* (s → K) := MonoidHom.pi fun j => A.root j.val

def coroots : (s → K) →* M :=
  MonoidHom.mk' (fun t => ∏ j : s, A.coroot j.val (t j)) (by
    intro t u
    simp only [Pi.mul_apply,map_mul,Finset.prod_mul_distrib])

theorem constant (t : K) : A.coroots s (fun _ => t) = A.eval (∑ j ∈ s, Q.flip.rootSpanMem ℤ j) t := by
  change (∏ j : s, ((A.co t).toAdd (Q.flip.rootSpanMem ℤ j.val)).toMul) =
    ((A.co t).toAdd (∑ j ∈ s, Q.flip.rootSpanMem ℤ j)).toMul
  rw [map_sum, toMul_sum]
  exact Finset.prod_attach s (fun j => ((A.co t).toAdd (Q.flip.rootSpanMem ℤ j)).toMul)

def permute (σ : Equiv.Perm s) : MulAut (s → K) where
  toFun f j := f (σ j)
  invFun f j := f (σ.symm j)
  left_inv f := funext fun j => congrArg f (σ.apply_symm_apply j)
  right_inv f := funext fun j => congrArg f (σ.symm_apply_apply j)
  map_mul' _ _ := rfl

variable {s} (ho : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Q.pairing j k = 0)
  {p : X ≃ₗ[ℤ] X} {q : Y ≃ₗ[ℤ] Y} (ha : A.Acts h p q)
  (hp : ∀ x, p x = x - ∑ j ∈ s, (Q.coroot' j x) • Q.root j)
  (hq : ∀ j ∈ s, q (Q.coroot j) = -Q.coroot j)
  (σ : Equiv.Perm s) (hσ : ∀ j, (σ j).val = A.τ j.val)

include ho in
private theorem product (t : s → K) (j : s) : (∏ k : s, t k ^ Q.pairing j.val k.val) = t j ^ 2 := by
  rw [Finset.prod_eq_single j]
  · rw [Q.pairing_same]; norm_num
  · intro k _ hn
    rw [ho _ j.property _ k.property (fun e => hn (Subtype.ext e.symm)),zpow_zero]
  · simp

include ho hσ in
theorem differential (t : s → K) : A.roots s (Z.d (A.coroots s t)) = (t / permute s σ t) ^ 2 := by
  ext j
  change A.ad (Z.d (∏ k : s, A.coroot k.val (t k))) (ofAdd (Q.rootSpanMem ℤ j.val)) =
    (t j / t (σ j)) ^ 2
  rw [map_prod,map_prod,MonoidHom.finsetProd_apply]
  have hd (k : s) : A.ad (Z.d (A.coroot k.val (t k))) (ofAdd (Q.rootSpanMem ℤ j.val)) =
      t k ^ Q.pairing j.val k.val / t k ^ Q.pairing (σ j).val k.val := by
    rw [hσ]; exact A.diff _ _ _
  simp only [hd,Finset.prod_div_distrib,product ho,div_pow]

include ha hq in
theorem inverted (t : s → K) : Z.act₀ h (A.coroots s t) = (A.coroots s t)⁻¹ := by
  change Z.act₀ h (∏ j : s, A.coroot j.val (t j)) = (∏ j : s, A.coroot j.val (t j))⁻¹
  rw [map_prod,← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold coroot
  rw [ha.co _ (-Q.flip.rootSpanMem ℤ j.val) (hq _ j.property),A.eval_neg]

include ha hp in
theorem fixed (v : N) (hv : A.roots s v = 1) : Z.act₁ h v = v := by
  apply A.ad.injective
  apply MonoidHom.ext
  intro x
  let y := x.toAdd
  let z := y - ∑ j ∈ s, (Q.coroot' j y.val) • Q.rootSpanMem ℤ j
  have he : p y.val = z.val := by
    rw [hp]
    simp only [z,Submodule.coe_sub,Submodule.coe_sum,Submodule.coe_smul]
  change A.ad (Z.act₁ h v) (ofAdd y) = A.ad v (ofAdd y)
  rw [ha.ad y z he]
  unfold z
  rw [ofAdd_sub,map_div,ofAdd_sum,map_prod,Finset.prod_eq_one,div_one]
  intro j hj
  have hj' : A.ad v (ofAdd (Q.rootSpanMem ℤ j)) = 1 := congrFun hv ⟨j,hj⟩
  rw [ofAdd_zsmul,map_zpow,hj',one_zpow]

/-- Form the block with the supplied section of adjoint evaluations. -/
def block (f : (s → K) →* (Multiplicative (Q.rootSpan ℤ) →* K))
    (hf : ∀ t (j : s), f t (ofAdd (Q.rootSpanMem ℤ j.val)) = t j) :
    ReflectionBlock Z h (s → K) where
  θ := permute s σ
  coroot := A.coroots s
  root := A.roots s
  split := A.ad.symm.toMonoidHom.comp f
  right t := by
    funext j
    change A.ad (A.ad.symm (f t)) (ofAdd (Q.rootSpanMem ℤ j.val)) = _
    rw [MulEquiv.apply_symm_apply,hf]
  diff := A.differential ho σ hσ
  inverted := A.inverted ha hq
  fixed := A.fixed ha hp

end AbsoluteTorus
end Langlands.Endoscopy.Weighted.WeylCup
