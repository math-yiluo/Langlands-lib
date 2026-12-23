import Langlands.Endoscopy.Rigid.InnerTwist
import Langlands.Endoscopy.Rigid.Global.LocalFactorSet
import Langlands.GroupScheme.SpecialLinear
import Langlands.LinearAlgebra.SpecialLinearGaloisCoboundary

/-! # Rigid classes of `SL₂` with trivial restriction to `u`

A class in `H¹(u → W, Z → G)` whose restriction to `u` is trivial comes from a locally constant
cocycle of `Γ`; when every such cocycle is a coboundary, as for `G = SL₂` by Hilbert 90, the class
is trivial. The class of a rigid inner twist and Kaletha's invariant `inv(δ, δ')` have trivial
restriction to `u` together. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj

universe u v w

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

section General

variable (W : UExtension F K) {G : Type v} [Group G] [MulDistribMulAction (K ≃ₐ[F] K) G]
  {Z : Subgroup G}

/-- **Trivial restriction to `u` and Hilbert 90 give a trivial class.** If every locally constant
`1`-cocycle `Γ → G` is a coboundary, then a rigid cocycle whose restriction to `u` is trivial is
cohomologous to the trivial cocycle: it factors through `W → Γ`. -/
theorem rigidH1_mk_eq_trivial_of_restrictCocycle_eq_one
    (hG : ∀ c : (K ≃ₐ[F] K) → G, IsLocallyConstant c → (∀ σ τ, c (σ * τ) = c σ * σ • c τ) →
      ∃ a : G, ∀ σ, c σ = a * σ • a⁻¹)
    (z : RigidCocycle W G Z) (h : restrictCocycle W z = 1) :
    RigidH1.mk W z = RigidH1.mk W (trivialRigidCocycle W G Z) := by
  obtain ⟨s⟩ := Global.LocalSection.nonempty W
  have hz1 : ∀ x, z.val.val (W.incl x) = 1 := fun x => by
    rw [← restrictCocycle_apply, h, MonoidHom.one_apply]
  have hfac : ∀ w, z.val.val w = z.val.val (s.s (W.proj w)) := by
    intro w
    have hk : (s.s (W.proj w))⁻¹ * w ∈ W.proj.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, s.proj, inv_mul_cancel]
    rw [← W.range_incl] at hk
    obtain ⟨x, hx⟩ := hk
    have hw : w = s.s (W.proj w) * W.incl x := by rw [hx, mul_inv_cancel_left]
    conv_lhs => rw [hw]
    rw [z.val.property, hz1, smul_one, mul_one]
  let c : (K ≃ₐ[F] K) → G := fun σ => z.val.val (s.s σ)
  have hlc : IsLocallyConstant c := z.property.1.comp_continuous s.continuous
  have hc : ∀ σ τ, c (σ * τ) = c σ * σ • c τ := by
    intro σ τ
    have := z.val.property (s.s σ) (s.s τ)
    rw [hfac (s.s σ * s.s τ), map_mul, s.proj, s.proj, W.smul_def, s.proj] at this
    exact this
  obtain ⟨a, ha⟩ := hG c hlc hc
  refine Quotient.sound ⟨a, fun w => ?_⟩
  change (1 : G) = a⁻¹ * z.val.val w * w • a
  rw [hfac w]
  change (1 : G) = a⁻¹ * c (W.proj w) * w • a
  rw [ha, W.smul_def, smul_inv', inv_mul_cancel_left, inv_mul_cancel]

/-- Cohomologous rigid cocycles have trivial restriction to `u` together: the restrictions are
conjugate. -/
theorem restrictCocycle_eq_one_iff_of_rel {z₁ z₂ : RigidCocycle W G Z}
    (h : rigidSetoid W G Z z₁ z₂) :
    restrictCocycle W z₁ = 1 ↔ restrictCocycle W z₂ = 1 := by
  obtain ⟨a, ha⟩ := h
  have key : ∀ x, restrictCocycle W z₂ x = a⁻¹ * restrictCocycle W z₁ x * a := fun x => by
    rw [restrictCocycle_apply, restrictCocycle_apply, ha, W.smul_def, W.proj_incl, one_smul]
  constructor
  · intro h1
    ext x
    rw [key, h1, MonoidHom.one_apply, mul_one, inv_mul_cancel]
  · intro h2
    ext x
    have hx := key x
    rw [h2, MonoidHom.one_apply] at hx
    rw [MonoidHom.one_apply]
    have := congrArg (fun g => a * g * a⁻¹) hx
    simpa [mul_assoc] using this.symm

/-- A class is trivial only if its restriction to `u` is. -/
theorem restrictCocycle_eq_one_of_rigidH1_mk_eq_trivial {z : RigidCocycle W G Z}
    (h : RigidH1.mk W z = RigidH1.mk W (trivialRigidCocycle W G Z)) :
    restrictCocycle W z = 1 :=
  (restrictCocycle_eq_one_iff_of_rel W (Quotient.exact h)).mpr (MonoidHom.ext fun _ => rfl)

variable {G' : Type w} [Group G'] [MulDistribMulAction (K ≃ₐ[F] K) G'] {Z' : Subgroup G'}

/-- The restriction to `u` of the image of a rigid cocycle under an injective equivariant
homomorphism is trivial exactly when the restriction of the cocycle is. -/
theorem restrictCocycle_mapRigidCocycle_eq_one_iff (f : G →* G')
    (hf : ∀ (σ : K ≃ₐ[F] K) (g : G), f (σ • g) = σ • f g) (hfZ : ∀ g ∈ Z, f g ∈ Z')
    (hinj : Function.Injective f) (z : RigidCocycle W G Z) :
    restrictCocycle W (mapRigidCocycle W f hf hfZ z) = 1 ↔ restrictCocycle W z = 1 := by
  constructor
  · intro h
    ext x
    apply hinj
    rw [MonoidHom.one_apply, map_one]
    exact DFunLike.congr_fun h x
  · intro h
    ext x
    change f (restrictCocycle W z x) = 1
    rw [h, MonoidHom.one_apply, map_one]

end General

section Invariant

variable {W : UExtension F K} {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}

/-- Kaletha's invariant `inv(δ, δ')`, represented by `w ↦ g⁻¹ z(w) w(g)`, has trivial restriction to
`u` exactly when the cocycle `z` of the rigid inner twist does. -/
theorem restrictCocycle_invariantCocycle_eq_one_iff (hz : IsCentral z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    {t : RigidInnerTwist W G z} {δ : RationalPoint K G} (d : StableConjugate t δ) :
    restrictCocycle W (invariantCocycle hz hsurj d) = 1 ↔ restrictCocycle W t.cocycle = 1 := by
  have key : ∀ x, ((restrictCocycle W (invariantCocycle hz hsurj d) x :
      ↥(pointCentralizer δ.val)) : G.affinePoints (CommAlgCat.of F K)) =
      d.conj⁻¹ * restrictCocycle W t.cocycle x * d.conj := fun x => by
    change d.conj⁻¹ * t.cocycle.val.val (W.incl x) * W.proj (W.incl x) • d.conj = _
    rw [W.proj_incl, one_smul]
    rfl
  constructor
  · intro h
    refine MonoidHom.ext fun x => ?_
    have hx := key x
    rw [h, MonoidHom.one_apply, OneMemClass.coe_one] at hx
    rw [MonoidHom.one_apply]
    have := congrArg (fun g => d.conj * g * d.conj⁻¹) hx
    simpa [mul_assoc] using this.symm
  · intro h
    refine MonoidHom.ext fun x => ?_
    apply Subtype.ext
    rw [key, h, MonoidHom.one_apply, mul_one, inv_mul_cancel, MonoidHom.one_apply,
      OneMemClass.coe_one]

/-- **The invariant and the twist have trivial restriction to `u` together.** If an injective
equivariant `κ : A → S(K)` into the centralizer of `δ` carries the class of `zc` to Kaletha's
invariant `inv(δ, δ')`, then the restriction of `zc` to `u` is trivial exactly when that of the
cocycle of the rigid inner twist is. -/
theorem restrictCocycle_eq_one_iff_of_map_eq_invariant (hz : IsCentral z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    {t : RigidInnerTwist W G z} {δ : RationalPoint K G} (d : StableConjugate t δ)
    {A : Type v} [Group A] [MulDistribMulAction (K ≃ₐ[F] K) A] {ZA : Subgroup A}
    (κ : A →* ↥(pointCentralizer δ.val)) (hκσ : ∀ (σ : K ≃ₐ[F] K) (x : A), κ (σ • x) = σ • κ x)
    (hκZ : ∀ x ∈ ZA, κ x ∈ (pointSubgroup K z).subgroupOf (pointCentralizer δ.val))
    (hκ : Function.Injective κ) (zc : RigidCocycle W A ZA)
    (h : RigidH1.map W κ hκσ hκZ (RigidH1.mk W zc) = invariant hz hsurj d) :
    restrictCocycle W zc = 1 ↔ restrictCocycle W t.cocycle = 1 := by
  rw [← restrictCocycle_invariantCocycle_eq_one_iff hz hsurj d,
    ← restrictCocycle_mapRigidCocycle_eq_one_iff W κ hκσ hκZ hκ zc]
  exact restrictCocycle_eq_one_iff_of_rel W (Quotient.exact h)

end Invariant

section SpecialLinear

/-- The `K`-points of a group scheme isomorphic to `SL_n`, as matrices: a group isomorphism
carrying the Galois action to the action on matrix entries. -/
def specialLinearPointsEquiv {n : Type} [Fintype n] [DecidableEq n]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    (φ : G ≅ SpecialLinear.groupScheme n (CommRingCat.of F)) :
    G.affinePoints (CommAlgCat.of F K) ≃* Matrix.SpecialLinearGroup n K where
  toFun x := SpecialLinear.affinePointsEquiv n (CommRingCat.of F) (CommAlgCat.of F K)
    (G.affinePointsTarget φ.hom (CommAlgCat.of F K) x)
  invFun g := (SpecialLinear.groupScheme n (CommRingCat.of F)).affinePointsTarget φ.inv
    (CommAlgCat.of F K) ((SpecialLinear.affinePointsEquiv n (CommRingCat.of F)
      (CommAlgCat.of F K)).symm g)
  left_inv x := by
    simp only [MulEquiv.symm_apply_apply, affinePointsTarget_apply]
    rw [Category.assoc]
    change x ≫ (φ.hom ≫ φ.inv).hom.hom = x
    rw [φ.hom_inv_id]
    exact Category.comp_id x
  right_inv g := by
    simp only [affinePointsTarget_apply]
    rw [Category.assoc]
    change SpecialLinear.affinePointsEquiv n (CommRingCat.of F) (CommAlgCat.of F K)
      (((SpecialLinear.affinePointsEquiv n (CommRingCat.of F) (CommAlgCat.of F K)).symm g) ≫
        (φ.inv ≫ φ.hom).hom.hom) = g
    rw [φ.inv_hom_id]
    erw [Category.comp_id]
    exact MulEquiv.apply_symm_apply _ g
  map_mul' x y := by
    simp only [map_mul]

omit [IsGalois F K] in
/-- The matrix of `σ(x)` is `σ` applied to the entries of the matrix of `x`. -/
theorem specialLinearPointsEquiv_smul {n : Type} [Fintype n] [DecidableEq n]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    (φ : G ≅ SpecialLinear.groupScheme n (CommRingCat.of F)) (σ : K ≃ₐ[F] K)
    (x : G.affinePoints (CommAlgCat.of F K)) :
    specialLinearPointsEquiv (K := K) φ (σ • x) =
      Matrix.SpecialLinearGroup.map (σ : K →+* K) (specialLinearPointsEquiv φ x) := by
  change SpecialLinear.affinePointsEquiv n (CommRingCat.of F) (CommAlgCat.of F K)
      (G.affinePointsTarget φ.hom (CommAlgCat.of F K) (σ • x)) = _
  rw [affinePointsTarget_smul]
  set y := G.affinePointsTarget φ.hom (CommAlgCat.of F K) x
  change SpecialLinear.affinePointsEquiv n (CommRingCat.of F) (CommAlgCat.of F K)
      ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op ≫ y) =
    Matrix.SpecialLinearGroup.map (σ : K →+* K)
      (SpecialLinear.affinePointsEquiv n (CommRingCat.of F) (CommAlgCat.of F K) y)
  have := Corepresented.affinePointsEquiv_naturality (SpecialLinear.functor n (CommRingCat.of F))
    (SpecialLinear.corepresentableBy n (CommRingCat.of F)) (CommAlgCat.ofHom σ.toAlgHom) y
  exact this

/-- **Hilbert 90 for a form of `SL_n` split over `F`.** For `G ≅ SL_n` over `F`, every locally
constant `1`-cocycle `Γ → G(K)` is a coboundary. -/
theorem exists_coboundary_of_iso_specialLinear {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    (φ : G ≅ SpecialLinear.groupScheme n (CommRingCat.of F))
    (c : (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K)) (hlc : IsLocallyConstant c)
    (hc : ∀ σ τ, c (σ * τ) = c σ * σ • c τ) :
    ∃ a : G.affinePoints (CommAlgCat.of F K), ∀ σ, c σ = a * σ • a⁻¹ := by
  let e := specialLinearPointsEquiv (K := K) φ
  obtain ⟨b, hb⟩ := Langlands.LinearAlgebra.SpecialLinearGalois.exists_coboundary (fun σ => e (c σ))
    (hlc.comp e) (fun σ τ => by
      rw [hc, map_mul, specialLinearPointsEquiv_smul]
      rfl)
  refine ⟨e.symm b, fun σ => e.injective ?_⟩
  rw [hb, map_mul, specialLinearPointsEquiv_smul, map_inv, map_inv, MulEquiv.apply_symm_apply, map_inv]

end SpecialLinear


end Langlands.Endoscopy.Rigid
