import Langlands.Geometry.Building.TameDescent.WeilRestriction
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.RelativeCentralDirections

/-! # Averaging the directions of a split component in a fixed group -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

/-- Every group of automorphisms acts on a supplied split component by
restriction. -/
theorem exists_splitComponentAction {k : Type u} [Field k]
    {Q : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom Q.X.hom]
    {Z : CommGroupScheme (Spec (CommRingCat.of k))} {z : Z.toGrp ⟶ Q}
    (hz : IsSplitComponent z) {Θ : Type u} [Group Θ] (θ : Θ →* Aut Q) :
    ∃ τ : Θ →* Aut Z, ∀ t,
      CommGroupScheme.groupHom (τ t).asIso.hom ≫ z = z ≫ (θ t).asIso.hom := by
  have hfac (t : Θ) : ∃ f : Z.toGrp ⟶ Z.toGrp, f ≫ z = z ≫ (θ t).asIso.hom :=
    hz.exists_factor hz.1.1.1 (hz.1.2.comp_iso (θ t).asIso)
  choose f hf using hfac
  let : IsClosedImmersion z.hom.hom.left := hz.1.1.2
  let : Mono z.hom.hom := Over.mono_of_mono_left _
  have hcancel {a b : Z.toGrp ⟶ Z.toGrp} (h : a ≫ z = b ≫ z) : a = b := by
    apply Grp.hom_ext
    apply (cancel_mono z.hom.hom).mp
    exact congrArg (fun q : Z.toGrp ⟶ Q => q.hom.hom) h
  have h1 : f 1 = 𝟙 Z.toGrp := by
    apply hcancel
    rw [hf, map_one, Aut.one_asIso, Iso.refl_hom, Category.comp_id, Category.id_comp]
  have hm (s t : Θ) : f (s * t) = f t ≫ f s := by
    apply hcancel
    rw [hf, Category.assoc, hf, ← Category.assoc, hf, Category.assoc,
      map_mul, Aut.mul_asIso, Iso.trans_hom]
  let e (t : Θ) : Z ≅ Z := CommGroupScheme.isoOfGroupIso
    { hom := f t
      inv := f t⁻¹
      hom_inv_id := by rw [← hm, inv_mul_cancel, h1]
      inv_hom_id := by rw [← hm, mul_inv_cancel, h1] }
  let τ : Θ →* Aut Z :=
    { toFun := fun t => Aut.of (e t)
      map_one' := Aut.ext (Iso.ext (congrArg Additive.ofMul h1))
      map_mul' := fun s t => Aut.ext (Iso.ext (congrArg Additive.ofMul (hm s t))) }
  exact ⟨τ, hf⟩

section Directions

variable {k : Type u} [Field k]
  {Q C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom Q.X.hom] [IsAffineHom C.X.hom]
  {Θ : Type u} [Group Θ] [Finite Θ]
  {θ : Θ →* Aut Q} {c : C ⟶ Q}
  {Z S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {z : Z.toGrp ⟶ Q} {s : S.toGrp ⟶ C} {i : T.toGrp ⟶ Q}
  {τ : Θ →* Aut Z}

omit [IsAffineHom Q.X.hom] [Finite Θ] in
private theorem fixed_cocharacter_factor (hc : IsFixedPointRepresentation θ c)
    (hz : IsCentral z) (hs : IsMaximalSplitTorus s)
    (hτ : ∀ t, CommGroupScheme.groupHom (τ t).asIso.hom ≫ z = z ≫ (θ t).asIso.hom)
    (ν : cocharacterLattice Z) (hν : ∀ t, ν ≫ (τ t).asIso.hom = ν) :
    ∃ mu : cocharacterLattice S, CommGroupScheme.groupHom mu ≫ s ≫ c =
      CommGroupScheme.groupHom ν ≫ z := by
  let q := CommGroupScheme.groupHom ν ≫ z
  have hq (t : Θ) : q ≫ (θ t).asIso.hom = q := by
    change (CommGroupScheme.groupHom ν ≫ z) ≫ (θ t).asIso.hom = _
    rw [Category.assoc, ← hτ, ← Category.assoc]
    exact congrArg (fun f => CommGroupScheme.groupHom f ≫ z) (hν t)
  have hle : SubgroupFunctor.range q ≤ SubgroupFunctor.range c := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    apply SubgroupFunctor.mem_range.mpr
    apply (hc.2 _ _).mpr
    intro t
    simpa only [Grp.comp_hom_hom, Category.assoc] using
      congrArg (fun f => y ≫ f.hom.hom) (hq t)
  let r : (SubgroupFunctor.range c).IsRepresentedBy c := ⟨hc.1, rfl⟩
  let qC := r.factorHom q hle
  have hqC := r.factorHom_comp q hle
  have hC : IsCentral qC := IsCentral.of_comp hc.1 (hqC.symm ▸ hz.comp _)
  obtain ⟨mu, hmu⟩ := hs.exists_factor_of_commute isSplitTorus_gm qC (hC.commute_values s)
  refine ⟨Additive.ofMul mu, ?_⟩
  change mu ≫ s ≫ c = q
  rw [← Category.assoc, hmu, hqC]

/-- If a linear image of a central real direction is invariant under the
finite group, it lies in the linear image of the maximal split torus of
the fixed group. Both maps factor through a common closed commutative
subgroup `T` of `Q`. -/
def FixedCentralDirectionStatement [IsAffineHom C.X.hom] [Finite Θ] : Prop :=
  IsFixedPointRepresentation θ c → IsCentral z → IsMaximalSplitTorus s →
    IsClosedSubgroup i →
    (∀ t, CommGroupScheme.groupHom (τ t).asIso.hom ≫ z = z ≫ (θ t).asIso.hom) →
    ∀ (f : S ⟶ T) (b : Z ⟶ T),
      CommGroupScheme.groupHom f ≫ i = s ≫ c →
      CommGroupScheme.groupHom b ≫ i = z →
      ∀ (W : Type v) [AddCommGroup W] [Module ℝ W] (L : V T →ₗ[ℝ] W) (w : V Z),
        (∀ t, L (cocharacterMapReal b (cocharacterMapReal (τ t).asIso.hom w)) =
          L (cocharacterMapReal b w)) →
        L (cocharacterMapReal b w) ∈ (L.comp (cocharacterMapReal f)).range

omit [IsAffineHom Q.X.hom] in
set_option maxHeartbeats 1900000 in
/-- Integral orbit sums are fixed cocharacters, so they factor through the
specified maximal split torus before extension of scalars. -/
theorem fixedCentralDirection :
    FixedCentralDirectionStatement (θ := θ) (c := c) (τ := τ) (z := z) (s := s) (i := i) := by
  classical
  letI : Fintype Θ := Fintype.ofFinite Θ
  intro hc hz hs hi hτ f b hf hb W _ _ L w h
  let M := (L.comp (cocharacterMapReal f)).range
  let : IsClosedImmersion i.hom.hom.left := hi
  let : Mono i.hom.hom := Over.mono_of_mono_left _
  have hsum (u : V Z) :
      (∑ t : Θ, L (cocharacterMapReal b (cocharacterMapReal (τ t).asIso.hom u))) ∈ M := by
    induction u using TensorProduct.inductionOn with
    | tmul r ν =>
      let a (t : Θ) := cocharacterMapInt (τ t).asIso.hom
      let ν' := ∑ t : Θ, a t ν
      have ha (p q : Θ) : a p (a q ν) = a (p * q) ν := by
        change (ν ≫ (τ q).asIso.hom) ≫ (τ p).asIso.hom = ν ≫ (τ (p * q)).asIso.hom
        rw [map_mul, Aut.mul_asIso, Iso.trans_hom, Category.assoc]
      have hν' (t : Θ) : ν' ≫ (τ t).asIso.hom = ν' := by
        change a t ν' = ν'
        simp only [ν', map_sum, ha]
        exact Equiv.sum_comp (Equiv.mulLeft t) (fun q => a q ν)
      obtain ⟨mu, hmu⟩ := fixed_cocharacter_factor hc hz hs hτ ν' hν'
      have he : mu ≫ f = ν' ≫ b := by
        apply Additive.toMul.injective
        apply Grp.hom_ext
        apply (cancel_mono i.hom.hom).mp
        have he' : (CommGroupScheme.groupHom mu ≫ CommGroupScheme.groupHom f) ≫ i =
            (CommGroupScheme.groupHom ν' ≫ CommGroupScheme.groupHom b) ≫ i := by
          rw [Category.assoc, Category.assoc, hf, hb, hmu]
        exact congrArg (fun q => q.hom.hom) he'
      refine ⟨r ⊗ₜ[ℤ] mu, ?_⟩
      change L (cocharacterMapReal f (r ⊗ₜ[ℤ] mu)) = _
      simp only [cocharacterMapReal_tmul, he]
      change L (r ⊗ₜ[ℤ] (cocharacterMapInt b ν')) =
        ∑ t : Θ, L (r ⊗ₜ[ℤ] cocharacterMapInt b (a t ν))
      rw [show cocharacterMapInt b ν' = ∑ t : Θ, cocharacterMapInt b (a t ν) by
        simp only [ν', map_sum], TensorProduct.tmul_sum, map_sum]
    | add x y hx hy =>
      simpa only [map_add, Finset.sum_add_distrib] using M.add_mem hx hy
  have hm := hsum w
  simp only [h, Finset.sum_const, Finset.card_univ] at hm
  have hn : (Fintype.card Θ : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hmem := M.smul_mem (Fintype.card Θ : ℝ)⁻¹ hm
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul] at hmem
  exact hmem

end Directions
end Langlands.Geometry.Building
