import Langlands.GroupScheme.SimpleRootKernelPaths
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof
import Langlands.GroupScheme.Reductive.SplitBorelCell
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.MultiplicativePointTopology

/-! # Correcting simple-root values by cocharacters -/

universe u

open AlgebraicGeometry CategoryTheory Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

private theorem gmPoint_zpow_surjective [IsAlgClosed k] {d : ℤ} (hd : 0 < d)
    (x : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp k) :
    ∃ y : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp k, y ^ d = x := by
  let e := Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of (CommRingCat.of k) k)
  have hn : 0 < d.toNat := by omega
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (e x : k) hn
  have ha' : a ≠ 0 := by
    intro he
    rw [he, zero_pow hn.ne'] at ha
    exact (e x).ne_zero ha.symm
  refine ⟨e.symm (Units.mk0 a ha'), e.injective ?_⟩
  rw [map_zpow, MulEquiv.apply_symm_apply, ← Int.toNat_of_nonneg hd.le, zpow_natCast]
  exact Units.ext ha

private theorem eval_cocharacter {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (ν : cocharacterLattice T) (χ : characterLattice T)
    (y : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp k) :
    (y ≫ (CommGroupScheme.groupHom ν).hom.hom) ≫ (CommGroupScheme.groupHom χ).hom.hom =
      y ^ latticePairing T χ ν := by
  rw [← comp_groupHom_comp, eq_gmEndEquiv_zsmul k (ν ≫ χ), comp_groupHom_zsmul,
    ← latticePairing_apply]
  exact congrArg (· ^ latticePairing T χ ν) (Category.comp_id y)

private theorem joined_mul_of_cocharacter (F : SubgroupFunctor G)
    (x : Lie.AffinePoints G k) (hx : x ∈ F.carrier _)
    (q : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (hq : q.hom.hom ∈ F.carrier _)
    (y : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp k) :
    F.InConnectedFamily x (x * (y ≫ q.hom.hom)) := by
  let U := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))
  let T := (Gm (Spec (CommRingCat.of k))).X
  have hu : U.hom = 𝟙 (Spec (CommRingCat.of k)) := by
    exact Spec.map_id _
  let e : T ⟶ U := Over.homMk T.hom (by rw [hu]; exact Category.comp_id _)
  have he (a : U ⟶ T) : a ≫ e = 𝟙 U := by
    apply (Over.forget _).map_injective
    change a.left ≫ T.hom = 𝟙 _
    exact (Over.w a).trans hu
  let : ConnectedSpace T.left := isSplitTorus_gm.connectedSpace
  refine ⟨T, inferInstance, (e ≫ x) * q.hom.hom,
    (F.carrier T).mul_mem (F.comp_mem e hx) hq, 1, y, ?_, ?_⟩
  · rw [MonObj.comp_mul, ← Category.assoc, he, Category.id_comp, MonObj.one_comp, mul_one]
  · rw [MonObj.comp_mul, ← Category.assoc, he, Category.id_comp]

variable [IsAffineHom G.X.hom] (p : SplitPinning G)

private theorem central_of_simple_one (t : Lie.AffinePoints p.torus.toGrp k)
    (ht : ∀ a : p.base.support,
      t ≫ (CommGroupScheme.groupHom (p.rootDatum.root a)).hom.hom = 1) :
    t ≫ p.inclusion.hom.hom ∈ (center G).carrier _ := by
  apply (splitRootKernelCenter k G p.torus p.inclusion p.isConnectedReductive
    p.isSplitTorus p.isMaximalTorus _ _).2
  refine ⟨t, rfl, ?_⟩
  let E := characterLattice.pointCharacters p.torus _ t
  let L := E.toAdditiveRight.toIntLinearMap
  have hspan : Submodule.span ℤ (p.rootDatum.root '' p.base.support) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have ha' : E (.ofAdd (p.rootDatum.root a)) = 1 := by
      unfold E
      rw [characterLattice.pointCharacters_apply, ht ⟨a, ha⟩, map_one]
    exact congrArg Additive.ofMul ha'
  rw [← p.isRootDatum.2.1]
  rintro _ ⟨a, rfl⟩
  exact congrArg Additive.toMul (LinearMap.mem_ker.mp (hspan (p.base.root_mem_span_int a)))

private theorem correct_simple_values [IsAlgClosed k]
    (S : Set p.base.support) (F : SubgroupFunctor G)
    (hF : ∀ ν : cocharacterLattice p.torus, (∀ a ∈ S, latticePairing p.torus
      (p.rootDatum.root a) ν = 0) →
      (CommGroupScheme.groupHom ν).hom.hom ≫ p.inclusion.hom.hom ∈ F.carrier _)
    (t : Lie.AffinePoints p.torus.toGrp k)
    (ht : t ≫ p.inclusion.hom.hom ∈ F.carrier _)
    (htS : ∀ a ∈ S, t ≫ (CommGroupScheme.groupHom (p.rootDatum.root a)).hom.hom = 1)
    (s : Finset p.base.support) :
    ∃ t' : Lie.AffinePoints p.torus.toGrp k,
      t' ≫ p.inclusion.hom.hom ∈ F.carrier _ ∧
      F.JoinedByFamilies (t ≫ p.inclusion.hom.hom) (t' ≫ p.inclusion.hom.hom) ∧
      ∀ b : p.base.support, b ∈ S ∨ b ∈ s →
        t' ≫ (CommGroupScheme.groupHom (p.rootDatum.root b)).hom.hom = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨t, ht, .refl, fun b h => htS b (by simpa using h)⟩
  | @insert a s ha ih =>
    obtain ⟨r, hr, htr, hrs⟩ := ih
    by_cases haS : a ∈ S
    · refine ⟨r, hr, htr, fun b hb => hrs b ?_⟩
      rw [Finset.mem_insert] at hb
      rcases hb with h | rfl | h
      · exact .inl h
      · exact .inl haS
      · exact .inr h
    obtain ⟨d, hd, ν, hν⟩ := p.isSplitTorus.exists_scaled_pairings
      (fun b : p.base.support => p.rootDatum.root b) p.linearIndependent_toRat_simpleRoot
      (fun b => if b = a then 1 else 0)
    have hν₀ (b : p.base.support) (hb : b ≠ a) :
        latticePairing p.torus (p.rootDatum.root b) ν = 0 := by
      simpa [hb] using hν b
    have hν₁ : latticePairing p.torus (p.rootDatum.root a) ν = d := by
      simpa using hν a
    let q := CommGroupScheme.groupHom ν ≫ p.inclusion
    have hq : q.hom.hom ∈ F.carrier _ :=
      hF ν fun b hb => hν₀ b (by rintro rfl; exact haS hb)
    obtain ⟨y, hy⟩ := gmPoint_zpow_surjective hd
      (r ≫ (CommGroupScheme.groupHom (p.rootDatum.root a)).hom.hom)⁻¹
    let r' := r * (y ≫ (CommGroupScheme.groupHom ν).hom.hom)
    have hr' : r' ≫ p.inclusion.hom.hom =
        (r ≫ p.inclusion.hom.hom) * (y ≫ q.hom.hom) := by
      unfold r'
      rw [MonObj.mul_comp, Category.assoc]
      rfl
    refine ⟨r', ?_, ?_, ?_⟩
    · rw [hr']
      exact (F.carrier _).mul_mem hr (F.comp_mem y hq)
    · rw [hr']
      exact htr.tail (joined_mul_of_cocharacter F _ hr q hq y)
    · intro b hb
      unfold r'
      rw [MonObj.mul_comp, eval_cocharacter]
      by_cases hba : b = a
      · subst b
        rw [hν₁, hy, mul_inv_cancel]
      · rw [hν₀ b hba, zpow_zero, mul_one]
        exact hrs b (by simpa [hba] using hb)

theorem simpleRootKernelPaths : SimpleRootKernelPathsStatement.{u} := by
  intro k _ _ G _ p S F hF t ht htS
  classical
  let := Fintype.ofFinite p.base.support
  obtain ⟨r, -, htr, hrs⟩ := correct_simple_values p S F hF t ht htS Finset.univ
  exact ⟨_, central_of_simple_one p r (fun a => hrs a (.inr (Finset.mem_univ a))), htr⟩

end Langlands.GroupScheme
