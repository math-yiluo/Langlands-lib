import Langlands.Geometry.Building.TameDescent.CyclicFixedSmooth
import Langlands.GroupScheme.Lie.SurjectiveDifferentialProof
import Langlands.GroupScheme.Rational.LeviFactorization

/-! # Smooth morphisms of fixed subgroups over a field -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme
open Langlands.GroupScheme.Lie

namespace Langlands.Geometry.Building

private theorem targetMapLinear_comp_apply {k : Type u} [Field k]
    {E H G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom E.X.hom] [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    (f : E ⟶ H) (g : H ⟶ G) (x : Additive (lieKernel E k)) :
    targetMapLinear (f ≫ g) k x = targetMapLinear g k (targetMapLinear f k x) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change x.toMul.val ≫ (f ≫ g).hom.hom = (x.toMul.val ≫ f.hom.hom) ≫ g.hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

private theorem fixed_differential_range {k : Type u} [Field k]
    {H C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] [IsAffineHom C.X.hom]
    {Θ : Type u} [Group Θ] {θ : Θ →* Aut H} {i : C ⟶ H}
    (hi : IsFixedPointRepresentation θ i) (x : Additive (lieKernel H k)) :
    x ∈ (targetMapLinear i k).range ↔
      ∀ t : Θ, targetMapLinear (θ t).asIso.hom k x = x := by
  let : Mono i.hom.hom := hi.1
  have hpoint : (∀ t : Θ, targetMapLinear (θ t).asIso.hom k x = x) ↔
      ∀ t : Θ, x.toMul.val ≫ (θ t).asIso.hom.hom.hom = x.toMul.val := by
    apply forall_congr'
    intro t
    constructor
    · exact congrArg (fun z : Additive (lieKernel H k) => z.toMul.val)
    · intro h
      apply Additive.toMul.injective
      exact Subtype.ext h
  rw [hpoint, ← hi.2 _ x.toMul.val]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y.toMul.val, congrArg (fun z : Additive (lieKernel H k) => z.toMul.val) hy⟩
  · rintro ⟨y, hy⟩
    have hker : y ∈ (reduction C (A := k)).ker := mem_lieKernel_of_comp i y (by
      rw [hy]
      exact x.toMul.property)
    refine ⟨Additive.ofMul ⟨y, hker⟩, ?_⟩
    apply Additive.toMul.injective
    exact Subtype.ext hy

/-- Over a field in which the group order is invertible, a smooth equivariant
homomorphism induces a smooth homomorphism of its closed fixed subgroups. -/
def SmoothFiniteFixedMorphismStatement : Prop :=
  ∀ (k : Type u) [Field k]
    (H G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    [Smooth H.X.hom] [Smooth G.X.hom]
    (Θ : Type u) [Group Θ] [Fintype Θ], IsUnit (Fintype.card Θ : k) →
    ∀ (θH : Θ →* Aut H) (θG : Θ →* Aut G)
      (C D : GroupScheme (Spec (CommRingCat.of k))) (i : C ⟶ H) (j : D ⟶ G),
      IsFixedPointRepresentation θH i → IsFixedPointRepresentation θG j →
      IsClosedSubgroup i → IsClosedSubgroup j →
      ∀ q : H ⟶ G, Smooth q.hom.hom.left →
        (∀ t : Θ, (θH t).asIso.hom ≫ q = q ≫ (θG t).asIso.hom) →
        ∃ p : C ⟶ D, p ≫ j = i ≫ q ∧ Smooth p.hom.hom.left

set_option maxHeartbeats 1300000 in
/-- The differential is surjective by averaging an arbitrary lift of a
fixed tangent vector. -/
theorem smoothFiniteFixedMorphism : SmoothFiniteFixedMorphismStatement.{u} := by
  classical
  intro k _ H G _ _ _ _ Θ _ _ hn θH θG C D i j hi hj hci hcj q hq he
  let : Mono j.hom.hom := hj.1
  let : IsClosedImmersion i.hom.hom.left := hci
  let : IsClosedImmersion j.hom.hom.left := hcj
  let : Mono i.hom.hom := hi.1
  let : Mono j.hom.hom := hj.1
  let : IsAffineHom C.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  let : IsAffineHom D.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  let : Smooth C.X.hom := smooth_of_isFixedPointRepresentation θH hn i hi hci
  let : Smooth D.X.hom := smooth_of_isFixedPointRepresentation θG hn j hj hcj
  have hfix (t : Θ) : i ≫ (θH t).asIso.hom = i := by
    apply Grp.hom_ext
    rw [Grp.comp_hom_hom]
    exact (hi.2 _ _).mp ⟨𝟙 _, Category.id_comp _⟩ t
  have hle : SubgroupFunctor.range (i ≫ q) ≤ SubgroupFunctor.range j := by
    intro T x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    apply SubgroupFunctor.mem_range.mpr
    apply (hj.2 T _).mpr
    intro t
    have ht : (i ≫ q) ≫ (θG t).asIso.hom = i ≫ q := by
      rw [Category.assoc, ← he t, ← Category.assoc, hfix]
    simpa only [Grp.comp_hom_hom, Category.assoc] using
      congrArg (fun f : C ⟶ G => y ≫ f.hom.hom) ht
  let hjrep : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨hj.1, rfl⟩
  let p := hjrep.factorHom (i ≫ q) hle
  have hp := hjrep.factorHom_comp (i ≫ q) hle
  refine ⟨p, hp, smooth_of_surjective_differential p inferInstance ?_⟩
  intro y
  obtain ⟨x, hx⟩ := targetMapLinear_surjective_of_smooth q k hq (targetMapLinear j k y)
  let n : k := Fintype.card Θ
  have hn0 : n ≠ 0 := hn.ne_zero
  let A (t : Θ) := targetMapLinear (θH t).asIso.hom k
  let z : Additive (lieKernel H k) := n⁻¹ • ∑ t : Θ, A t x
  have hA (s t : Θ) : A s (A t x) = A (s * t) x := by
    dsimp only [A]
    rw [← targetMapLinear_comp_apply, map_mul, Aut.mul_asIso, Iso.trans_hom]
  have hz (s : Θ) : A s z = z := by
    simp only [z, map_smul, map_sum, hA]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft s) (fun t => A t x)
  have hiZ : z ∈ (targetMapLinear i k).range := (fixed_differential_range hi z).mpr hz
  obtain ⟨w, hw⟩ := hiZ
  have hJy (t : Θ) : targetMapLinear (θG t).asIso.hom k (targetMapLinear j k y) =
      targetMapLinear j k y :=
    (fixed_differential_range hj (targetMapLinear j k y)).mp ⟨y, rfl⟩ t
  have hqA (t : Θ) : targetMapLinear q k (A t x) = targetMapLinear j k y := by
    dsimp only [A]
    rw [← targetMapLinear_comp_apply, he, targetMapLinear_comp_apply, hx, hJy]
  have hqZ : targetMapLinear q k z = targetMapLinear j k y := by
    simp only [z, map_smul, map_sum, hqA, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k]
    change n⁻¹ • (n • targetMapLinear j k y) = _
    rw [smul_smul, inv_mul_cancel₀ hn0, one_smul]
  refine ⟨w, targetMapLinear_injective j k ?_⟩
  rw [← targetMapLinear_comp_apply, hp, targetMapLinear_comp_apply, hw, hqZ]

end Langlands.Geometry.Building
