import Langlands.GroupScheme.Absolute.SplitBruhatDecompositionProof
import Langlands.GroupScheme.Rational.GenericCocharacter
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Dynamic.OppositeIntersection
import Langlands.GroupScheme.Dynamic.LimitMap
import Langlands.GroupScheme.Dynamic.LeviCocharacterCombination
import Langlands.GroupScheme.AffinePoints

/-! # Conjugacy between points in a split maximal torus over local rings -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.Dynamic

universe u

namespace Langlands.Ngo.Chevalley

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

local notation "R" => CommRingCat.of k
local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

private theorem exists_borel : ∃ (B : GroupScheme (Spec R)) (b : B ⟶ G),
    IsBorelPair b p.inclusion := by
  let := p.isConnectedReductive.smooth
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  obtain ⟨ν, hν⟩ := p.isSplitTorus.exists_genericCocharacter p.inclusion
  let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
  let b := Dynamic.Affine.parabolicHom χ
  have hb := Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have hB := (regularCocharacterBorel k G p.isConnectedReductive p.torus p.inclusion
    p.isSplitTorus p.isMaximalTorus).1 ν hν _ b (Dynamic.Affine.isClosedSubgroup_parabolicHom χ) hb
  have ht : SubgroupFunctor.range p.inclusion ≤ parabolic χ :=
    (range_le_centralizer_groupHom_comp p.inclusion ν).trans (centralizer_le_parabolic χ)
  exact ⟨_, b, hB, p.isMaximalTorus, _, hb.liftOfLE_comp p.inclusion ht⟩

private theorem local_lift {A : Type u} [CommRing A] [IsLocalRing A]
    {a : Spec (CommRingCat.of A) ⟶ Spec R} {X Y : Over (Spec R)}
    (f : X ⟶ Y) [IsOpenImmersion f.left] (g : Over.mk a ⟶ Y)
    (hg : g.left (IsLocalRing.closedPoint A) ∈ Set.range f.left) :
    ∃ c : Over.mk a ⟶ X, c ≫ f = g := by
  have h : Set.range g.left ⊆ Set.range f.left := by
    rintro _ ⟨x, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map g.left.continuous).mem_open
      f.left.isOpenMap.isOpen_range hg
  let l := IsOpenImmersion.lift f.left g.left h
  have hl : l ≫ f.left = g.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl⟩
  rw [← Over.w f, ← Category.assoc, hl, Over.w]

/-- Open left translates of the opposite cell include all the Bruhat strata. -/
private theorem opposite_factors {A : Type u} [CommRing A] [IsLocalRing A]
    {a : Spec (CommRingCat.of A) ⟶ Spec R} (g : Over.mk a ⟶ G.X) :
    ∃ (ν : cocharacterLattice p.torus) (_ : IsRegularCocharacter p.inclusion ν)
      (n : normalizerPoints p.inclusion) (v b : Over.mk a ⟶ G.X),
      let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
      v ∈ (unipotent (oppositeCocharacter χ)).carrier _ ∧ b ∈ (parabolic χ).carrier _ ∧
      g = G.constantPoint n.val _ * (v * b) := by
  let := p.isConnectedReductive.smooth
  obtain ⟨B, j, hB⟩ := exists_borel p
  obtain ⟨ν, hν, hj, n, _, hcov, _⟩ := splitBruhatDecomposition k G B p.torus j p.inclusion
    p.isConnectedReductive hB p.isSplitTorus
  let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
  let u := Dynamic.Affine.unipotentHom χ
  let v := Dynamic.Affine.unipotentHom (oppositeCocharacter χ)
  have hv := Dynamic.Affine.isRepresentedBy_unipotentHom (oppositeCocharacter χ)
  obtain ⟨w, ⟨z, hz⟩, _⟩ := hcov.2.2 (g.left (IsLocalRing.closedPoint A))
  let f := SubgroupFunctor.cellMultiplication v j
  let e := rationalLeftTranslation k G (n w).val
  have : IsOpenImmersion f.left := oppositeCellStatement k G χ _ _ v j hv hj
  have : IsOpenImmersion (f ≫ e.hom).left := by
    rw [Over.comp_left]
    infer_instance
  have hg : g.left (IsLocalRing.closedPoint A) ∈ Set.range (f ≫ e.hom).left := by
    let q := (subgroupIntersectionFst (v ≫ (G.innerIso (n w).val).hom) u).hom.hom ⊗ₘ 𝟙 B.X
    exact ⟨q.left z, hz⟩
  obtain ⟨c, hc⟩ := local_lift (f ≫ e.hom) g hg
  refine ⟨ν, hν, n w, _, _, (hv.pointsEquiv _ (c ≫ fst _ _)).property,
    (hj.pointsEquiv _ (c ≫ snd _ _)).property, ?_⟩
  rw [← hc, ← Category.assoc, comp_rationalLeftTranslation]
  simp only [f, SubgroupFunctor.cellMultiplication, MonObj.comp_mul]
  rfl

/-- An opposite unipotent factor cannot change which centralizer elements
the parabolic factor intertwines. -/
private theorem parabolic_intertwining (χ : (Gm (Spec R)).toGrp ⟶ G)
    {W : Over (Spec R)} {v b x y : W ⟶ G.X}
    (hv : v ∈ (unipotent (oppositeCocharacter χ)).carrier W)
    (hb : b ∈ (parabolic χ).carrier W)
    (hx : x ∈ (centralizer χ).carrier W) (hy : y ∈ (centralizer χ).carrier W)
    (h : v * b * x = y * (v * b)) : b * x = y * b := by
  have hy' : y ∈ (parabolic (oppositeCocharacter χ)).carrier W :=
    centralizer_le_parabolic _ W
      (centralizer_le_precomp χ (CommGroupScheme.groupHom (Gm.powerHom _ (-1))) W hy)
  have hm : v⁻¹ * (y * v * y⁻¹) ∈ (unipotent (oppositeCocharacter χ)).carrier W :=
    mul_mem (inv_mem hv) (conj_mem_unipotent _ hy' hv)
  have he : v⁻¹ * (y * v) = b * x * b⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, inv_mul_eq_iff_eq_mul, mul_assoc y v b, ← h, mul_assoc]
  rw [← mul_assoc, he] at hm
  have hp : b * x * b⁻¹ * y⁻¹ ∈ (parabolic χ).carrier W :=
    mul_mem (mul_mem (mul_mem hb (centralizer_le_parabolic χ W hx)) (inv_mem hb))
      (inv_mem (centralizer_le_parabolic χ W hy))
  have ho := eq_one_of_mem_opposite_unipotent_of_mem_parabolic χ hm hp
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp ho)

private theorem torus_intertwining (ν : cocharacterLattice p.torus)
    (hν : IsRegularCocharacter p.inclusion ν)
    {W : Over (Spec R)} {v b : W ⟶ G.X} (x y : W ⟶ p.torus.toGrp.X)
    (hv : v ∈ (unipotent (oppositeCocharacter (CommGroupScheme.groupHom ν ≫ p.inclusion))).carrier W)
    (hb : b ∈ (parabolic (CommGroupScheme.groupHom ν ≫ p.inclusion)).carrier W)
    (h : v * b * (x ≫ p.inclusion.hom.hom) = (y ≫ p.inclusion.hom.hom) * (v * b)) :
    x = y := by
  let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
  have hc : centralizer χ = SubgroupFunctor.range p.inclusion :=
    centralizer_comp_eq_range_of_isRegular p.isConnectedReductive p.isSplitTorus
      p.inclusion p.isMaximalTorus ν hν
  have ht (t : W ⟶ p.torus.toGrp.X) : t ≫ p.inclusion.hom.hom ∈ (centralizer χ).carrier W := by
    rw [hc]
    exact SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩
  have he := parabolic_intertwining χ hv hb (ht x) (ht y) h
  let z := Dynamic.limit χ ⟨b, hb⟩
  have hz : HasLimit χ b z := hasLimit_limit χ ⟨b, hb⟩
  have h₁ := hz.mul χ (hasLimit_of_mem_centralizer χ (ht x))
  rw [he] at h₁
  have h₂ := h₁.unique χ ((hasLimit_of_mem_centralizer χ (ht y)).mul χ hz)
  have hm : z ∈ (centralizer χ).carrier W := limit_mem_centralizer χ ⟨b, hb⟩
  rw [hc] at hm
  obtain ⟨t, ht'⟩ := SubgroupFunctor.mem_range.mp hm
  rw [← ht', ← MonObj.mul_comp, ← MonObj.mul_comp] at h₂
  have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
  have h₃ := (cancel_mono p.inclusion.hom.hom).mp h₂
  rw [mul_comm y t] at h₃
  exact mul_left_cancel h₃

/-- Over a local ring a single normalizer element works on every test scheme.
After dividing it out, any two torus points intertwined by the given point agree. -/
theorem cell_intertwining {A : Type u} [CommRing A] [IsLocalRing A] [Algebra k A]
    (g : Lie.AffinePoints G A) :
    ∃ n : normalizerPoints p.inclusion, ∀ (W : Over (Spec R))
      (i : W ⟶ (algSpec R).obj (op (CommAlgCat.of k A))) (x y : W ⟶ p.torus.toGrp.X),
      (i ≫ ((G.constantPoint n.val _)⁻¹ * g)) * (x ≫ p.inclusion.hom.hom) =
        (y ≫ p.inclusion.hom.hom) * (i ≫ ((G.constantPoint n.val _)⁻¹ * g)) → x = y := by
  obtain ⟨ν, hν, n, v, b, hv, hb, hg⟩ := opposite_factors p g
  refine ⟨n, ?_⟩
  intro W i x y h
  have hc : (G.constantPoint n.val _)⁻¹ * g = v * b := inv_mul_eq_iff_eq_mul.mpr hg
  rw [hc, MonObj.comp_mul] at h
  exact torus_intertwining p ν hν x y ((unipotent _).comp_mem i hv)
    ((parabolic _).comp_mem i hb) h

end Langlands.Ngo.Chevalley
