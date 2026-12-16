import Langlands.GroupScheme.StabilizerTransport
import Langlands.GroupScheme.Reductive.PinningScalarCoherence
import Langlands.GroupScheme.LocalSubgroupConjugacy
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicRangeReduction
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Conjugation on the stabilizer over an arbitrary test scheme -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {G : GroupScheme S} {Z T : Over S} (b : SchemeAction G Z)

/-- The stabilizer embeds as a closed subgroup over a separated action space. -/
theorem isClosedSubgroup_stabilizerHom [IsSeparated Z.hom] :
    IsClosedSubgroup (stabilizerHom b) := by
  have hd : (lift (𝟙 Z) (𝟙 Z)).left = pullback.diagonal Z.hom := by
    apply pullback.hom_ext
    · rw [diag_left_fst, pullback.diagonal_fst]
    · rw [diag_left_snd, pullback.diagonal_snd]
  have hi : (stabIncl b).left = (pullback.fst (graph b) (lift (𝟙 Z) (𝟙 Z))).left := by
    apply pullback.hom_ext
    · rw [stabIncl_left_fst, stab_fst_left_fst]
    · rw [stabIncl_left_snd, stab_fst_left_snd]
  unfold IsClosedSubgroup
  rw [stabilizerHom_hom, hi]
  apply MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_stab_left b).flip
  rw [hd]
  exact IsSeparated.isClosedImmersion_diagonal

/-- Closedness persists after pullback along any family of points. -/
theorem isClosedSubgroup_fibreInclusion [IsSeparated Z.hom] (x : T ⟶ Z) :
    IsClosedSubgroup (fibreInclusion b x) :=
  ((isClosedSubgroup_stabilizerHom b).baseChange x.left).comp_iso _

/-- The subgroup represented by the stabilizer inclusion. -/
theorem range_stabilizerHom :
    SubgroupFunctor.range (stabilizerHom b) = stabilizerFunctor b := by
  ext U h
  rw [SubgroupFunctor.mem_range, stabilizerHom_hom, mem_stabilizerFunctor_iff]

private theorem mem_after_iso {B H K : GroupScheme S} (i : B ⟶ H) (e : H ≅ K)
    {U : Over S} (h : U ⟶ H.X) :
    h ≫ e.hom.hom.hom ∈ (SubgroupFunctor.range (i ≫ e.hom)).carrier U ↔
      h ∈ (SubgroupFunctor.range i).carrier U := by
  rw [SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  simp only [Grp.comp_hom_hom, ← Category.assoc, cancel_mono]

/-- A point lies in the pullback subgroup exactly when it fixes the pulled-back point. -/
theorem mem_range_fibreInclusion_iff (x : T ⟶ Z) (U : Over T.left)
    (h : U ⟶ ((GroupScheme.baseChange T.hom).obj G).X) :
    h ∈ (SubgroupFunctor.range (fibreInclusion b x)).carrier U ↔
      b.act (baseChangePointsEquiv T.hom G U h) (basePoint U ≫ x) = basePoint U ≫ x := by
  let e := Descent.pullbackComparison Z.hom x.left T.hom x.w G
  let v := h ≫ e.inv.hom.hom
  have hv : v ≫ e.hom.hom.hom = h := by
    simp only [v, Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id,
      Grp.id_hom_hom, Category.comp_id]
  let j := Descent.pullbackTestComparison Z.hom x.left T.hom x.w U
  have hj : basePoint U ≫ x = j.hom ≫ basePoint ((Over.map x.left).obj U) := by
    apply Over.OverMorphism.ext
    change U.hom ≫ x.left = 𝟙 _ ≫ (U.hom ≫ x.left)
    rw [Category.id_comp]
  rw [← hv, fibreInclusion, fibreHom, mem_after_iso, SubgroupFunctor.range_baseChangeHom,
    range_stabilizerHom, SubgroupFunctor.mem_baseChange, hj]
  dsimp only [e] at *
  rw [Descent.pullbackComparison_points, ← SchemeAction.naturality, cancel_epi]
  rfl

private theorem restrict_basePoint (g : T ⟶ G.X) {U : Over T.left}
    (a : U ⟶ Over.mk (𝟙 T.left)) :
    baseChangePointsEquiv T.hom G U (a ≫ (baseChangeBasePointsEquiv T.hom G).symm g) =
      basePoint U ≫ g := by
  let k := (baseChangeBasePointsEquiv T.hom G).symm g
  have hk : k.left ≫ pullback.fst G.X.hom T.hom = g.left := by
    rw [← baseChangeBasePointsEquiv_left, show baseChangeBasePointsEquiv T.hom G k = g from
      MulEquiv.apply_symm_apply _ g]
  have ha : a.left = U.hom := by simpa using a.w
  apply Over.OverMorphism.ext
  change (a.left ≫ k.left) ≫ pullback.fst G.X.hom T.hom = U.hom ≫ g.left
  rw [Category.assoc, hk, ha]

theorem fixed_iff_conj_fixed (g h : T ⟶ G.X) (x : T ⟶ Z) :
    b.act h x = x ↔ b.act (g * h * g⁻¹) (b.act g x) = b.act g x := by
  rw [← SchemeAction.act_mul, inv_mul_cancel_right, SchemeAction.act_mul]
  constructor
  · intro he
    rw [he]
  · intro he
    have h' := congrArg (b.act g⁻¹) he
    simpa only [← SchemeAction.act_mul, inv_mul_cancel_left, inv_mul_cancel,
      SchemeAction.act_one] using h'

/-- Transporter conjugation on the subgroups represented by the two inclusions. -/
theorem range_conj_fibreInclusion {x y : T ⟶ Z} {g : T ⟶ G.X} (hg : b.act g x = y) :
    SubgroupFunctor.range (fibreInclusion b x ≫ (((GroupScheme.baseChange T.hom).obj G).innerIso
      ((baseChangeBasePointsEquiv T.hom G).symm g)).hom) =
      SubgroupFunctor.range (fibreInclusion b y) := by
  rw [← SubgroupFunctor.isConjugatingPoint_iff_range_innerIso]
  intro U a h
  rw [mem_range_fibreInclusion_iff, mem_range_fibreInclusion_iff, map_mul, map_mul,
    map_inv, restrict_basePoint, ← hg, SchemeAction.naturality]
  exact fixed_iff_conj_fixed b _ _ _

/-- The unique isomorphism compatible with the ambient inner automorphism. -/
theorem existsUnique_transport [IsSeparated Z.hom] {x y : T ⟶ Z} {g : T ⟶ G.X}
    (hg : b.act g x = y) : ∃! e : fibreGroup b x ≅ fibreGroup b y, IsTransport b x y g e := by
  let k := ((GroupScheme.baseChange T.hom).obj G).innerIso
    ((baseChangeBasePointsEquiv T.hom G).symm g)
  have hi := (isClosedSubgroup_fibreInclusion b x).comp_iso k
  have hj := isClosedSubgroup_fibreInclusion b y
  have h := range_conj_fibreInclusion b hg
  refine ⟨hi.sourceIsoOfRangeEq hj h, hi.sourceIsoOfRangeEq_hom_comp hj h, ?_⟩
  intro e he
  have := hj.mono_overHom
  apply Iso.ext
  apply Grp.hom_ext
  apply (cancel_mono (fibreInclusion b y).hom.hom).mp
  rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hi.sourceIsoOfRangeEq_hom_comp hj h]
  exact congrArg (fun f => f.hom.hom) he

/-- Transport along consecutive arrows is given by their product. -/
theorem IsTransport.trans {x y z : T ⟶ Z} {g h : T ⟶ G.X}
    {e : fibreGroup b x ≅ fibreGroup b y} {f : fibreGroup b y ≅ fibreGroup b z}
    (he : IsTransport b x y g e) (hf : IsTransport b y z h f) :
    IsTransport b x z (h * g) (e ≪≫ f) := by
  unfold IsTransport at *
  rw [Iso.trans_hom, Category.assoc, hf, ← Category.assoc, he, map_mul,
    innerIso_mul_hom, Category.assoc]

private theorem comm_conj {H K : GroupScheme S} [IsCommMonObj H.X] (i : H ⟶ K)
    (g : Over.mk (𝟙 S) ⟶ K.X)
    (hg : g ∈ (SubgroupFunctor.range i).carrier (Over.mk (𝟙 S))) :
    i ≫ (K.innerIso g).hom = i := by
  obtain ⟨v, rfl⟩ := SubgroupFunctor.mem_range.mp hg
  apply hom_ext_points
  intro U p
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  have hc : K.constantPoint (v ≫ i.hom.hom) U * (p ≫ i.hom.hom) =
      (p ≫ i.hom.hom) * K.constantPoint (v ≫ i.hom.hom) U := by
    have he : K.constantPoint (v ≫ i.hom.hom) U = H.constantPoint v U ≫ i.hom.hom :=
      (Category.assoc _ _ _).symm
    rw [he, ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]
  rw [hc, mul_inv_cancel_right]

/-- In the commutative case changing the transporter has no effect. -/
theorem IsTransport.independent {x y : T ⟶ Z} {g g' : T ⟶ G.X}
    {e : fibreGroup b x ≅ fibreGroup b y} (he : IsTransport b x y g e)
    [IsCommMonObj (fibreGroup b x).X] (hg : b.act g x = y) (hg' : b.act g' x = y) :
    IsTransport b x y g' e := by
  let k := (baseChangeBasePointsEquiv T.hom G).symm
  have hfix : b.act (g⁻¹ * g') x = x := by
    rw [SchemeAction.act_mul, hg', ← hg, ← SchemeAction.act_mul, inv_mul_cancel,
      SchemeAction.act_one]
  have hm : k (g⁻¹ * g') ∈ (SubgroupFunctor.range (fibreInclusion b x)).carrier
      (Over.mk (𝟙 T.left)) := by
    have h := restrict_basePoint (g⁻¹ * g') (𝟙 (Over.mk (𝟙 T.left)))
    rw [Category.id_comp] at h
    rw [mem_range_fibreInclusion_iff, h, ← SchemeAction.naturality, hfix]
  have hconj := comm_conj (fibreInclusion b x) _ hm
  unfold IsTransport at *
  rw [he, show g' = g * (g⁻¹ * g') from (mul_inv_cancel_left _ _).symm,
    map_mul, innerIso_mul_hom, ← Category.assoc, hconj]

/-- Stabilizers on all tests, including independence of transport in the commutative case. -/
theorem fibreTransport : FibreTransportStatement.{u} := by
  intro S G Z _ b
  refine ⟨isClosedSubgroup_stabilizerHom b, ?_⟩
  intro T x
  refine ⟨isClosedSubgroup_fibreInclusion b x, mem_range_fibreInclusion_iff b x, ?_⟩
  intro y g hg
  exact ⟨existsUnique_transport b hg, fun _ g' hg' e he => IsTransport.independent b he hg hg'⟩

end Langlands.GroupScheme.ActionStabilizer
