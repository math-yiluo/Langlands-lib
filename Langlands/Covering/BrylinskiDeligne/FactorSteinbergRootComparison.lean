import Langlands.GroupScheme.SimplyConnected.FactorRootPointComparison
import Langlands.Covering.BrylinskiDeligne.ChevalleySteinbergProjection

/-!
# Signed root points of a simply connected group and of its almost-simple factors

For a split pinning `p` of a group `G` with a decomposition `D` into simply connected
almost-simple factors, the projection to the factor `i` carries the signed root points
`pinnedSteinbergRoot p M a t` of a root `a` of that factor, for a Chevalley model `M` of `p`, to
the signed root points of the same root for any Chevalley model `M₁` of the induced pinning of
the factor, with the parameter scaled by a nonzero constant `c`
(`exists_projection_pinnedSteinbergRoot`). The constants of a root and of its opposite root are
reciprocal (`mul_eq_one_of_projection_pinnedSteinbergRoot`). The proof uses the uniqueness of
opposite pairs normalizing the torus (`RelativeRoot.IsOppositeFactorPair.eq`).
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Covering.BrylinskiDeligne.FactorSteinbergRoot

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (D : SimplyConnectedAlmostSimpleProduct G) (hG : IsSemisimple G) (p : SplitPinning G)
  {i : D.Index} (F : D.FactorMaximalTorus p.inclusion i)
  {K : Type u} {Q : RootDatum K (characterLattice F.torus) (cocharacterLattice F.torus)}
  (hQ : IsRootDatumOf F.subgroupHom Q) [Finite K] [Q.IsReduced]

local instance factorAffine : IsAffineHom (D.factor i).X.hom :=
  (D.isSimplyConnected i).isSemisimple.isConnectedReductive.isAffineHom

local instance : Module.Finite ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2

local instance : Module.Free ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1

local instance : p.rootDatum.IsReduced := p.isReduced

local instance : Module.Finite ℤ (characterLattice F.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite F.split).2

local instance : Module.Free ℤ (characterLattice F.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite F.split).1

local notation "idx" =>
  F.rootIndex D hG p.isSplitTorus p.inclusion p.isMaximalTorus p.isRootDatum hQ

local notation "pᵢ" => F.inducedPinning D hG p hQ

/-- The square of a sign `±1`, cast to a field, is `1`. -/
theorem intCast_units_mul_self (u : ℤˣ) : ((u : ℤ) : k) * ((u : ℤ) : k) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- The projection to an almost-simple factor carries the signed root points of a factor root
of the ambient Chevalley model to the signed root points of the same root of any Chevalley
model of the factor, with the parameter scaled by a fixed nonzero field element. -/
theorem exists_projection_pinnedSteinbergRoot
    {L : ChevalleyLieData p.rootDatum p.base} (M : L.toChevalleyData.ChevGroup k)
    {L₁ : ChevalleyLieData (pᵢ).rootDatum (pᵢ).base} (M₁ : L₁.toChevalleyData.ChevGroup k)
    (b : K) :
    ∃ c : k, c ≠ 0 ∧ ∀ t : k,
      rationalPoints.map (D.projection i) (pinnedSteinbergRoot p M (idx b) t) =
        pinnedSteinbergRoot (pᵢ) M₁ b (c * t) := by
  obtain ⟨e, he, h⟩ := F.exists_projection_rationalPoint D hG p hQ
    (p.chevalleyRootParametrization M (idx b)) ((pᵢ).chevalleyRootParametrization M₁ b)
  have hs := intCast_units_mul_self (k := k) (L.toChevalleyData.steinbergSign (idx b))
  have hs₁ := intCast_units_mul_self (k := k) (L₁.toChevalleyData.steinbergSign b)
  refine ⟨((L₁.toChevalleyData.steinbergSign b : ℤ) : k) *
      ((L.toChevalleyData.steinbergSign (idx b) : ℤ) : k) * e,
    mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one hs₁) (left_ne_zero_of_mul_eq_one hs))
      he, fun t => ?_⟩
  rw [pinnedSteinbergRoot_eq_rationalPoint, h, pinnedSteinbergRoot_eq_rationalPoint]
  congr 1
  linear_combination (-(((L.toChevalleyData.steinbergSign (idx b) : ℤ) : k)) * e * t) * hs₁

omit [Finite K] [Q.IsReduced] in
/-- The factor root index of the opposite root is the opposite ambient root index. -/
theorem rootIndex_negIndex (b : K) :
    idx (negIndex Q b) = negIndex p.rootDatum (idx b) := by
  apply p.rootDatum.root.injective
  rw [F.rootIndex_root D hG p.isSplitTorus p.inclusion p.isMaximalTorus p.isRootDatum hQ,
    negIndex_apply, negIndex_apply, RootPairing.root_reflectionPerm,
    RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
    RootPairing.reflection_apply_self,
    F.rootIndex_root D hG p.isSplitTorus p.inclusion p.isMaximalTorus p.isRootDatum hQ,
    Preadditive.comp_neg]

/-- A point normalizing a torus is carried by a homomorphism to a point normalizing a second
torus, when the homomorphism restricts to an isomorphism of the tori. -/
theorem isNormalizingPoint_of_square {S : Scheme.{u}} {T T' : CommGroupScheme S}
    {H G : GroupScheme S} {i : T.toGrp ⟶ H} {j : T'.toGrp ⟶ G} (q : H ⟶ G) (e : T ≅ T')
    (h : i ≫ q = CommGroupScheme.groupHom e.hom ≫ j) {n : Over.mk (𝟙 S) ⟶ H.X} {σ : T ≅ T}
    (hn : IsNormalizingPoint i n σ) :
    IsNormalizingPoint j (n ≫ q.hom.hom) (e.symm ≪≫ σ ≪≫ e) := by
  have hj : j = CommGroupScheme.groupHom e.inv ≫ i ≫ q := by
    rw [h, ← Category.assoc]
    change j = CommGroupScheme.groupHom (e.inv ≫ e.hom) ≫ j
    rw [e.inv_hom_id]
    exact (Category.id_comp j).symm
  unfold IsNormalizingPoint at hn ⊢
  calc j ≫ (G.innerIso (n ≫ q.hom.hom)).hom
      = CommGroupScheme.groupHom e.inv ≫ i ≫ q ≫ (G.innerIso (n ≫ q.hom.hom)).hom := by
        conv_lhs => rw [hj]
        simp only [Category.assoc]
    _ = CommGroupScheme.groupHom e.inv ≫ (i ≫ (H.innerIso n).hom) ≫ q := by
        rw [Category.assoc i, innerIso_hom_comp]
    _ = CommGroupScheme.groupHom e.inv ≫ CommGroupScheme.groupHom σ.hom ≫ i ≫ q := by
        rw [hn, Category.assoc]
    _ = _ := by
        rw [h]
        rfl

/-- The Weyl word `x_a(u) x_{-a}(-u⁻¹) x_a(u)` of signed root points normalizes the torus of the
pinning. -/
theorem pinnedSteinbergW_mem_normalizerPoints {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)
    {L : ChevalleyLieData p.rootDatum p.base} (M : L.toChevalleyData.ChevGroup k)
    (a : p.rootIndex) (u : kˣ) :
    pinnedSteinbergRoot p M a u * pinnedSteinbergRoot p M (negIndex p.rootDatum a)
        (-((u⁻¹ : kˣ) : k)) * pinnedSteinbergRoot p M a u ∈ normalizerPoints p.inclusion := by
  have : IsAffineHom M.H.X.hom := M.affine
  have h := isNormalizingPoint_of_square (p.chevalleyIso M).groupIso.hom
    (p.chevalleyIso M).torusIso (p.chevalleyIso_square M) (M.isNormalizingPoint_steinbergW a u)
  have he : pinnedSteinbergRoot p M a u * pinnedSteinbergRoot p M (negIndex p.rootDatum a)
      (-((u⁻¹ : kˣ) : k)) * pinnedSteinbergRoot p M a u =
        M.steinbergW a u ≫ (p.chevalleyIso M).groupIso.hom.hom.hom := by
    simp only [pinnedSteinbergRoot, ChevalleyData.ChevGroup.steinbergW,
      rationalPoints.map_apply, MonObj.mul_comp]
  rw [he]
  exact ⟨_, h⟩

/-- The comparison scalars of a factor root and of its opposite root are reciprocal: the
projection of the ambient Weyl word `x_a(1) x_{-a}(-1) x_a(1)` normalizes the factor torus, and
the factor's normalizing opposite pair of a nonidentity root point is unique. -/
theorem mul_eq_one_of_projection_pinnedSteinbergRoot
    {L : ChevalleyLieData p.rootDatum p.base} (M : L.toChevalleyData.ChevGroup k)
    {L₁ : ChevalleyLieData (pᵢ).rootDatum (pᵢ).base} (M₁ : L₁.toChevalleyData.ChevGroup k)
    (b : K) {c c' : k} (hc' : c' ≠ 0)
    (hc : ∀ t : k, rationalPoints.map (D.projection i) (pinnedSteinbergRoot p M (idx b) t) =
      pinnedSteinbergRoot (pᵢ) M₁ b (c * t))
    (hn : ∀ t : k, rationalPoints.map (D.projection i)
        (pinnedSteinbergRoot p M (idx (negIndex Q b)) t) =
      pinnedSteinbergRoot (pᵢ) M₁ (negIndex Q b) (c' * t)) :
    c * c' = 1 := by
  have : IsClosedImmersion F.subgroupHom.hom.hom.left := F.isMaximalTorus.2.1
  have hw := pinnedSteinbergW_mem_normalizerPoints p M (idx b) 1
  simp only [Units.val_one, inv_one] at hw
  rw [← rootIndex_negIndex D hG p F hQ b] at hw
  have hpw := F.projection_mem_normalizerPoints hw
  simp only [map_mul, hc, hn, mul_one, mul_neg] at hpw
  have hw₁ := pinnedSteinbergW_mem_normalizerPoints (pᵢ) M₁ b (Units.mk0 c'⁻¹ (inv_ne_zero hc'))
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv] at hw₁
  have hroot : -(Q.root (negIndex Q b)) = Q.root b := by
    rw [negIndex_apply, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
      neg_neg]
  have hmem : ∀ s : k, pinnedSteinbergRoot (pᵢ) M₁ b s ∈
      (RelativeRoot.subgroup F.subgroupHom (-(Q.root (negIndex Q b)))).carrier
        (Over.mk (𝟙 _)) := by
    intro s
    rw [hroot, pinnedSteinbergRoot_eq_rationalPoint]
    exact (((pᵢ).chevalleyRootParametrization M₁ b).mem_rootSubgroup_iff _ _).mpr ⟨_, rfl⟩
  have hx : pinnedSteinbergRoot (pᵢ) M₁ (negIndex Q b) (-c') ∈
      (RelativeRoot.subgroup F.subgroupHom (Q.root (negIndex Q b))).carrier (Over.mk (𝟙 _)) := by
    rw [pinnedSteinbergRoot_eq_rationalPoint]
    exact (((pᵢ).chevalleyRootParametrization M₁ (negIndex Q b)).mem_rootSubgroup_iff _ _).mpr
      ⟨_, rfl⟩
  have hs₁ := intCast_units_mul_self (k := k) (L₁.toChevalleyData.steinbergSign (negIndex Q b))
  have hx1 : pinnedSteinbergRoot (pᵢ) M₁ (negIndex Q b) (-c') ≠ 1 := by
    rw [pinnedSteinbergRoot_eq_rationalPoint]
    exact SplitPinning.RootParametrization.rationalPoint_ne_one _
      (mul_ne_zero (left_ne_zero_of_mul_eq_one hs₁) (neg_ne_zero.mpr hc'))
  have heq := RelativeRoot.IsOppositeFactorPair.eq F.subgroupHom F.split (Q.ne_zero _) hx hx1
    (p := (pinnedSteinbergRoot (pᵢ) M₁ b c, pinnedSteinbergRoot (pᵢ) M₁ b c))
    ⟨hmem c, hmem c, hpw⟩
    (q := (pinnedSteinbergRoot (pᵢ) M₁ b c'⁻¹, pinnedSteinbergRoot (pᵢ) M₁ b c'⁻¹))
    ⟨hmem _, hmem _, hw₁⟩
  have h1 := congrArg Prod.fst heq
  simp only [pinnedSteinbergRoot_eq_rationalPoint] at h1
  unfold SplitPinning.RootParametrization.rationalPoint at h1
  have h2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).hom
    (SplitPinning.RootParametrization.point_injective _ _ h1)
  simp only [Iso.inv_hom_id_apply] at h2
  have hsb := intCast_units_mul_self (k := k) (L₁.toChevalleyData.steinbergSign b)
  have h3 : c = c'⁻¹ := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hsb) h2
  rw [h3, inv_mul_cancel₀ hc']

end Langlands.Covering.BrylinskiDeligne.FactorSteinbergRoot
