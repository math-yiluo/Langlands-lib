import Langlands.Endoscopy.Weighted.DynamicRadical
import Langlands.Representation.Aubert.General.DynamicInductionExactness
import Langlands.AlgebraicGeometry.PointTopology.SmoothOpenMapProof

/-! # Proof of the contracting radical criteria in a rational twisted parabolic -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w s

namespace DynamicRadicalProof

section Twisted

variable {G : Type u} [Group G] {X : Type v} (B : TwistedSpace G X)

/-- The defining identity `δ g = ad(δ)(g) δ`. -/
theorem left_ad (δ : X) (g : G) : B.left (B.ad δ g) δ = B.right δ g :=
  (B.chart δ).apply_symm_apply _

/-- Moving the base point by `x` conjugates the adjoint automorphism by `x`. -/
theorem ad_left (x : G) (δ : X) (g : G) :
    B.ad (B.left x δ) g = x * B.ad δ g * x⁻¹ := by
  apply (B.chart (B.left x δ)).injective
  change B.left (B.ad (B.left x δ) g) (B.left x δ) =
    B.left (x * B.ad δ g * x⁻¹) (B.left x δ)
  rw [left_ad, B.commute, ← left_ad B δ g, ← B.mul_left, ← B.mul_left, inv_mul_cancel_right]

/-- Conjugation of a point written in the chart at `δ`. -/
theorem conj_left (t m : G) (δ : X) :
    B.conj t (B.left m δ) = B.left (t⁻¹ * m * B.ad δ t) δ := by
  rw [TwistedSpace.conj, ← B.mul_left, B.commute, ← left_ad B δ t, ← B.mul_left]

variable [TopologicalSpace G] [TopologicalSpace X]

/-- A topological twisted space makes multiplication of the group continuous. -/
theorem continuous_mul_of_isTopological (h : B.IsTopological) :
    Continuous (fun p : G × G => p.1 * p.2) := by
  obtain ⟨δ⟩ := B.nonempty
  let φ := B.chartHomeomorph h δ
  have hφ : ∀ g, φ g = B.left g δ := fun _ => rfl
  have heq : (fun p : G × G => p.1 * p.2) = fun p => φ.symm (B.left p.1 (φ p.2)) := by
    funext p
    apply φ.injective
    rw [φ.apply_symm_apply, hφ, hφ, B.mul_left]
  rw [heq]
  exact φ.symm.continuous.comp
    (h.continuous_left.comp (continuous_fst.prodMk (φ.continuous.comp continuous_snd)))

end Twisted

section Points

variable {F : Type u} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

/-- For a parabolic point `q` with limit `m`, the point `q m⁻¹` is unipotent. -/
theorem mul_inv_limit_mem_unipotent (q : RationalPoint.parabolic χ) :
    (q : RationalPoint F G.X) * ((RationalPoint.limitHom χ q : RationalPoint.levi χ) :
      RationalPoint F G.X)⁻¹ ∈ RationalPoint.unipotent χ := by
  have hk : q * (RationalPoint.leviInclusion χ (RationalPoint.limitHom χ q))⁻¹ ∈
      (RationalPoint.limitHom χ).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, RationalPoint.limitHom_leviInclusion,
      mul_inv_cancel]
  rw [RationalPoint.ker_limitHom] at hk
  exact hk

/-- The limit of a unipotent point is trivial. -/
theorem limitHom_unipotent {n : RationalPoint F G.X} (hn : n ∈ RationalPoint.unipotent χ) :
    RationalPoint.limitHom χ ⟨n, RationalPoint.unipotent_le_parabolic χ hn⟩ = 1 := by
  have hk : (⟨n, RationalPoint.unipotent_le_parabolic χ hn⟩ : RationalPoint.parabolic χ) ∈
      (RationalPoint.limitHom χ).ker := by
    rw [RationalPoint.ker_limitHom]
    exact hn
  exact hk

variable [TopologicalSpace F] [IsAffine G.X.left]

local instance : TopologicalSpace (RationalPoint F G.X) := rationalPointTopology F G.X

omit [IsAffineHom G.X.hom] in
/-- Inversion on rational points is composition with the inverse morphism. -/
theorem continuous_inv_rationalPoint : Continuous (fun p : RationalPoint F G.X => p⁻¹) :=
  continuous_rationalPointMap F ι[G.X]

/-- With continuous multiplication, the parabolic product in the order `n m` is a closed
embedding of the product of the Levi and unipotent points. -/
theorem isClosedEmbedding_unipotent_mul_levi [T2Space F]
    (hmul : Continuous (fun p : RationalPoint F G.X × RationalPoint F G.X => p.1 * p.2)) :
    IsClosedEmbedding (fun p : RationalPoint.levi χ × RationalPoint.unipotent χ =>
      (p.2 : RationalPoint F G.X) * p.1) := by
  have hinv := continuous_inv_rationalPoint (F := F) (G := G)
  have hlim : Continuous (RationalPoint.limitHom χ) :=
    Langlands.Aubert.General.continuous_dynamic_limitHom F G χ
  have hP : IsClosed (RationalPoint.parabolic χ : Set (RationalPoint F G.X)) :=
    Langlands.Aubert.General.isClosed_dynamic_parabolic F G χ
  let h : RationalPoint.levi χ × RationalPoint.unipotent χ ≃ₜ RationalPoint.parabolic χ :=
    { toFun := fun p => ⟨(p.2 : RationalPoint F G.X) * p.1,
        (RationalPoint.parabolic χ).mul_mem (RationalPoint.unipotent_le_parabolic χ p.2.2)
          (RationalPoint.levi_le_parabolic χ p.1.2)⟩
      invFun := fun q => (RationalPoint.limitHom χ q,
        ⟨_, mul_inv_limit_mem_unipotent χ q⟩)
      left_inv := by
        rintro ⟨m, n⟩
        have hl : RationalPoint.limitHom χ ⟨(n : RationalPoint F G.X) * m,
            (RationalPoint.parabolic χ).mul_mem (RationalPoint.unipotent_le_parabolic χ n.2)
              (RationalPoint.levi_le_parabolic χ m.2)⟩ = m := by
          have he : (⟨(n : RationalPoint F G.X) * m,
              (RationalPoint.parabolic χ).mul_mem (RationalPoint.unipotent_le_parabolic χ n.2)
                (RationalPoint.levi_le_parabolic χ m.2)⟩ : RationalPoint.parabolic χ) =
              ⟨n, RationalPoint.unipotent_le_parabolic χ n.2⟩ *
                RationalPoint.leviInclusion χ m := rfl
          rw [he, map_mul, limitHom_unipotent χ n.2, RationalPoint.limitHom_leviInclusion,
            one_mul]
        refine Prod.ext hl (Subtype.ext ?_)
        change (n : RationalPoint F G.X) * m * ((RationalPoint.limitHom χ _ :
          RationalPoint.levi χ) : RationalPoint F G.X)⁻¹ = n
        rw [hl, mul_inv_cancel_right]
      right_inv := by
        intro q
        exact Subtype.ext (inv_mul_cancel_right _ _)
      continuous_toFun := (hmul.comp ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst))).subtype_mk _
      continuous_invFun := hlim.prodMk ((hmul.comp (continuous_subtype_val.prodMk
        (hinv.comp (continuous_subtype_val.comp hlim)))).subtype_mk _) }
  exact hP.isClosedEmbedding_subtypeVal.comp h.isClosedEmbedding

end Points

section Isolation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local instance : TopologicalSpace (RationalPoint F G.X) := rationalPointTopology F G.X

/-- Near the identity, every rational point of a closed subgroup with a smooth affine
representative comes from the identity component of the representative. -/
theorem eventually_mem_range_identityComponent
    {H : GroupScheme (Spec (CommRingCat.of F))} [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (j : H ⟶ G) (hj : IsClosedSubgroup j) :
    ∀ᶠ g in 𝓝 (1 : RationalPoint F G.X), ∀ h : RationalPoint F H.X, h ≫ j.hom.hom = g →
      ∃ h₀ : RationalPoint F (identityComponent H).X,
        h₀ ≫ (identityComponentι H ≫ j).hom.hom = g := by
  have : IsClosedImmersion j.hom.hom.left := hj
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : IsAffine (identityComponent H).X.left :=
    isAffine_of_isAffineHom (identityComponent H).X.hom
  let : TopologicalSpace (RationalPoint F H.X) := rationalPointTopology F H.X
  let : TopologicalSpace (RationalPoint F (identityComponent H).X) :=
    rationalPointTopology F (identityComponent H).X
  have hopen : IsOpen (Set.range (fun p : RationalPoint F (identityComponent H).X =>
      p ≫ (identityComponentι H).hom.hom)) :=
    (smoothRationalPointOpenMap F _ _ (identityComponentι H).hom.hom).isOpen_range
  have hemb : IsEmbedding (fun p : RationalPoint F H.X => p ≫ j.hom.hom) :=
    isEmbedding_rationalPointMap F j.hom.hom
  obtain ⟨U, hU, hpre⟩ := hemb.isInducing.isOpen_iff.mp hopen
  have h1 : (1 : RationalPoint F G.X) ∈ U := by
    have h1' : (1 : RationalPoint F H.X) ∈
        (fun p : RationalPoint F H.X => p ≫ j.hom.hom) ⁻¹' U := by
      rw [hpre]
      exact ⟨1, MonObj.one_comp _⟩
    have h1j : (1 : RationalPoint F H.X) ≫ j.hom.hom = 1 := MonObj.one_comp _
    change (1 : RationalPoint F H.X) ≫ j.hom.hom ∈ U at h1'
    rwa [h1j] at h1'
  filter_upwards [hU.mem_nhds h1] with g hg h hh
  have hmem : h ∈ (fun p : RationalPoint F H.X => p ≫ j.hom.hom) ⁻¹' U := by
    change h ≫ j.hom.hom ∈ U
    rw [hh]
    exact hg
  rw [hpre] at hmem
  obtain ⟨h₀, rfl⟩ := hmem
  refine ⟨h₀, ?_⟩
  rw [Grp.comp_hom_hom, ← Category.assoc]
  exact hh

end Isolation

end DynamicRadicalProof

open DynamicRadicalProof

/-- The contraction criterion: powers of a cocharacter value contract the dynamic radical. -/
theorem dynamicContractionStatement : DynamicContractionStatement.{u,v,w} := by
  intro F _ _ _ _ G _ χ
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  intro X _ Y _ B b θ incl e hB hθ hχ hincl
  let : T2Space F := BruhatTits.localField_t2Space F
  obtain ⟨a, ha⟩ := exists_unit_tendsto_pow_zero (F := F)
  refine ⟨a, ha, ?_⟩
  have hmul := continuous_mul_of_isTopological B hB
  -- θ preserves the unipotent points and fixes the cocharacter values
  have hθN : ∀ n ∈ RationalPoint.unipotent χ, B.ad b n ∈ RationalPoint.unipotent χ := by
    intro n hn
    rw [← hθ n]
    have h := Dynamic.unipotent_le_comap χ θ.hom _ hn
    rw [hχ] at h
    exact h
  have hθt : B.ad b (cocharPoint χ a) = cocharPoint χ a := by
    rw [← hθ, rationalPoints.map_apply, cocharPoint]
    simp only [Category.assoc, ← Grp.comp_hom_hom, hχ]
  refine
    { closed := isClosed_unipotentPoints χ
      chart := ?_
      stable := ?_
      fixed := ?_
      normalizes := ?_
      contracts := fun C hC hCN W hW =>
        eventually_cocharPoint_pow_conj_mem_ambient χ a ha C hC hCN W hW }
  · let φ := B.chartHomeomorph hB b
    have heq : (fun p : Y × RationalPoint.unipotent χ => B.left p.2.val (incl p.1)) =
        φ ∘ (fun p : RationalPoint.levi χ × RationalPoint.unipotent χ =>
          (p.2 : RationalPoint F G.X) * p.1) ∘
          (e.prodCongr (Homeomorph.refl (RationalPoint.unipotent χ))) := by
      funext p
      change B.left p.2.val (incl p.1) = B.left (p.2.val * (e p.1).val) b
      rw [hincl, B.mul_left]
    rw [heq]
    exact φ.isClosedEmbedding.comp ((isClosedEmbedding_unipotent_mul_levi χ hmul).comp
      (e.prodCongr (Homeomorph.refl _)).isClosedEmbedding)
  · intro y n hn
    rw [hincl, ad_left]
    exact (Subgroup.mem_normalizer_iff.mp
      (RationalPoint.levi_le_normalizer_unipotent χ (e y).2) _).mp (hθN n hn)
  · intro y
    change B.conj (cocharPoint χ a) (incl y) = incl y
    rw [hincl, conj_left, hθt, mul_assoc, (commute_cocharPoint χ (e y).2 a).eq,
      inv_mul_cancel_left]
  · intro n hn
    exact (Subgroup.mem_normalizer_iff.mp
      (RationalPoint.levi_le_normalizer_unipotent χ (cocharPoint_mem_centralizer χ a)) n).mp hn

/-- The isolation criterion: near the identity, the dynamic radical meets each point
centralizer of the fiber only in the identity. -/
theorem dynamicIsolationStatement : DynamicIsolationStatement.{u,v,w,s} := by
  intro F _ _ _ _ _ G _ _ χ
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  intro X Y C B incl π c hσ y hy
  obtain ⟨σ, hEq, hfix⟩ := hσ y hy
  obtain ⟨H, j, hrep, hj, hsm, haff⟩ := exists_smooth_fixed σ
  have hM := hEq H j hrep
  filter_upwards [eventually_mem_range_identityComponent j hj] with n hn hnN hnZ
  have hfixn : n ∈ (endomorphismFixedSubgroup σ.hom).carrier (Over.mk (𝟙 _)) := hfix n hnZ
  rw [← hrep.2] at hfixn
  obtain ⟨h, hh⟩ := SubgroupFunctor.mem_range.mp hfixn
  obtain ⟨h₀, hh₀⟩ := hn h hh
  have hnM : n ∈ RationalPoint.levi χ := hM _ (SubgroupFunctor.mem_range.mpr ⟨h₀, hh₀⟩)
  have hbot : n ∈ RationalPoint.levi χ ⊓ RationalPoint.unipotent χ := ⟨hnM, hnN⟩
  rw [RationalPoint.levi_inf_unipotent] at hbot
  exact Subgroup.mem_bot.mp hbot

/-- Both criteria of `DynamicRadicalStatement`. -/
theorem dynamicRadicalStatement : DynamicRadicalStatement.{u,v,w,s} :=
  ⟨dynamicContractionStatement, dynamicIsolationStatement⟩

end Langlands.Endoscopy.Weighted.Unramified
