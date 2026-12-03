import Langlands.GroupScheme.ImageGenerationSubgroup
import Langlands.GroupScheme.Rational.CrossTorusRootTransport
import Langlands.GroupScheme.Rational.EndpointReductions
import Langlands.GroupScheme.Rational.RootCharacterKernel
import Langlands.GroupScheme.Rational.RootSmoothQuotientProduct
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.GroupScheme.Reductive.ProductTorusRootSubgroup
import Langlands.GroupScheme.Torus.WeightRestriction

/-! # Relative root data for products of connected reductive groups -/

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {k : Type u} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  {T U : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : T.toGrp ⟶ G} {j : U.toGrp ⟶ H}

local notation "P" => CommGroupScheme.prod T U
local notation "p₁" => CommGroupScheme.prodFst T U
local notation "p₂" => CommGroupScheme.prodSnd T U
local notation "u₁" => CommGroupScheme.prodInl T U
local notation "u₂" => CommGroupScheme.prodInr T U

/-- Inclusion of the product of two acting tori into the product group. -/
abbrev productTorusInclusion (i : T.toGrp ⟶ G) (j : U.toGrp ⟶ H) : (P).toGrp ⟶ G ⊗ H :=
  i ⊗ₘ j

local notation "I" => productTorusInclusion (T := T) (U := U) (G := G) (H := H) i j

@[reassoc] theorem productTorusInclusion_fst :
    I ≫ fst G H = CommGroupScheme.groupHom p₁ ≫ i :=
  tensorHom_fst i j

@[reassoc] theorem productTorusInclusion_snd :
    I ≫ snd G H = CommGroupScheme.groupHom p₂ ≫ j :=
  tensorHom_snd i j

/-- The product of two maximal split tori is maximal split in the product. -/
theorem IsMaximalSplitTorus.tensor [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (hi : IsMaximalSplitTorus i) (hj : IsMaximalSplitTorus j) :
    IsMaximalSplitTorus (T := P) I := by
  have : IsClosedImmersion i.hom.hom.left := hi.1.2
  have : IsClosedImmersion j.hom.hom.left := hj.1.2
  have hI : IsClosedSubgroup I :=
    ImageGeneration.isClosedImmersion_tensorHom_left i.hom.hom j.hom.hom
  refine ⟨⟨hi.1.1.tensor hj.1.1, hI⟩, ?_⟩
  intro Q a ha b hb
  obtain ⟨Q₁, a₁, j₁, hj₁, h₁, _⟩ :=
    ha.1.exists_factor_isSplitSubtorus' (a ≫ fst G H)
  obtain ⟨Q₂, a₂, j₂, hj₂, h₂, _⟩ :=
    ha.1.exists_factor_isSplitSubtorus' (a ≫ snd G H)
  let b₁ := CommGroupScheme.groupHom u₁ ≫ b ≫ a₁
  let b₂ := CommGroupScheme.groupHom u₂ ≫ b ≫ a₂
  have hb₁ : b₁ ≫ j₁ = i := by
    dsimp only [b₁]
    rw [Category.assoc, Category.assoc, h₁, reassoc_of% hb, productTorusInclusion_fst,
      ← Category.assoc]
    change CommGroupScheme.groupHom (u₁ ≫ p₁) ≫ i = i
    rw [CommGroupScheme.prodInl_fst]
    exact Category.id_comp _
  have hb₂ : b₂ ≫ j₂ = j := by
    dsimp only [b₂]
    rw [Category.assoc, Category.assoc, h₂, reassoc_of% hb, productTorusInclusion_snd,
      ← Category.assoc]
    change CommGroupScheme.groupHom (u₂ ≫ p₂) ≫ j = j
    rw [CommGroupScheme.prodInr_snd]
    exact Category.id_comp _
  let : IsIso b₁ := hi.2 Q₁ j₁ hj₁ b₁ hb₁
  let : IsIso b₂ := hj.2 Q₂ j₂ hj₂ b₂ hb₂
  let c : Q.toGrp ⟶ (P).toGrp :=
    CartesianMonoidalCategory.lift (a₁ ≫ inv b₁) (a₂ ≫ inv b₂)
  have hc₁ : c ≫ CommGroupScheme.groupHom p₁ = a₁ ≫ inv b₁ := lift_fst _ _
  have hc₂ : c ≫ CommGroupScheme.groupHom p₂ = a₂ ≫ inv b₂ := lift_snd _ _
  have hc : c ≫ I = a := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, productTorusInclusion_fst, ← Category.assoc, hc₁]
      rw [Category.assoc, ← hb₁, IsIso.inv_hom_id_assoc, h₁]
    · rw [Category.assoc, productTorusInclusion_snd, ← Category.assoc, hc₂]
      rw [Category.assoc, ← hb₂, IsIso.inv_hom_id_assoc, h₂]
  have : Mono (I).hom.hom.left := hI.mono
  have : Mono a.hom.hom.left := ha.2.mono
  have : Mono (I).hom.hom := Over.mono_of_mono_left _
  have : Mono a.hom.hom := Over.mono_of_mono_left _
  have : Mono I := (Grp.forget _).mono_of_mono_map (show Mono (I).hom.hom from inferInstance)
  have : Mono a := (Grp.forget _).mono_of_mono_map (show Mono a.hom.hom from inferInstance)
  refine ⟨⟨c, ?_, ?_⟩⟩
  · apply (cancel_mono I).mp
    rw [Category.assoc, hc, hb, Category.id_comp]
  · apply (cancel_mono a).mp
    rw [Category.assoc, hb, hc, Category.id_comp]

section Roots

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom (G ⊗ H).X.hom]
  [Smooth G.X.hom] [Smooth H.X.hom] [Smooth (G ⊗ H).X.hom]

private theorem leftCharacter_injective : Function.Injective (fun a : characterLattice T => p₁ ≫ a) := by
  intro a b hab
  simpa only [← Category.assoc, CommGroupScheme.prodInl_fst, Category.id_comp] using
    congrArg (fun c => u₁ ≫ c) hab

private theorem rightCharacter_injective : Function.Injective (fun a : characterLattice U => p₂ ≫ a) := by
  intro a b hab
  simpa only [← Category.assoc, CommGroupScheme.prodInr_snd, Category.id_comp] using
    congrArg (fun c => u₂ ≫ c) hab

/-- The relative roots of the product torus are the pullbacks of the two sets of roots. -/
theorem relativeRoots_tensor (hT : IsSplitTorus T.toGrp) (hU : IsSplitTorus U.toGrp) :
    relativeRoots I = (fun a => p₁ ≫ a) '' relativeRoots i ∪
      (fun a => p₂ ≫ a) '' relativeRoots j := by
  ext a
  have hp₁ : I ≫ fst G H = CommGroupScheme.groupHom p₁ ≫ i := tensorHom_fst _ _
  have hp₂ : I ≫ snd G H = CommGroupScheme.groupHom p₂ ≫ j := tensorHom_snd _ _
  have hP : IsSplitTorus (P).toGrp := hT.tensor hU
  constructor
  · intro ha
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha.2
    have hne : Lie.targetMapLinear (fst G H) k x ≠ 0 ∨ Lie.targetMapLinear (snd G H) k x ≠ 0 := by
      by_contra! h
      apply hx0
      apply Additive.toMul.injective
      apply Subtype.ext
      change x.toMul.val = 1
      apply (productPointsEquiv G H _).injective
      rw [map_one]
      apply Prod.ext
      · exact congrArg (fun y : Additive (lieKernel G k) => y.toMul.val) h.1
      · exact congrArg (fun y : Additive (lieKernel H k) => y.toMul.val) h.2
    rcases hne with hx₁ | hx₂
    · left
      have hx' := lieKernelHomLinear_mem_weightSpace (fst G H) I a hx
      have har : a ∈ roots (I ≫ fst G H) :=
        ⟨ha.1, (Submodule.ne_bot_iff _).mpr ⟨_, hx', hx₁⟩⟩
      rw [hp₁] at har
      exact ((mem_roots_comp_iff hT hP p₁ i a).mp har).2
    · right
      have hx' := lieKernelHomLinear_mem_weightSpace (snd G H) I a hx
      have har : a ∈ roots (I ≫ snd G H) :=
        ⟨ha.1, (Submodule.ne_bot_iff _).mpr ⟨_, hx', hx₂⟩⟩
      rw [hp₂] at har
      exact ((mem_roots_comp_iff hU hP p₂ j a).mp har).2
  · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · have hp : Smooth (fst G H).hom.hom.left := by
        change Smooth (Limits.pullback.fst G.X.hom H.X.hom)
        infer_instance
      apply RelativeRoot.SmoothQuotient.relativeRoots_comp_subset I hP _ hp
      change p₁ ≫ b ∈ roots (I ≫ fst G H)
      rw [hp₁]
      apply (mem_roots_comp_iff hT hP p₁ i _).mpr
      refine ⟨fun h => hb.1 (leftCharacter_injective (by simpa only [Limits.comp_zero] using h)),
        b, hb, rfl⟩
    · have hp : Smooth (snd G H).hom.hom.left := by
        change Smooth (Limits.pullback.snd G.X.hom H.X.hom)
        infer_instance
      apply RelativeRoot.SmoothQuotient.relativeRoots_comp_subset I hP _ hp
      change p₂ ≫ b ∈ roots (I ≫ snd G H)
      rw [hp₂]
      apply (mem_roots_comp_iff hU hP p₂ j _).mpr
      refine ⟨fun h => hb.1 (rightCharacter_injective (by simpa only [Limits.comp_zero] using h)),
        b, hb, rfl⟩

end Roots

section RootSubgroups

variable {V : Over (Spec (CommRingCat.of k))}

private theorem comp_zero_points {D E : GroupScheme (Spec (CommRingCat.of k))}
    (x : V ⟶ D.X) : x ≫ (0 : D ⟶ E).hom.hom = 1 := by
  rw [Grp.zero_hom, Mon.zero_hom, ← Hom.one_def, MonObj.comp_one]

private theorem mem_subgroup_trivial
    {S : CommGroupScheme (Spec (CommRingCat.of k))} [IsSeparated H.X.hom]
    (hS : IsSplitTorus S.toGrp) {a : characterLattice S} (ha : a ≠ 0) {g : V ⟶ H.X}
    (hg : g ∈ (RelativeRoot.subgroup (0 : S.toGrp ⟶ H) a).carrier V) : g = 1 := by
  obtain ⟨ν, hν⟩ := RelativeRoot.exists_positive_pairing hS a ha
  have hg' : g ∈ (Dynamic.unipotent
      (CommGroupScheme.groupHom ν ≫ (0 : S.toGrp ⟶ H))).carrier V :=
    RelativeRoot.subgroup_le_dynamicUnipotent (0 : S.toGrp ⟶ H) ν hν V hg
  have he : CommGroupScheme.groupHom ν ≫ (0 : S.toGrp ⟶ H) = Dynamic.trivialCocharacter H := by
    apply hom_ext_points
    intro W x
    rw [Dynamic.comp_trivialCocharacter, Grp.comp_hom_hom, ← Category.assoc, comp_zero_points]
  rw [he, Dynamic.unipotent_trivialCocharacter, SubgroupFunctor.bot_carrier, Subgroup.mem_bot]
    at hg'
  exact hg'

private theorem zero_torus_comp {S R : CommGroupScheme (Spec (CommRingCat.of k))}
    (r : R.toGrp ⟶ H) : CommGroupScheme.groupHom (0 : S ⟶ R) ≫ r = 0 := by
  apply hom_ext_points
  intro W x
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_groupHom_zero, MonObj.one_comp, comp_zero_points]

private theorem comp_eq_one_of_splitRoot
    {S R : CommGroupScheme (Spec (CommRingCat.of k))}
    {D : GroupScheme (Spec (CommRingCat.of k))} [IsSeparated H.X.hom]
    (i₀ : S.toGrp ⟶ D) (f : D ⟶ H) (p : S ⟶ R) (u : R ⟶ S)
    (hpu : u ≫ p = 𝟙 R) (hcomp : CommGroupScheme.groupHom u ≫ i₀ ≫ f = 0)
    (hR : IsSplitTorus R.toGrp) {a : characterLattice R} (ha : a ≠ 0)
    {g : V ⟶ D.X} (hg : g ∈ (RelativeRoot.subgroup i₀ (p ≫ a)).carrier V) :
    g ≫ f.hom.hom = 1 := by
  have h := RelativeRoot.mem_subgroup_precomp_torus_hom (i₀ ≫ f) (p ≫ a) u
    (RelativeRoot.comp_mem_subgroup i₀ (p ≫ a) f hg)
  rw [hcomp, ← Category.assoc, hpu, Category.id_comp] at h
  exact mem_subgroup_trivial hR ha h

/-- The second projection kills the root subgroup of a character from the first factor. -/
theorem relativeRootSubgroup_tensor_fst_comp_snd [IsSeparated H.X.hom]
    (hT : IsSplitTorus T.toGrp) {a : characterLattice T} (ha : a ≠ 0)
    {g : V ⟶ (G ⊗ H).X} (hg : g ∈ (RelativeRoot.subgroup I (p₁ ≫ a)).carrier V) :
    g ≫ (snd G H).hom.hom = 1 := by
  apply comp_eq_one_of_splitRoot I (snd G H) p₁ u₁ (CommGroupScheme.prodInl_fst T U)
    ?_ hT ha hg
  rw [productTorusInclusion_snd, ← Category.assoc]
  change CommGroupScheme.groupHom (u₁ ≫ p₂) ≫ j = _
  rw [CommGroupScheme.prodInl_snd, zero_torus_comp]

/-- The root subgroup for a character from the second factor has first coordinate the
identity and second coordinate in the corresponding root subgroup of that factor. -/
theorem mem_relativeRootSubgroup_tensor_snd_iff [IsSeparated G.X.hom]
    (hU : IsSplitTorus U.toGrp) {a : characterLattice U} (ha : a ≠ 0)
    (g : V ⟶ (G ⊗ H).X) :
    g ∈ (RelativeRoot.subgroup I (p₂ ≫ a)).carrier V ↔
      g ≫ (fst G H).hom.hom = 1 ∧
        g ≫ (snd G H).hom.hom ∈ (RelativeRoot.subgroup j a).carrier V := by
  have hp : CommGroupScheme.groupHom u₂ ≫ I ≫ fst G H = 0 := by
    rw [productTorusInclusion_fst, ← Category.assoc]
    change CommGroupScheme.groupHom (u₂ ≫ p₁) ≫ i = _
    rw [CommGroupScheme.prodInr_fst, zero_torus_comp]
  have hp' : CommGroupScheme.groupHom u₂ ≫ I ≫ snd G H = j := by
    rw [productTorusInclusion_snd, ← Category.assoc]
    change CommGroupScheme.groupHom (u₂ ≫ p₂) ≫ j = _
    rw [CommGroupScheme.prodInr_snd]
    exact Category.id_comp _
  constructor
  · intro hg
    refine ⟨comp_eq_one_of_splitRoot I (fst G H) p₂ u₂
      (CommGroupScheme.prodInr_snd T U) hp hU ha hg, ?_⟩
    have h := RelativeRoot.mem_subgroup_precomp_torus_hom (I ≫ snd G H) (p₂ ≫ a) u₂
      (RelativeRoot.comp_mem_subgroup I (p₂ ≫ a) (snd G H) hg)
    rwa [hp', ← Category.assoc, CommGroupScheme.prodInr_snd, Category.id_comp] at h
  · rintro ⟨hg₁, hg₂⟩
    let b : H ⟶ G ⊗ H := lift (0 : H ⟶ G) (𝟙 H)
    have hb : j ≫ b = CommGroupScheme.groupHom u₂ ≫ I := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, hp]
        dsimp only [b]
        rw [lift_fst]
        apply hom_ext_points
        intro W x
        rw [Grp.comp_hom_hom, ← Category.assoc, comp_zero_points, comp_zero_points]
      · rw [Category.assoc, Category.assoc, hp']
        dsimp only [b]
        rw [lift_snd, Category.comp_id]
    have hg : (g ≫ (snd G H).hom.hom) ≫ b.hom.hom = g := by
      apply CartesianMonoidalCategory.hom_ext
      · change (_ ≫ lift (0 : H ⟶ G).hom.hom (𝟙 H.X)) ≫ fst G.X H.X = _
        rw [Category.assoc, lift_fst, comp_zero_points]
        exact hg₁.symm
      · change (_ ≫ lift (0 : H ⟶ G).hom.hom (𝟙 H.X)) ≫ snd G.X H.X = _
        rw [Category.assoc, lift_snd, Category.comp_id]
        rfl
    have hroot := RelativeRoot.comp_mem_subgroup j a b hg₂
    rw [hb, hg] at hroot
    apply RelativeRoot.mem_subgroup_prodSnd I a hroot
    apply (mem_conjugation_fixedSubgroup_iff _ _).mpr
    intro W c s
    apply (commute_map_iff (productPointsEquiv G H W).injective).mp
    have hleft : (c ≫ g) ≫ fst G.X H.X = 1 := by
      rw [Category.assoc]
      change c ≫ (g ≫ (fst G H).hom.hom) = 1
      rw [hg₁, MonObj.comp_one]
    have hright : (s ≫ (CommGroupScheme.groupHom u₁ ≫ I).hom.hom) ≫ snd G.X H.X = 1 := by
      rw [Category.assoc]
      change s ≫ ((CommGroupScheme.groupHom u₁ ≫ I).hom.hom ≫ (snd G H).hom.hom) = 1
      rw [← Grp.comp_hom_hom, Category.assoc, productTorusInclusion_snd, ← Category.assoc]
      change s ≫ (CommGroupScheme.groupHom (u₁ ≫ p₂) ≫ j).hom.hom = 1
      rw [CommGroupScheme.prodInl_snd, zero_torus_comp, comp_zero_points]
    rw [Commute, SemiconjBy, Prod.ext_iff]
    simp only [Prod.fst_mul, Prod.snd_mul, productPointsEquiv_fst,
      productPointsEquiv_snd, hleft, hright, one_mul, mul_one, and_self]

end RootSubgroups

end Langlands.GroupScheme
