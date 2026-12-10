import Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytificationMono
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwistEpi
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistComparison
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceTwistEmbedding
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceComparisonLocalization
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwistEpiReduction
import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.AmpleTwistAcyclicity.Basic
import StacksFrontier.AlgebraicGeometry.RelativeAmpleAffineBase.Basic
import StacksFrontier.AlgebraicGeometry.HProjectiveProper.Basic
import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic
import StacksFrontier.AlgebraicGeometry.CoherentAbelian.Basic
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray

/-! # Reduction of degree-zero relative GAGA on projective space to analytic inputs -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Langlands.Cohomology.ArtinComparison

section Instances

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

instance isRightAdjoint_complexModulePushforward {X Y : Over (Spec (.of ℂ))} (f : X ⟶ Y) :
    (complexModulePushforward f).IsRightAdjoint :=
  (complexModulePullbackPushforwardAdjunction f).isRightAdjoint

instance additive_complexModulePushforward {X Y : Over (Spec (.of ℂ))} (f : X ⟶ Y) :
    (complexModulePushforward f).Additive :=
  Functor.additive_of_preservesBinaryBiproducts _

end Instances

section NatTrans

variable {C D : Type*} [Category* C] [Category* D] {Φ Ψ : C ⥤ D} (c : Φ ⟶ Ψ)

/-- A natural transformation is invertible at an object isomorphic to one where it is
invertible. -/
theorem NatTrans.isIso_app_of_iso {A B : C} (e : A ≅ B) [IsIso (c.app A)] : IsIso (c.app B) := by
  have h : c.app B = Φ.map e.inv ≫ c.app A ≫ Ψ.map e.hom := by
    rw [← c.naturality, ← Category.assoc, ← Φ.map_comp, e.inv_hom_id, Φ.map_id, Category.id_comp]
  rw [h]
  infer_instance

/-- A natural transformation is a monomorphism at an object isomorphic to one where it is a
monomorphism. -/
theorem NatTrans.mono_app_of_iso {A B : C} (e : A ≅ B) [Mono (c.app A)] : Mono (c.app B) := by
  have h : c.app B = Φ.map e.inv ≫ c.app A ≫ Ψ.map e.hom := by
    rw [← c.naturality, ← Category.assoc, ← Φ.map_comp, e.inv_hom_id, Φ.map_id, Category.id_comp]
  rw [h]
  infer_instance

/-- A natural transformation is an epimorphism at an object isomorphic to one where it is an
epimorphism. -/
theorem NatTrans.epi_app_of_iso {A B : C} (e : A ≅ B) [Epi (c.app A)] : Epi (c.app B) := by
  have h : c.app B = Φ.map e.inv ≫ c.app A ≫ Ψ.map e.hom := by
    rw [← c.naturality, ← Category.assoc, ← Φ.map_comp, e.inv_hom_id, Φ.map_id, Category.id_comp]
  rw [h]
  infer_instance

/-- A natural transformation between additive functors is invertible at the point of a finite
bilimit bicone if it is invertible at each summand. -/
theorem NatTrans.isIso_app_of_isBilimit [Preadditive C] [Preadditive D] [Φ.Additive]
    [Ψ.Additive] {ι : Type*} [Fintype ι] {F : ι → C} {b : Bicone F} (hb : b.IsBilimit)
    (h : ∀ i, IsIso (c.app (F i))) : IsIso (c.app b.pt) := by
  refine ⟨∑ i, Ψ.map (b.π i) ≫ inv (c.app (F i)) ≫ Φ.map (b.ι i), ?_, ?_⟩
  · have e : ∀ i, c.app b.pt ≫ Ψ.map (b.π i) ≫ inv (c.app (F i)) ≫ Φ.map (b.ι i) =
        Φ.map (b.π i ≫ b.ι i) := by
      intro i
      rw [← Category.assoc, ← c.naturality, Category.assoc, IsIso.hom_inv_id_assoc, Φ.map_comp]
    rw [Preadditive.comp_sum]
    simp_rw [e]
    rw [← Φ.map_sum, IsBilimit.total hb, Φ.map_id]
  · have e : ∀ i, (Ψ.map (b.π i) ≫ inv (c.app (F i)) ≫ Φ.map (b.ι i)) ≫ c.app b.pt =
        Ψ.map (b.π i ≫ b.ι i) := by
      intro i
      rw [Category.assoc, Category.assoc, c.naturality, IsIso.inv_hom_id_assoc, Ψ.map_comp]
    rw [Preadditive.sum_comp]
    simp_rw [e]
    rw [← Ψ.map_sum, IsBilimit.total hb, Ψ.map_id]

/-- A natural transformation between additive functors is invertible at the image under an
additive functor `G` of the point of a finite bilimit bicone if it is invertible at the image
of each summand. -/
theorem NatTrans.isIso_app_obj_of_isBilimit [Preadditive C] [Preadditive D] (hΦ : Φ.Additive)
    (hΨ : Ψ.Additive) (G : C ⥤ C) (hG : G.Additive) {ι : Type} [Fintype ι] {F : ι → C}
    {b : Bicone F} (hb : b.IsBilimit) (h : ∀ i, IsIso (c.app (G.obj (F i)))) :
    IsIso (c.app (G.obj b.pt)) :=
  NatTrans.isIso_app_of_isBilimit c (isBilimitOfPreserves G hb) h

/-- If `c` is an epimorphism at `E` and `Ψ` maps `g : E ⟶ F` to an epimorphism, then `c` is an
epimorphism at `F`. -/
theorem NatTrans.epi_app_of_epi_map {E F : C} (g : E ⟶ F) [Epi (c.app E)] [Epi (Ψ.map g)] :
    Epi (c.app F) := by
  have : Epi (Φ.map g ≫ c.app F) := by rw [c.naturality]; infer_instance
  exact epi_of_epi (Φ.map g) (c.app F)

/-- If `c` is a monomorphism at `G` and `Φ` maps `ι : F ⟶ G` to a monomorphism, then `c` is a
monomorphism at `F`. -/
theorem NatTrans.mono_app_of_mono_map {F G : C} (ι : F ⟶ G) [Mono (c.app G)] [Mono (Φ.map ι)] :
    Mono (c.app F) := by
  have : Mono (c.app F ≫ Ψ.map ι) := by rw [← c.naturality]; infer_instance
  exact mono_of_mono (c.app F) (Ψ.map ι)

variable [Abelian C] [Abelian D] [Φ.PreservesZeroMorphisms] [Ψ.PreservesZeroMorphisms]

/-- The four lemma for `c` along a short complex `S`, at its third term. -/
theorem NatTrans.mono_app_X₃ (S : ShortComplex C) (hΨ : (S.map Ψ).Exact) (hΦ : Epi (Φ.map S.g))
    (h₁ : Epi (c.app S.X₁)) (h₂ : Mono (c.app S.X₂)) : Mono (c.app S.X₃) :=
  ShortComplex.mono_of_epi_of_epi_of_mono (S.mapNatTrans c) hΨ hΦ h₁ h₂

/-- The four lemma for `c` along a short complex `S`, at its first term. -/
theorem NatTrans.epi_app_X₁ (S : ShortComplex C) (hΦ : (S.map Φ).Exact) (hΨ : Mono (Ψ.map S.f))
    (h₂ : Epi (c.app S.X₂)) (h₃ : Mono (c.app S.X₃)) : Epi (c.app S.X₁) :=
  ShortComplex.epi_of_mono_of_epi_of_mono (S.mapNatTrans c) hΦ hΨ h₂ h₃

omit [Φ.PreservesZeroMorphisms] [Ψ.PreservesZeroMorphisms] in
/-- An additive left adjoint between abelian categories that preserves monomorphisms is exact,
so in particular it preserves finite limits. -/
theorem preservesFiniteLimits_of_isLeftAdjoint_of_preservesMonomorphisms (L : C ⥤ D)
    [L.IsLeftAdjoint] [L.Additive] [L.PreservesMonomorphisms] : PreservesFiniteLimits L := by
  have : L.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels L
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro S hS
  have := hS.mono_f
  exact ⟨hS.exact.map L, inferInstance⟩

end NatTrans

section Reduction

open Stacks.Ample Stacks.AmpleProjectiveImmersion Stacks.AlgebraicGeometry.RelativeSerreVanishing

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] isReduced_complexProjectiveSpace
  locallyOfFiniteType_complexProjectiveSpace isLocallyNoetherian_complexProjectiveSpace

/-- Granting that analytification preserves monomorphisms, analytification of modules on a
reduced complex scheme locally of finite type preserves finite limits. -/
theorem preservesFiniteLimits_complexModuleAnalytification
    (hII : ComplexModuleAnalytificationPreservesMonoStatement) (X : Over (Spec (.of ℂ)))
    [IsReduced X.left] [LocallyOfFiniteType X.hom] :
    PreservesFiniteLimits (complexModuleAnalytification X) :=
  have := hII X
  preservesFiniteLimits_of_isLeftAdjoint_of_preservesMonomorphisms _

variable (Y : Over (Spec (.of ℂ))) (n : ℕ)

set_option hygiene false in
local notation "𝔠" => complexModuleDirectImageComparison (complexProjectiveSpaceProjection n Y)

set_option hygiene false in
local notation "𝒯" =>
  twistFunctor (X := (complexProjectiveSpace n Y).left) (projectiveSpaceTwistingSheaf n Y.left)

set_option hygiene false in
local notation "𝒪" =>
  tensorPowModule (complexProjectiveSpace n Y).left (projectiveSpaceTwistingSheaf n Y.left)

/-- Granting the comparison on the nonnegative twists, the comparison is invertible at the
twist by `k` of `𝒪(-d)` when `d ≤ k`. -/
theorem isIso_app_twist_tensorPowModule [IsAffine Y.left] [IsReduced Y.left]
    [LocallyOfFiniteType Y.hom] (hI : ProjectiveSpaceTwistComparisonStatement) (d k : ℤ)
    (hdk : d ≤ k) : IsIso ((𝔠).app ((𝒯 k).obj (𝒪 (-d)))) := by
  have h : IsIso ((𝔠).app (𝒪 ((k - d).toNat : ℤ))) := hI Y n (k - d).toNat
  have hk : ((k - d).toNat : ℤ) = -d + k := by omega
  rw [hk] at h
  have e : (𝒯 k).obj (𝒪 (-d)) ≅ 𝒪 (-d + k) :=
    tensorPowModuleAddIso (complexProjectiveSpace n Y).left
      (projectiveSpaceTwistingSheaf n Y.left) (-d) k
  exact NatTrans.isIso_app_of_iso (𝔠) e.symm

/-- Granting the comparison on the nonnegative twists, the comparison is invertible at the
twist by `k` of a finite direct sum of modules `𝒪(-dⱼ)` with every `dⱼ ≤ k`. -/
theorem isIso_app_twist_bicone [IsAffine Y.left] [IsReduced Y.left]
    [LocallyOfFiniteType Y.hom] (hI : ProjectiveSpaceTwistComparisonStatement) {r : ℕ}
    (d : Fin r → ℤ) {b : Bicone fun j => 𝒪 (-(d j))} (hb : b.IsBilimit) (k : ℤ)
    (hk : ∀ j, d j ≤ k) : IsIso ((𝔠).app ((𝒯 k).obj b.pt)) := by
  have h : ∀ j, IsIso ((𝔠).app ((𝒯 k).obj (𝒪 (-(d j))))) := fun j =>
    isIso_app_twist_tensorPowModule Y n hI (d j) k (hk j)
  have hΦ : (Scheme.Modules.pushforward (complexProjectiveSpaceProjection n Y).left ⋙
      complexModuleAnalytification Y).Additive := inferInstance
  have hΨ : (complexModuleAnalytification (complexProjectiveSpace n Y) ⋙
      complexModulePushforward (complexProjectiveSpaceProjection n Y)).Additive := inferInstance
  have hG : (𝒯 k).Additive := additive_twistFunctor (X := (complexProjectiveSpace n Y).left) _ k
  exact NatTrans.isIso_app_obj_of_isBilimit (𝔠) hΦ hΨ (𝒯 k) hG hb h

/-- The twisting sheaf is ample on projective space over an affine base. -/
theorem isAmple_complexProjectiveSpace [IsAffine Y.left] :
    IsAmple (complexProjectiveSpace n Y).left (projectiveSpaceTwistingSheaf n Y.left) :=
  Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf n Y.left

/-- Over an affine base locally of finite type, a coherent module `F` on projective space sits
in a short exact sequence `0 → K → E → F → 0` with `K` coherent and `E` a finite direct sum of
modules `𝒪(-dⱼ)`. -/
theorem exists_shortExact_bicone [IsAffine Y.left] [LocallyOfFiniteType Y.hom]
    (F : (complexProjectiveSpace n Y).left.Modules) (hF : F.IsCoherent) :
    ∃ (S : ShortComplex (complexProjectiveSpace n Y).left.Modules) (r : ℕ) (d : Fin r → ℤ)
      (b : Bicone fun j => 𝒪 (-(d j))) (_ : b.IsBilimit) (_ : S.X₂ ≅ b.pt),
      S.ShortExact ∧ S.X₃ = F ∧ S.X₁.IsCoherent ∧ S.X₂.IsCoherent := by
  have hq : F.IsQuasicoherent := isQuasicoherent_of_isCoherent F
  obtain ⟨S, r, d, b, hb, e, hS, hX₃, -, -⟩ :=
    Stacks.AmpleLocalGeneration.isQuotientOfNegativeTwists_of_isAmple
      (X := (complexProjectiveSpace n Y).left) (projectiveSpaceTwistingSheaf n Y.left)
      (isAmple_complexProjectiveSpace Y n) 0 F hq hF.isFiniteType
  have h₂ : S.X₂.IsCoherent := by
    have hpt : b.pt.IsCoherent := isCoherent_bicone hb fun j => isCoherent_tensorPowModule _ _
    have := hpt
    exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso e
  have h₁ : S.X₁.IsCoherent := isCoherent_X₁ hS h₂ (hX₃ ▸ hF)
  exact ⟨S, r, d, b, hb, e, hS, hX₃, h₁, h₂⟩

/-- Granting (I) and (III), the comparison is an epimorphism at all high enough twists of a
coherent module on projective space over an affine base. -/
theorem exists_epi_app_twist [IsAffine Y.left] [IsReduced Y.left] [LocallyOfFiniteType Y.hom]
    (hI : ProjectiveSpaceTwistComparisonStatement) (hIII : ProjectiveSpaceAnalyticTwistEpiStatement)
    (F : (complexProjectiveSpace n Y).left.Modules) (hF : F.IsCoherent) :
    ∃ k₀ : ℤ, ∀ k : ℤ, k₀ ≤ k → Epi ((𝔠).app ((𝒯 k).obj F)) := by
  obtain ⟨S, r, d, b, hb, e, hS, hX₃, -, h₂⟩ := exists_shortExact_bicone Y n F hF
  subst hX₃
  have hpt : b.pt.IsCoherent := by
    have := h₂
    exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso e.symm
  have : Epi S.g := hS.epi_g
  obtain ⟨k₁, hk₁⟩ := hIII Y n (e.inv ≫ S.g) hpt hF inferInstance
  obtain ⟨k₂, hk₂⟩ := (Set.finite_range d).bddAbove
  refine ⟨max k₁ k₂, fun k hk => ?_⟩
  have hiso : IsIso ((𝔠).app ((𝒯 k).obj b.pt)) :=
    isIso_app_twist_bicone Y n hI d hb k fun j =>
      (hk₂ (Set.mem_range_self j)).trans (le_of_max_le_right hk)
  have hepi : Epi ((complexModuleAnalytification (complexProjectiveSpace n Y) ⋙
      complexModulePushforward (complexProjectiveSpaceProjection n Y)).map
        ((𝒯 k).map (e.inv ≫ S.g))) :=
    hk₁ k (le_of_max_le_left hk)
  exact NatTrans.epi_app_of_epi_map (𝔠) ((𝒯 k).map (e.inv ≫ S.g))

/-- Granting (I), (II) and (III), the comparison is a monomorphism at all high enough twists
of a coherent module on projective space over an affine base. -/
theorem exists_mono_app_twist [IsAffine Y.left] [IsReduced Y.left] [LocallyOfFiniteType Y.hom]
    (hI : ProjectiveSpaceTwistComparisonStatement)
    (hII : ComplexModuleAnalytificationPreservesMonoStatement)
    (hIII : ProjectiveSpaceAnalyticTwistEpiStatement)
    (F : (complexProjectiveSpace n Y).left.Modules) (hF : F.IsCoherent) :
    ∃ k₀ : ℤ, ∀ k : ℤ, k₀ ≤ k → Mono ((𝔠).app ((𝒯 k).obj F)) := by
  obtain ⟨S, r, d, b, hb, e, hS, hX₃, h₁, -⟩ := exists_shortExact_bicone Y n F hF
  subst hX₃
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : AlgebraicGeometry.IsNoetherian Y.left := { }
  have : IsProper (complexProjectiveSpaceProjection n Y).left :=
    show IsProper (projectiveSpaceOver n Y.left ↘ Y.left) from inferInstance
  have hL : Stacks.RelativeAmple.IsRelativelyAmple (complexProjectiveSpaceProjection n Y).left
      (projectiveSpaceTwistingSheaf n Y.left) :=
    (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple _ _).mpr
      (isAmple_complexProjectiveSpace Y n)
  have := h₁
  obtain ⟨m₀, hm₀⟩ :=
    Stacks.AlgebraicGeometry.AmpleTwistAcyclicity.exists_isZero_rightDerivedPlus_pushforward_tensorPowModule
      (complexProjectiveSpaceProjection n Y).left S.X₁ (projectiveSpaceTwistingSheaf n Y.left) hL
  obtain ⟨k₁, hk₁⟩ := exists_epi_app_twist Y n hI hIII S.X₁ h₁
  obtain ⟨k₂, hk₂⟩ := (Set.finite_range d).bddAbove
  refine ⟨max (max k₁ k₂) m₀, fun k hk => ?_⟩
  have hk₁k : k₁ ≤ k := le_trans (le_max_left _ _) (le_of_max_le_left hk)
  have hk₂k : k₂ ≤ k := le_trans (le_max_right _ _) (le_of_max_le_left hk)
  have hm₀k : (m₀ : ℤ) ≤ k := le_of_max_le_right hk
  let T : ShortComplex (complexProjectiveSpace n Y).left.Modules :=
    @ShortComplex.map _ _ _ _ _ _ S (𝒯 k)
      (preservesZeroMorphisms_twistFunctor (X := (complexProjectiveSpace n Y).left) _ k)
  have : IsInvertibleModule (complexProjectiveSpace n Y).left (𝒪 k) :=
    isInvertibleModule_tensorPowModule _ _ k
  have hT : T.ShortExact :=
    Stacks.AmpleCohomologicalCriterion.shortExact_map_tensorRight _ _ hS
  have hΨlim : PreservesFiniteLimits (complexModuleAnalytification (complexProjectiveSpace n Y) ⋙
      complexModulePushforward (complexProjectiveSpaceProjection n Y)) := by
    have := preservesFiniteLimits_complexModuleAnalytification hII (complexProjectiveSpace n Y)
    infer_instance
  have hΨ := ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mp hΨlim T hT).1
  have hvan : IsZero (((Scheme.Modules.pushforward
      (complexProjectiveSpaceProjection n Y).left).rightDerivedPlus 1).obj T.X₁) := by
    have h := hm₀ k.toNat 1 (by omega) one_pos
    have hk0 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
    rw [hk0, Nat.cast_one] at h
    exact h
  have hg : Epi ((Scheme.Modules.pushforward (complexProjectiveSpaceProjection n Y).left).map
      T.g) := Functor.epi_map_g _ hT hvan
  have hΦ : Epi ((Scheme.Modules.pushforward (complexProjectiveSpaceProjection n Y).left ⋙
      complexModuleAnalytification Y).map T.g) :=
    show Epi ((complexModuleAnalytification Y).map
      ((Scheme.Modules.pushforward (complexProjectiveSpaceProjection n Y).left).map T.g)) from
      inferInstance
  have e₁ : Epi ((𝔠).app T.X₁) := hk₁ k hk₁k
  have e₂ : Mono ((𝔠).app T.X₂) := by
    have : IsIso ((𝔠).app ((𝒯 k).obj b.pt)) :=
      isIso_app_twist_bicone Y n hI d hb k fun j => (hk₂ (Set.mem_range_self j)).trans hk₂k
    have : IsIso ((𝔠).app ((𝒯 k).obj S.X₂)) :=
      NatTrans.isIso_app_of_iso (𝔠) ((𝒯 k).mapIso e).symm
    exact (inferInstance : Mono ((𝔠).app ((𝒯 k).obj S.X₂)))
  exact NatTrans.mono_app_X₃ (𝔠) T hΨ hΦ e₁ e₂

/-- Granting (I)–(IV), a coherent module `F` on projective space over an affine base embeds
into a finite direct sum `E` of copies of a twist of `F`, with `E` coherent and the comparison
invertible at `E`. -/
theorem exists_mono_isIso_bicone [IsAffine Y.left] [IsReduced Y.left] [LocallyOfFiniteType Y.hom]
    (hI : ProjectiveSpaceTwistComparisonStatement)
    (hII : ComplexModuleAnalytificationPreservesMonoStatement)
    (hIII : ProjectiveSpaceAnalyticTwistEpiStatement)
    (hIV : ProjectiveSpaceTwistEmbeddingStatement.{0})
    (F : (complexProjectiveSpace n Y).left.Modules) (hF : F.IsCoherent) :
    ∃ (N k : ℕ) (b : Bicone (C := (complexProjectiveSpace n Y).left.Modules)
      fun _ : Fin N => (𝒯 (k : ℤ)).obj F) (_ : b.IsBilimit) (ι : F ⟶ b.pt), Mono ι ∧ IsIso ((𝔠).app b.pt) ∧ b.pt.IsCoherent := by
  obtain ⟨k₁, hk₁⟩ := exists_epi_app_twist Y n hI hIII F hF
  obtain ⟨k₂, hk₂⟩ := exists_mono_app_twist Y n hI hII hIII F hF
  have hk : max k₁ k₂ ≤ (((max k₁ k₂).toNat : ℕ) : ℤ) := Int.self_le_toNat _
  have hIV' : ∃ (N : ℕ) (b : Bicone (C := (complexProjectiveSpace n Y).left.Modules)
        fun _ : Fin N => (𝒯 (((max k₁ k₂).toNat : ℕ) : ℤ)).obj F)
      (_ : b.IsBilimit), ∃ ι : F ⟶ b.pt, Mono ι :=
    hIV Y.left n (max k₁ k₂).toNat F
  obtain ⟨N, b, hb, ι, hι⟩ := hIV'
  have : Epi ((𝔠).app ((𝒯 (((max k₁ k₂).toNat : ℕ) : ℤ)).obj F)) :=
    hk₁ _ (le_trans (le_max_left _ _) hk)
  have : Mono ((𝔠).app ((𝒯 (((max k₁ k₂).toNat : ℕ) : ℤ)).obj F)) :=
    hk₂ _ (le_trans (le_max_right _ _) hk)
  have hiso : IsIso ((𝔠).app ((𝒯 (((max k₁ k₂).toNat : ℕ) : ℤ)).obj F)) :=
    isIso_of_mono_of_epi _
  have hΦ : (Scheme.Modules.pushforward (complexProjectiveSpaceProjection n Y).left ⋙
      complexModuleAnalytification Y).Additive := inferInstance
  have hΨ : (complexModuleAnalytification (complexProjectiveSpace n Y) ⋙
      complexModulePushforward (complexProjectiveSpaceProjection n Y)).Additive := inferInstance
  refine ⟨N, (max k₁ k₂).toNat, b, hb, ι, hι,
    NatTrans.isIso_app_of_isBilimit (𝔠) hb fun _ => hiso, ?_⟩
  have := hF
  have : AlgebraicGeometry.SheafOfModules.IsInvertible (complexProjectiveSpace n Y).left.presheaf
      (complexProjectiveSpace n Y).left.ringCatSheaf.2 (𝒪 (((max k₁ k₂).toNat : ℕ) : ℤ)) :=
    isInvertibleModule_tensorPowModule _ _ _
  have htw : ((𝒯 (((max k₁ k₂).toNat : ℕ) : ℤ)).obj F).IsCoherent :=
    AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible _ F _
  exact isCoherent_bicone hb fun _ => htw

/-- Granting (I)–(IV), the comparison is a monomorphism at every coherent module on projective
space over an affine base. -/
theorem mono_app_of_isCoherent [IsAffine Y.left] [IsReduced Y.left] [LocallyOfFiniteType Y.hom]
    (hI : ProjectiveSpaceTwistComparisonStatement)
    (hII : ComplexModuleAnalytificationPreservesMonoStatement)
    (hIII : ProjectiveSpaceAnalyticTwistEpiStatement)
    (hIV : ProjectiveSpaceTwistEmbeddingStatement.{0})
    (F : (complexProjectiveSpace n Y).left.Modules) (hF : F.IsCoherent) :
    Mono ((𝔠).app F) := by
  obtain ⟨N, k, b, hb, ι, hι, hiso, -⟩ := exists_mono_isIso_bicone Y n hI hII hIII hIV F hF
  have := hII Y
  have : Mono ((Scheme.Modules.pushforward (complexProjectiveSpaceProjection n Y).left ⋙
      complexModuleAnalytification Y).map ι) :=
    show Mono ((complexModuleAnalytification Y).map
      ((Scheme.Modules.pushforward (complexProjectiveSpaceProjection n Y).left).map ι)) from
      inferInstance
  exact NatTrans.mono_app_of_mono_map (𝔠) ι

/-- Granting (I)–(IV), the comparison is an isomorphism at every coherent module on projective
space over an affine base. -/
theorem isIso_app_of_isCoherent_of_isAffine [IsAffine Y.left] [IsReduced Y.left]
    [LocallyOfFiniteType Y.hom] (hI : ProjectiveSpaceTwistComparisonStatement)
    (hII : ComplexModuleAnalytificationPreservesMonoStatement)
    (hIII : ProjectiveSpaceAnalyticTwistEpiStatement)
    (hIV : ProjectiveSpaceTwistEmbeddingStatement.{0})
    (F : (complexProjectiveSpace n Y).left.Modules) (hF : F.IsCoherent) :
    IsIso ((𝔠).app F) := by
  obtain ⟨N, k, b, hb, ι, hι, hiso, hpt⟩ := exists_mono_isIso_bicone Y n hI hII hIII hIV F hF
  let T := ShortComplex.cokernelSequence ι
  have hT : T.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact ι
      mono_f := hι
      epi_g := (inferInstance : Epi (cokernel.π ι)) }
  have hΦlim : PreservesFiniteLimits (Scheme.Modules.pushforward
      (complexProjectiveSpaceProjection n Y).left ⋙ complexModuleAnalytification Y) := by
    have := preservesFiniteLimits_complexModuleAnalytification hII Y
    infer_instance
  have hΨlim : PreservesFiniteLimits (complexModuleAnalytification (complexProjectiveSpace n Y) ⋙
      complexModulePushforward (complexProjectiveSpaceProjection n Y)) := by
    have := preservesFiniteLimits_complexModuleAnalytification hII (complexProjectiveSpace n Y)
    infer_instance
  have hΦrow := ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mp hΦlim T hT).1
  have hΨmono := ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mp hΨlim T hT).2
  have hQ : (cokernel ι).IsCoherent := by
    have := hF
    have := hpt
    exact AlgebraicGeometry.CoherentAbelian.isCoherent_cokernel ι
  have h₃ : Mono ((𝔠).app T.X₃) := mono_app_of_isCoherent Y n hI hII hIII hIV _ hQ
  have h₂ : Epi ((𝔠).app T.X₂) := (inferInstance : Epi ((𝔠).app b.pt))
  have : Epi ((𝔠).app F) := NatTrans.epi_app_X₁ (𝔠) T hΦrow hΨmono h₂ h₃
  have : Mono ((𝔠).app F) := mono_app_of_isCoherent Y n hI hII hIII hIV F hF
  exact isIso_of_mono_of_epi _

/-- Degree-zero relative GAGA for `ℙⁿ_Y ⟶ Y` follows from the inputs (I)–(IV) over affine bases
and the locality of the comparison on the base. -/
theorem projectiveSpaceModuleDirectImageComparison_of_reductions
    (hI : ProjectiveSpaceTwistComparisonStatement)
    (hII : ComplexModuleAnalytificationPreservesMonoStatement)
    (hIII : ProjectiveSpaceAnalyticTwistEpiStatement)
    (hIV : ProjectiveSpaceTwistEmbeddingStatement.{0})
    (hL : ProjectiveSpaceComparisonLocalizationStatement) :
    ProjectiveSpaceModuleDirectImageComparisonStatement := by
  intro Y _ _ n F hF
  refine hL Y n F fun U hU => ?_
  have : IsAffine (Over.mk (U.ι ≫ Y.hom)).left := hU
  have : IsReduced (Over.mk (U.ι ≫ Y.hom)).left := inferInstanceAs (IsReduced U.toScheme)
  have : LocallyOfFiniteType (Over.mk (U.ι ≫ Y.hom)).hom :=
    show LocallyOfFiniteType (U.ι ≫ Y.hom) from inferInstance
  have : IsLocallyNoetherian (projectiveSpaceOver n U) :=
    isLocallyNoetherian_complexProjectiveSpace (Over.mk (U.ι ≫ Y.hom)) n
  have := hF
  have hF' : ((Scheme.Modules.pullback (projectiveSpaceOverMap n U.ι)).obj F).IsCoherent :=
    isCoherent_pullback _ F
  exact isIso_app_of_isCoherent_of_isAffine (Over.mk (U.ι ≫ Y.hom)) n hI hII hIII hIV _ hF'

end Reduction

end Langlands.Cohomology.ArtinComparison
