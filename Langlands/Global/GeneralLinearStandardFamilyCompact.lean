import Langlands.Global.GeneralLinearStandardParabolicFamily
import Langlands.Global.AdelicBlockEisensteinGeometry
import Langlands.Global.AdelicBlockCompactProjection
import Langlands.Global.InfinitePlaceLeviIwasawaBaseChange
import Langlands.Global.MaximalCompactProduct

/-! # The standard compact subgroup for the standard parabolic family of `GL_n`

The standard maximal compact subgroup `K = ∏_v K_v` of `GL_n(𝔸)` (orthogonal or unitary
matrices at the archimedean places, `GL_n(𝒪_v)` at the finite places), on the adelic points of
the group scheme `GL_n`, is an Iwasawa subgroup for every standard parabolic of
`GeneralLinearStandardFamily.family F n`, and it meets every standard Levi subgroup in a
maximal compact subgroup of that Levi. These are the compact-subgroup hypotheses of the general
results stated for a `StandardParabolicFamily`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearStandardFamily

open Langlands.GroupScheme AdelicGroupPoints GeneralLinearGroupPoints PrimitiveAdelicHeight
open Langlands.GeneralLinear (BlockShape)

private local instance standardFamilyCompactIsAffine (F : Type u) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance standardFamilyCompactLocallyOfFiniteType (F : Type u) [Field F] (n : ℕ) :
    LocallyOfFiniteType
      (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

section Indices

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)

omit [NumberField F] in
/-- Every standard index of the family is the index of a block shape. -/
theorem exists_blockIndex_eq
    (Q : StandardIndex F (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F))
      (family F n).i (family F n).ν) :
    ∃ B : BlockShape n, blockIndex F n B = Q := by
  have hQ : Q.1 ⊆ simpleRelativeRoots
      (GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F))
      (Aubert.General.RationalPointFamily.GL.upperCocharacter F n) := Q.2
  obtain ⟨B, hB, -⟩ := (generalLinearStandardParabolic F n
    (Aubert.General.RationalPointFamily.GL.upperCocharacter F n)
    (Aubert.General.RationalPointFamily.GL.upperCocharacter_generic F n)
    (Aubert.General.RationalPointFamily.GL.upperCocharacter_strictAnti F n)).2.2 Q.1 hQ
  exact ⟨B, Subtype.ext hB⟩

end Indices

section BlockCompact

variable (F : Type u) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)

omit [NumberField F] in
private theorem leviEmbedding_apply_mem {R : Type*} [CommRing R] (S : Set R) (h0 : (0 : R) ∈ S)
    (m : B.Levi R) (hm : ∀ i a b, (m i).val a b ∈ S) (a b : Fin n) :
    (B.leviEmbedding R m).val a b ∈ S := by
  change Matrix.blockDiagonal' (fun i => (m i).val) (B.indexEquiv.symm a)
    (B.indexEquiv.symm b) ∈ S
  rw [Matrix.blockDiagonal'_apply]
  split_ifs with h
  · exact hm _ _ _
  · exact h0

/-- A block diagonal finite adelic matrix whose blocks lie in the standard integral subgroups
lies in the standard integral subgroup. -/
theorem leviEmbedding_mem_standardIntegral
    (m : AdelicBlockParabolic.FiniteLevi F B)
    (hm : ∀ i, m i ∈ FiniteAdelicGL.standardIntegral F (B.size i)) :
    B.leviEmbedding (FiniteAdeleRing (𝓞 F) F) m ∈ FiniteAdelicGL.standardIntegral F n := by
  let S : Set (FiniteAdeleRing (𝓞 F) F) :=
    {x | ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), x v ∈ v.adicCompletionIntegers F}
  have h0 : (0 : FiniteAdeleRing (𝓞 F) F) ∈ S := fun v => by
    change (0 : v.adicCompletion F) ∈ v.adicCompletionIntegers F
    exact zero_mem _
  apply (FiniteAdelicGL.mem_standardIntegral F n _).mpr
  constructor
  · intro a b v
    exact leviEmbedding_apply_mem B S h0 m
      (fun i c d w => ((FiniteAdelicGL.mem_standardIntegral F _ _).mp (hm i)).1 c d w) a b v
  · intro a b v
    have hinv : (B.leviEmbedding (FiniteAdeleRing (𝓞 F) F) m)⁻¹ =
        B.leviEmbedding (FiniteAdeleRing (𝓞 F) F) m⁻¹ := (map_inv _ m).symm
    rw [hinv]
    exact leviEmbedding_apply_mem B S h0 m⁻¹
      (fun i c d w => ((FiniteAdelicGL.mem_standardIntegral F _ _).mp (hm i)).2 c d w) a b v

private theorem unitary_reindex_blockDiagonal {𝕜 : Type*} [RCLike 𝕜]
    (M : ∀ i : Fin B.length, Matrix (Fin (B.size i)) (Fin (B.size i)) 𝕜)
    (hM : ∀ i, M i ∈ Matrix.unitaryGroup (Fin (B.size i)) 𝕜) :
    Matrix.reindex B.indexEquiv B.indexEquiv (Matrix.blockDiagonal' M) ∈
      Matrix.unitaryGroup (Fin n) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
    Matrix.blockDiagonal'_conjTranspose]
  let e := Matrix.reindexRingEquiv 𝕜 B.indexEquiv
  change e (Matrix.blockDiagonal' M) * e (Matrix.blockDiagonal' fun i => (M i)ᴴ) = 1
  have h : (fun i => M i * (M i)ᴴ) = 1 := funext fun i =>
    (Matrix.mem_unitaryGroup_iff.mp (hM i))
  rw [← map_mul, ← Matrix.blockDiagonal'_mul, h, Matrix.blockDiagonal'_one, map_one]

omit [NumberField F] in
private theorem mapMatrix_leviEmbedding {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (m : B.Levi R) :
    φ.mapMatrix (B.leviEmbedding R m).val =
      Matrix.reindex B.indexEquiv B.indexEquiv
        (Matrix.blockDiagonal' (fun i => φ.mapMatrix (m i).val)) := by
  change Matrix.reindex B.indexEquiv B.indexEquiv
      ((Matrix.blockDiagonal' fun i => (m i).val).map φ) = _
  rw [Matrix.blockDiagonal'_map _ _ (map_zero φ)]
  rfl

omit [NumberField F] in
/-- A block diagonal archimedean matrix whose blocks are orthogonal or unitary at every place is
orthogonal or unitary at every place. -/
theorem leviEmbedding_mem_standardInfiniteCompact (m : AdelicBlockParabolic.InfiniteLevi F B)
    (hm : ∀ i, m i ∈ standardInfiniteCompact F (B.size i)) :
    B.leviEmbedding (InfiniteAdeleRing F) m ∈ standardInfiniteCompact F n := by
  refine (mem_standardInfiniteCompact_iff F n _).mpr ⟨fun v => ?_, fun v => ?_⟩
  · let φ := (realCoord v).comp (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom
    change φ.mapMatrix (B.leviEmbedding (InfiniteAdeleRing F) m).val ∈ _
    rw [mapMatrix_leviEmbedding B φ]
    exact unitary_reindex_blockDiagonal B _ fun i =>
      ((mem_standardInfiniteCompact_iff F (B.size i) (m i)).mp (hm i)).1 v
  · let φ := (complexCoord v).comp (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom
    change φ.mapMatrix (B.leviEmbedding (InfiniteAdeleRing F) m).val ∈ _
    rw [mapMatrix_leviEmbedding B φ]
    exact unitary_reindex_blockDiagonal B _ fun i =>
      ((mem_standardInfiniteCompact_iff F (B.size i) (m i)).mp (hm i)).2 v

/-- A block diagonal adelic matrix lies in the standard compact subgroup exactly when each of
its blocks lies in the standard compact subgroup of its size. -/
theorem leviEmbedding_mem_standardCompact_iff (m : AdelicBlockParabolic.FullLevi F B) :
    B.leviEmbedding (Adeles F) m ∈ standardCompact F n ↔
      ∀ i, m i ∈ standardCompact F (B.size i) := by
  constructor
  · intro h i
    have := AdelicBlockParabolic.leviProjection_mem_standardCompact B F
      (B.leviInParabolic (Adeles F) m) h i
    rwa [Langlands.GeneralLinear.BlockShape.leviProjection_section] at this
  · intro h
    apply (mem_standardCompact_iff F n _).mpr
    constructor
    · have hi := congrArg Subtype.val (AdelicBlockParabolic.infinite_leviInParabolic F B m)
      change AdelicGL.infinite F n (B.leviEmbedding (Adeles F) m) =
        B.leviEmbedding (InfiniteAdeleRing F) (AdelicBlockParabolic.leviInfinite F B m) at hi
      rw [hi]
      exact leviEmbedding_mem_standardInfiniteCompact F B _ fun i =>
        ((mem_standardCompact_iff F (B.size i) (m i)).mp (h i)).1
    · have hf := congrArg Subtype.val (AdelicBlockParabolic.finite_leviInParabolic F B m)
      change AdelicGL.finite F n (B.leviEmbedding (Adeles F) m) =
        B.leviEmbedding (FiniteAdeleRing (𝓞 F) F) (AdelicBlockParabolic.leviFinite F B m) at hf
      rw [hf]
      exact leviEmbedding_mem_standardIntegral F B _ fun i =>
        ((mem_standardCompact_iff F (B.size i) (m i)).mp (h i)).2

/-- The product of the standard compact subgroups of the blocks of `B`. -/
def standardLeviCompact : Subgroup (AdelicBlockParabolic.FullLevi F B) :=
  Subgroup.pi Set.univ fun i => standardCompact F (B.size i)

/-- The product of the standard compact subgroups of the blocks is a maximal compact subgroup
of the block Levi `∏ GL_{n_i}(𝔸)`. -/
theorem isMaximalCompact_standardLeviCompact :
    CompactIwasawa.IsMaximalCompact (standardLeviCompact F B) :=
  CompactIwasawa.isMaximalCompact_pi _ fun i => isMaximalCompact_standardCompact F (B.size i)

/-- The preimage of a maximal compact subgroup under a continuous surjective homomorphism is a
maximal compact subgroup, provided it is compact. -/
theorem isMaximalCompact_comap {X Y : Type*} [Group X] [TopologicalSpace X] [Group Y]
    [TopologicalSpace Y] (ψ : X →* Y) (hψ : Continuous ψ) (hsurj : Function.Surjective ψ)
    {D : Subgroup Y} (hD : CompactIwasawa.IsMaximalCompact D)
    (hc : IsCompact (D.comap ψ : Set X)) :
    CompactIwasawa.IsMaximalCompact (D.comap ψ) := by
  refine ⟨hc, fun L hL hle => le_antisymm (fun x hx => ?_) hle⟩
  have hLc : IsCompact (L.map ψ : Set Y) := by
    rw [Subgroup.coe_map]
    exact hL.image hψ
  have hsub : D ≤ L.map ψ := fun d hd =>
    (hsurj d).elim fun y hy => ⟨y, hle (show ψ y ∈ D from hy ▸ hd), hy⟩
  have hDL := hD.2 (L.map ψ) hLc hsub
  change ψ x ∈ D
  rw [← hDL]
  exact ⟨x, hx, rfl⟩

end BlockCompact

section Family

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "K" => AdelicBlockEisensteinGeometry.standardCompactPoints F n

/-- The standard compact subgroup is an Iwasawa subgroup for the standard parabolic of every
block shape. -/
theorem isIwasawaCompact_p_blockIndex (B : BlockShape n) :
    IsIwasawaCompact ((family F n).p (blockIndex F n B)) K := by
  refine ⟨(AdelicBlockEisensteinGeometry.isIwasawaCompact_blockParabolic F B).isCompact, ?_⟩
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨g, k, heq⟩ :=
    AdelicBlockScalarSections.exists_parabolic_mul_standardCompact F B (adelicHomeomorph F n x)
  have hy : (adelicHomeomorph F n).symm g.val ∈ (AdelicGroupPoints.map F _ GLG
      ((family F n).p (blockIndex F n B))).toMonoidHom.range := by
    refine (mem_range_map_p_blockIndex_iff B _).mpr ?_
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact g.property
  refine ⟨_, hy, (adelicHomeomorph F n).symm k.val, ?_, ?_⟩
  · change adelicHomeomorph F n ((adelicHomeomorph F n).symm k.val) ∈ standardCompact F n
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact k.property
  · apply (adelicHomeomorph F n).injective
    rw [map_mul, ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
    exact heq.symm

/-- The standard compact subgroup is an Iwasawa subgroup for every standard parabolic of the
family. -/
theorem isIwasawaCompact_p
    (Q : StandardIndex F GLG (family F n).i (family F n).ν) :
    IsIwasawaCompact ((family F n).p Q) K := by
  rcases exists_blockIndex_eq F n Q with ⟨B, rfl⟩
  exact isIwasawaCompact_p_blockIndex F n B

variable {F n}

/-- The adelic points of the standard Levi of a block shape, identified with the product
`∏ GL_{n_i}(𝔸)` of the blocks. -/
def leviPointsHom (B : BlockShape n) :
    AdelicGroupPoints F ((family F n).M (blockIndex F n B)) →*
      AdelicBlockParabolic.FullLevi F B :=
  (B.leviEquiv (Adeles F)).symm.toMonoidHom.comp
    (((adelicHomeomorph F n).toMonoidHom.comp (AdelicGroupPoints.map F _ GLG
      ((family F n).l (blockIndex F n B) ≫ (family F n).p (blockIndex F n B))).toMonoidHom).codRestrict
      (B.leviSubgroup (Adeles F))
      fun x => (mem_range_map_l_comp_p_blockIndex_iff B _).mp ⟨x, rfl⟩)

/-- The block diagonal matrix of `leviPointsHom B x` is the matrix of the image of `x` in
`GL_n(𝔸)`. -/
theorem leviEmbedding_leviPointsHom (B : BlockShape n)
    (x : AdelicGroupPoints F ((family F n).M (blockIndex F n B))) :
    B.leviEmbedding (Adeles F) (leviPointsHom B x) =
      adelicHomeomorph F n (AdelicGroupPoints.map F _ GLG
        ((family F n).l (blockIndex F n B) ≫ (family F n).p (blockIndex F n B)) x) := by
  have h := congrArg Subtype.val ((B.leviEquiv (Adeles F)).apply_symm_apply
    ⟨adelicHomeomorph F n (AdelicGroupPoints.map F _ GLG
      ((family F n).l (blockIndex F n B) ≫ (family F n).p (blockIndex F n B)) x),
      (mem_range_map_l_comp_p_blockIndex_iff B _).mp ⟨x, rfl⟩⟩)
  exact h

/-- The block homomorphism of the standard Levi is continuous. -/
theorem continuous_leviPointsHom (B : BlockShape n) : Continuous (leviPointsHom (F := F) B) :=
  (B.leviEquivContinuous (Adeles F)).symm.continuous.comp
    (((adelicHomeomorph F n).continuous.comp (AdelicGroupPoints.map F _ GLG
      ((family F n).l (blockIndex F n B) ≫ (family F n).p (blockIndex F n B))).continuous).subtype_mk _)

/-- Every tuple of blocks comes from a point of the standard Levi. -/
theorem surjective_leviPointsHom (B : BlockShape n) :
    Function.Surjective (leviPointsHom (F := F) B) := by
  intro m
  have hm : (adelicHomeomorph F n).symm (B.leviEmbedding (Adeles F) m) ∈
      (AdelicGroupPoints.map F _ GLG ((family F n).l (blockIndex F n B) ≫
        (family F n).p (blockIndex F n B))).toMonoidHom.range := by
    refine (mem_range_map_l_comp_p_blockIndex_iff B _).mpr ?_
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact ⟨m, rfl⟩
  refine hm.elim fun x hx => ⟨x, ?_⟩
  apply (B.leviEquiv (Adeles F)).injective
  apply Subtype.ext
  change B.leviEmbedding (Adeles F) (leviPointsHom B x) = B.leviEmbedding (Adeles F) m
  rw [leviEmbedding_leviPointsHom]
  exact (congrArg (adelicHomeomorph F n) hx).trans (ContinuousMulEquiv.apply_symm_apply _ _)

/-- The standard compact subgroup meets the standard Levi in the preimage of the product of the
standard compact subgroups of the blocks. -/
theorem comap_standardCompactPoints_eq (B : BlockShape n) :
    Subgroup.comap (AdelicGroupPoints.map F _ GLG
        ((family F n).l (blockIndex F n B) ≫ (family F n).p (blockIndex F n B))).toMonoidHom K =
      (standardLeviCompact F B).comap (leviPointsHom B) := by
  ext x
  change adelicHomeomorph F n (AdelicGroupPoints.map F _ GLG
      ((family F n).l (blockIndex F n B) ≫ (family F n).p (blockIndex F n B)) x) ∈
        standardCompact F n ↔
    leviPointsHom B x ∈ Subgroup.pi Set.univ fun i => standardCompact F (B.size i)
  rw [← leviEmbedding_leviPointsHom, leviEmbedding_mem_standardCompact_iff, Subgroup.mem_pi]
  simp only [Set.mem_univ, true_imp_iff]

variable (F n)

/-- The standard compact subgroup meets the standard Levi of a block shape in a maximal compact
subgroup. -/
theorem isMaximalCompactSubgroup_levi_blockIndex (B : BlockShape n) :
    IsMaximalCompactSubgroup F ((family F n).M (blockIndex F n B))
      (Subgroup.comap (AdelicGroupPoints.map F _ GLG
        ((family F n).l (blockIndex F n B) ≫ (family F n).p (blockIndex F n B))).toMonoidHom K) := by
  have : IsClosedImmersion
      ((family F n).l (blockIndex F n B) ≫ (family F n).p (blockIndex F n B)).hom.hom.left :=
    ((family F n).isCompatible (blockIndex F n B)).levi.isClosedSubgroup.comp
      ((family F n).isCompatible (blockIndex F n B)).parabolic.isClosedSubgroup
  have hc : IsCompact ((Subgroup.comap (AdelicGroupPoints.map F _ GLG
      ((family F n).l (blockIndex F n B) ≫ (family F n).p (blockIndex F n B))).toMonoidHom K :
        Subgroup _) : Set (AdelicGroupPoints F ((family F n).M (blockIndex F n B)))) :=
    (AdelicGroupPoints.isClosedEmbedding_map F _ GLG _).isCompact_preimage
      (AdelicBlockEisensteinGeometry.standardCompactPoints_isMaximalCompact F n).1
  rw [comap_standardCompactPoints_eq] at hc ⊢
  exact isMaximalCompact_comap _ (continuous_leviPointsHom B) (surjective_leviPointsHom B)
    (isMaximalCompact_standardLeviCompact F B) hc

/-- The standard compact subgroup meets every standard Levi of the family in a maximal compact
subgroup. -/
theorem isMaximalCompactSubgroup_levi
    (Q : StandardIndex F GLG (family F n).i (family F n).ν) :
    IsMaximalCompactSubgroup F ((family F n).M Q)
      (Subgroup.comap (AdelicGroupPoints.map F _ GLG ((family F n).l Q ≫ (family F n).p Q)).toMonoidHom K) := by
  rcases exists_blockIndex_eq F n Q with ⟨B, rfl⟩
  exact isMaximalCompactSubgroup_levi_blockIndex F n B

end Family

end Langlands.Global.GeneralLinearStandardFamily
