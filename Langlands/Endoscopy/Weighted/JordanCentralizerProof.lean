import Langlands.Endoscopy.Weighted.JordanCentralizer
import Langlands.Endoscopy.Weighted.JordanLogarithmProof
import Langlands.Endoscopy.Weighted.TwistedJordanProof
import Langlands.Endoscopy.Weighted.FixedNeutralPoints
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Comparing the neutral subgroups by density of local points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

universe u v w

namespace JordanCentralizer

variable {F : Type u} [Field F]
  {A C D G : GroupScheme (Spec (CommRingCat.of F))}

private theorem point_comp (a : A ⟶ D) (k : D ⟶ G) (x : rationalPoints A) :
    rationalPoints.map (a ≫ k) x = rationalPoints.map k (rationalPoints.map a x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

private theorem point_fixed {β : Aut G} {a : A ⟶ G}
    (ha : (endomorphismFixedSubgroup β.asIso.hom).IsRepresentedBy a)
    (x : rationalPoints G) : rationalPoints.map β.asIso.hom x = x ↔
      ∃ y, rationalPoints.map a y = x := by
  change x ≫ β.asIso.hom.hom.hom = x ↔ _
  rw [← mem_endomorphismFixedSubgroup, ← ha.2]
  exact SubgroupFunctor.mem_range

private theorem point_stabilizer [IsAffineHom D.X.hom] {Y : Additive (lieKernel D F)} {c : C ⟶ D}
    (hc : (Lie.elementCentralizer D Y.toMul).IsRepresentedBy c) (x : rationalPoints D) :
    letI := rationalAdjointAction D
    x ∈ MulAction.stabilizer (rationalPoints D) Y ↔ ∃ y, rationalPoints.map c y = x := by
  let := rationalAdjointAction D
  have hi : lieKernelMapLinear D (Algebra.ofId (CommRingCat.of F) F) Y = Y := by
    exact congrArg Additive.ofMul (lieKernelMap_id D Y.toMul)
  have h := Lie.mem_elementCentralizer_adjoint_iff (A := F) D Y.toMul
    (AffineWeil.sectionsCoeffEquiv F D x)
  rw [← hc.2, SubgroupFunctor.mem_range, show Additive.ofMul Y.toMul = Y from rfl, hi] at h
  rw [MulAction.mem_stabilizer_iff]
  change adjoint D F (AffineWeil.sectionsCoeffEquiv F D x) Y = Y ↔ _
  rw [← h]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨(AffineWeil.sectionsCoeffEquiv F C).symm z, ?_⟩
    apply (AffineWeil.sectionsCoeffEquiv F D).injective
    rw [AffineWeil.sectionsCoeffEquiv_target, MulEquiv.apply_symm_apply, hz]
  · rintro ⟨z, rfl⟩
    exact ⟨AffineWeil.sectionsCoeffEquiv F C z, (AffineWeil.sectionsCoeffEquiv_target F C c z).symm⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem range_le [Smooth A.X.hom] [IsAffineHom A.X.hom] [ConnectedSpace A.X.left]
    {f : A ⟶ G} {c : C ⟶ G} (hc : IsClosedSubgroup c)
    (h : ∀ x, ∃ y, rationalPoints.map c y = rationalPoints.map f x) :
    SubgroupFunctor.range f ≤ SubgroupFunctor.range c := by
  apply SubgroupFunctor.range_le_of_localField_points hc
  intro z hz
  obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hz
  exact SubgroupFunctor.mem_range.mpr (h x)

private theorem neutral_le [Smooth A.X.hom] [IsAffineHom A.X.hom] [ConnectedSpace A.X.left]
    [Smooth C.X.hom] [IsAffineHom C.X.hom] {f : A ⟶ G} {c : C ⟶ G} (hc : IsClosedSubgroup c)
    (h : ∀ x, ∃ y, rationalPoints.map c y = rationalPoints.map f x) :
    SubgroupFunctor.range f ≤ SubgroupFunctor.range (identityComponentι C ≫ c) := by
  have hl := range_le hc h
  have hr : (SubgroupFunctor.range c).IsRepresentedBy c := ⟨hc.mono_overHom, rfl⟩
  let a := IdentityComponent.factor C (hr.factorHom f hl)
  have ha : a ≫ identityComponentι C ≫ c = f := by
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι, hr.factorHom_comp]
  intro T x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  refine SubgroupFunctor.mem_range.mpr ⟨y ≫ a.hom.hom, ?_⟩
  rw [Category.assoc, ← Grp.comp_hom_hom, ha]

private theorem points_neutral [CharZero F] [Smooth A.X.hom] [IsAffineHom A.X.hom]
    [ConnectedSpace A.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {α : Aut G} {k : D ⟶ G} (hk : IsConnectedFixed α k) {f : A ⟶ G}
    (h : ∀ x, rationalPoints.map α.asIso.hom (rationalPoints.map f x) = rationalPoints.map f x)
    (x : rationalPoints A) : ∃ d, rationalPoints.map k d = rationalPoints.map f x := by
  obtain ⟨C, c, hc, hcl, _, _⟩ := exists_smooth_fixed α.asIso
  have hl : SubgroupFunctor.range f ≤ SubgroupFunctor.range c :=
    range_le hcl (fun y => (point_fixed (β := α) hc _).mp (h y))
  rw [hc.2] at hl
  have he : f.hom.hom ≫ α.asIso.hom.hom.hom = f.hom.hom := by
    apply (mem_endomorphismFixedSubgroup _ _).mp
    exact hl _ (SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩)
  exact hk.exists_eq_of_connected (P := A.X) f.hom.hom he η[A.X] (IsMonHom.one_hom _) x

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem map_neutral [Smooth C.X.hom] [IsAffineHom C.X.hom] [ConnectedSpace C.X.left]
    {f : A ⟶ G} {c : C ⟶ D} {k : D ⟶ G} {S : Subgroup (rationalPoints D)}
    (he : SubgroupFunctor.range f = SubgroupFunctor.range (identityComponentι C ≫ c ≫ k))
    (hs : ∀ x, x ∈ S ↔ ∃ y, rationalPoints.map c y = x) :
    (rationalPoints.map f).range = S.map (rationalPoints.map k) := by
  have he' (x : rationalPoints G) : (∃ y, rationalPoints.map f y = x) ↔
      ∃ y, rationalPoints.map (identityComponentι C ≫ c ≫ k) y = x := by
    change x ∈ (SubgroupFunctor.range f).carrier _ ↔ _
    rw [he]
    exact SubgroupFunctor.mem_range
  ext x
  rw [MonoidHom.mem_range, he']
  constructor
  · rintro ⟨y, rfl⟩
    rw [point_comp, point_comp]
    exact ⟨_, (hs _).mpr ⟨_, rfl⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, rfl⟩ := (hs z).mp hz
    refine ⟨rationalPoints.map (IdentityComponent.factor C (𝟙 C)) y, ?_⟩
    rw [← point_comp, ← Category.assoc, IdentityComponent.factor_identityComponentι,
      Category.id_comp, point_comp]

end JordanCentralizer

open JordanCentralizer

set_option maxHeartbeats 850000 in
/-- Equality of the neutral subgroup functors from the logarithm criterion. -/
theorem jordanCentralizerOfLogarithm (hlog : JordanLogarithmStatement.{u, v, w}) :
    JordanCentralizerStatement.{u, v, w} := by
  intro F _ _ _ _ _ G hG
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : Smooth G.X.hom := hG.smooth
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  intro hb X H _ _ _ _ B i j r δ ξ g hj α β hα hβ D hD k hk
  let : IsAffineHom D.X.hom := hD.isAffineHom
  let : Smooth D.X.hom := hD.smooth
  let := rationalAdjointAction D
  intro Y hY
  obtain ⟨hkc, _, _, _, _, _, hstab⟩ := (hlog F G hG hb B i j r δ ξ g hj α hα).2.2 D k hk
  have hfix (x : rationalPoints D) : x ∈ MulAction.stabilizer (rationalPoints D) Y ↔
      rationalPoints.map β.asIso.hom (rationalPoints.map k x) = rationalPoints.map k x := by
    rw [hβ, ← B.mem_centralizer_iff_ad_eq]
    exact (hstab Y hY).2.2 x
  have hZA := exists_smooth_fixed β.asIso
  have hWC : HasSmoothClosedPresentation (Lie.elementCentralizer D Y.toMul) := by
    obtain ⟨C, c, hc, hcl⟩ := Lie.elementCentralizer_isClosedRepresentable D Y.toMul
    exact ⟨C, c, hc, hcl, affineCartierSmooth F C hcl.isAffineHom hcl.locallyOfFiniteType,
      hcl.isAffineHom⟩
  refine ⟨hZA, hWC, ?_⟩
  intro A C _ _ _ _ a c ha hc
  obtain ⟨_, _, ha', hclA, _, _⟩ := hZA
  obtain ⟨_, _, hc', hclC, _, _⟩ := hWC
  have hca := ha.isClosedSubgroup ha' hclA
  have hcc := hc.isClosedSubgroup hc' hclC
  let f := identityComponentι A ≫ a
  let l := identityComponentι C ≫ c ≫ k
  have hf (x) : rationalPoints.map β.asIso.hom (rationalPoints.map f x) = rationalPoints.map f x :=
    (point_fixed (β := β) ha _).mpr ⟨_, (point_comp (identityComponentι A) a x).symm⟩
  have he : SubgroupFunctor.range f = SubgroupFunctor.range l := by
    apply le_antisymm
    · apply neutral_le (hcc.comp hkc)
      have hsub (y) : rationalPoints.map α.asIso.hom (rationalPoints.map f y) = rationalPoints.map f y := by
        rw [hα, ← B.mem_centralizer_iff_ad_eq]
        refine ((((twistedJordan _ (residueChar_prime F) B i j r).2 δ ξ g hj).2.2.1 _).mp ?_).1
        rw [B.mem_centralizer_iff_ad_eq, ← hβ]
        exact hf y
      intro x
      obtain ⟨d, hd⟩ := points_neutral hk hsub x
      have hm := (hfix d).mpr (by rw [hd]; exact hf x)
      obtain ⟨y, hy⟩ := (point_stabilizer hc d).mp hm
      exact ⟨y, by rw [point_comp, hy, hd]⟩
    · apply neutral_le hca
      intro y
      apply (point_fixed (β := β) ha _).mp
      dsimp only [l]
      rw [point_comp, point_comp, ← hfix]
      exact (point_stabilizer hc _).mpr ⟨_, rfl⟩
  exact ⟨he, fun _ => map_neutral he (point_stabilizer hc)⟩

/-- The twisted point and its logarithm have the same neutral centralizer. -/
theorem jordanCentralizer : JordanCentralizerStatement.{u, v, w} :=
  jordanCentralizerOfLogarithm jordanLogarithm

end Langlands.Endoscopy.Weighted
