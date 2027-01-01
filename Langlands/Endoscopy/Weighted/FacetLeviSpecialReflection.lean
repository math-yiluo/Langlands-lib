import Langlands.Endoscopy.Weighted.FacetRootReflection
import Langlands.Endoscopy.Weighted.FacetLeviInclusion
import Langlands.GroupScheme.RelativeLevi.ParabolicPointedLifting
import Langlands.GroupScheme.Rational.OriginalLeviCocharacter
import Langlands.GroupScheme.Rational.CentralizerRootSupport

/-! # Root reflections restrict to rational Levi subgroups -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R T : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {L : Chart T P} {s : T ⊆ R} {l : L.G ⟶ C.G}

namespace Chart

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem sectionsCoeffEquiv_map' {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (z : rationalPoints G) :
    AffineWeil.sectionsCoeffEquiv F H (rationalPoints.map f z) =
      AffineWeil.sectionsCoeffEquiv F G z ≫ f.hom.hom := by
  apply Over.OverMorphism.ext
  simp only [rationalPoints.map_apply, AffineWeil.sectionsCoeffEquiv_left, Over.comp_left]

/-- Along a monomorphism of chart groups, a rational point acts unipotently on the
rational Lie algebra when its image does. -/
theorem isNilpotent_adjoint_of_map (l : L.G ⟶ C.G) [Mono l.hom.hom] (g : rationalPoints L.G)
    (hg : IsNilpotent
      (adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G (rationalPoints.map l g)) - 1)) :
    IsNilpotent (adjoint L.G F (AffineWeil.sectionsCoeffEquiv F L.G g) - 1) := by
  obtain ⟨n, hn⟩ := hg
  refine ⟨n, ?_⟩
  rw [sectionsCoeffEquiv_map'] at hn
  set z := AffineWeil.sectionsCoeffEquiv F L.G g
  have hinj := Lie.targetMapLinear_injective l F
  have h1 : ∀ y, Lie.targetMapLinear l F ((adjoint L.G F z - 1) y) =
      (adjoint C.G F (z ≫ l.hom.hom) - 1) (Lie.targetMapLinear l F y) := by
    intro y
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub,
      SplitExistence.targetMapLinear_adjoint]
  have hm : ∀ m : ℕ, ∀ y, Lie.targetMapLinear l F (((adjoint L.G F z - 1) ^ m) y) =
      ((adjoint C.G F (z ≫ l.hom.hom) - 1) ^ m) (Lie.targetMapLinear l F y) := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h1]
  refine LinearMap.ext fun y => hinj ?_
  rw [hm, hn, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- A rational Levi subgroup `j` of a parabolic subgroup `p` of `C.G`, with `j ≫ p = l`, is the
centralizer of a cocharacter `ζ` of any maximal split torus `a'` of `L.G`, and `ζ` is central
in `L.G`. -/
theorem exists_leviCocharacter
    (hlevi : ∃ (Q : GroupScheme (Spec (CommRingCat.of F))) (p : Q ⟶ C.G) (j : L.G ⟶ Q),
      IsParabolicSubgroup p ∧ IsRationalLeviSubgroup j ∧ j ≫ p = l)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {a' : S.toGrp ⟶ L.G}
    (hmax' : IsMaximalSplitTorus a') :
    ∃ ζ : cocharacterLattice S, IsCentral (CommGroupScheme.groupHom ζ ≫ a') ∧
      Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ a' ≫ l) = SubgroupFunctor.range l := by
  obtain ⟨Q, p, j, hp, hj, hjp⟩ := hlevi
  have _ : IsAffineHom L.G.X.hom := L.redG.isAffineHom
  obtain ⟨χ, hχ⟩ := hp.exists_internal_dynamicCocharacter C.redG
  obtain ⟨ψ, hψc, hψP⟩ := hj.exists_centralCocharacter_of_dynamicParabolic C.redG (χ ≫ p) hχ
  have hcent := hj.centralizer_eq_of_dynamicParabolic C.redG ψ hψP
  rw [hjp] at hcent
  have hcomm : ∀ (U : Over (Spec (CommRingCat.of F)))
      (x : U ⟶ (Gm (Spec (CommRingCat.of F))).toGrp.X) (y : U ⟶ S.X),
      Commute (x ≫ ψ.hom.hom) (y ≫ a'.hom.hom) := by
    intro U x y
    have h := hψc U x U (𝟙 U) (y ≫ a'.hom.hom)
    rwa [Category.id_comp] at h
  obtain ⟨f, hf⟩ := hmax'.exists_factor_of_commute isSplitTorus_gm ψ hcomm
  refine ⟨Additive.ofMul f, ?_, ?_⟩
  · change IsCentral (f ≫ a')
    rw [hf]
    exact hψc
  · change Dynamic.centralizer (f ≫ a' ≫ l) = SubgroupFunctor.range l
    rw [← Category.assoc, hf, hcent]

/-- Under a chart restriction, the root fixers of a character `β` vanishing on a cocharacter
`ζ` whose centralizer is the image of `l` generate a subgroup inside the image of the
reflection subgroup of `L`. -/
theorem Restricts.closure_rootFixers_le (hl : C.Restricts L s l) {v : ToralPoint D ℚ}
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {a : S.toGrp ⟶ C.G}
    {ζ : cocharacterLattice S}
    (hcentζ : Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ a) = SubgroupFunctor.range l)
    {β : characterLattice S} (hβ : latticePairing S β ζ = 0) :
    Subgroup.closure (C.rootFixers v a β) ≤ (L.reflectionGroup v).map (rationalPoints.map l) := by
  have _ : IsClosedImmersion l.hom.hom.left := hl.closed
  have _ : Mono l.hom.hom := Over.mono_of_mono_left _
  rw [Subgroup.closure_le]
  intro g hg
  obtain ⟨h1, h2, h3⟩ := hg
  have hmem := h3 ζ hβ
  rw [hcentζ] at hmem
  obtain ⟨h, rfl⟩ := SubgroupFunctor.mem_range.1 hmem
  have hmap : rationalPoints.map l h = h ≫ l.hom.hom := rationalPoints.map_apply l h
  rw [← hmap] at h1 h2 ⊢
  have hgen : h ∈ {g : rationalPoints L.G | L.Fixes v g ∧
      IsNilpotent (adjoint L.G F (AffineWeil.sectionsCoeffEquiv F L.G g) - 1)} :=
    ⟨hl.fixes_of_map h1, isNilpotent_adjoint_of_map l h h2⟩
  exact Subgroup.mem_map_of_mem _ (Subgroup.subset_closure hgen)

/-- Reflection data for `a = a' ≫ l` whose representatives come from the reflection subgroup
of `L` give reflection data for `a'` with representatives in that subgroup. -/
theorem exists_reflectionData_of_map [Mono l.hom.hom] {v : ToralPoint D ℚ}
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {a' : S.toGrp ⟶ L.G} {a : S.toGrp ⟶ C.G}
    (ha : a' ≫ l = a) [IsAffineHom C.G.X.hom] [IsAffineHom L.G.X.hom]
    [Mono a.hom.hom.left] [Mono a'.hom.hom.left] (Dr : RelativeRootReflectionData a)
    (hroots : ∀ β ∈ relativeRoots a', β ∈ relativeRoots a)
    (hrep : ∀ β : relativeRoots a', ∃ n ∈ L.reflectionGroup v, rationalPoints.map l n =
      (Dr.representative ⟨β.1, hroots β.1 β.2⟩ : rationalPoints C.G)) :
    ∃ Dr' : RelativeRootReflectionData a',
      ∀ β, (Dr'.representative β : rationalPoints L.G) ∈ L.reflectionGroup v := by
  choose n hnrefl hnmap using hrep
  have hnorm : ∀ β : relativeRoots a', ∃ σ : S ≅ S, IsNormalizingPoint a' (n β) σ ∧
      IsNormalizingPoint a (Dr.representative ⟨β.1, hroots β.1 β.2⟩ : rationalPoints C.G) σ := by
    intro β
    obtain ⟨σ, hσ⟩ := (Dr.representative ⟨β.1, hroots β.1 β.2⟩).2
    refine ⟨σ, IsNormalizingPoint.of_comp l ?_, hσ⟩
    have hmap : n β ≫ l.hom.hom = rationalPoints.map l (n β) :=
      (rationalPoints.map_apply l (n β)).symm
    rw [ha, hmap, hnmap β]
    exact hσ
  choose σ hσ' hσ using hnorm
  let rep : relativeRoots a' → normalizerPoints a' := fun β => ⟨n β, σ β, hσ' β⟩
  have hact : ∀ (β : relativeRoots a') (χ : characterLattice S), weylAction a' (rep β) χ =
      χ - latticePairing S χ (Dr.coroot ⟨β.1, hroots β.1 β.2⟩) • β.1 := by
    intro β χ
    have h1 : weylAction a' (rep β) χ = (σ β).inv ≫ χ :=
      weylAction_eq a' (n := rep β) (σ := σ β) (hσ' β) χ
    have h2 : weylAction a (Dr.representative ⟨β.1, hroots β.1 β.2⟩) χ = (σ β).inv ≫ χ :=
      weylAction_eq a (n := Dr.representative ⟨β.1, hroots β.1 β.2⟩) (σ := σ β) (hσ β) χ
    rw [h1, ← h2]
    exact Dr.action ⟨β.1, hroots β.1 β.2⟩ χ
  let Dr' : RelativeRootReflectionData a' :=
    { coroot := fun β => Dr.coroot ⟨β.1, hroots β.1 β.2⟩
      representative := rep
      pair_self := fun β => Dr.pair_self ⟨β.1, hroots β.1 β.2⟩
      action := hact }
  refine ⟨Dr', fun β => ?_⟩
  change n β ∈ L.reflectionGroup v
  exact hnrefl β

/-- **Root reflections restrict to a rational Levi chart.** Let `l` restrict the chart `C`
to the chart `L` of a rational Levi subgroup of a parabolic subgroup, and let `a'` be a
maximal split torus of `L.G` in the chart apartment of `L`, with image `a = a' ≫ l`. If
`C` has root reflections at `v` for `a`, then the position `v` is special for `L`. -/
theorem Restricts.special_of_rootReflections (hl : C.Restricts L s l)
    (hlevi : ∃ (Q : GroupScheme (Spec (CommRingCat.of F))) (p : Q ⟶ C.G) (j : L.G ⟶ Q),
      IsParabolicSubgroup p ∧ IsRationalLeviSubgroup j ∧ j ≫ p = l)
    {v : ToralPoint D ℚ} {S : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom S.toGrp.X.hom] {a' : S.toGrp ⟶ L.G} {a : S.toGrp ⟶ C.G} (ha : a' ≫ l = a)
    (hmax' : IsMaximalSplitTorus a')
    (hsub' : ∀ t : GeometricLie.Points (SeparableClosure F) S.toGrp,
      ∃ b, t ≫ a'.hom.hom = L.point b)
    [IsAffineHom C.G.X.hom] [Mono a.hom.hom.left]
    (hR : C.RootReflections v a) : L.Special v := by
  have _ : IsClosedImmersion l.hom.hom.left := hl.closed
  have _ : Mono l.hom.hom := Over.mono_of_mono_left _
  have _ : Mono a'.hom.hom.left := hmax'.isSplitSubtorus.mono
  have _ : IsAffineHom L.G.X.hom := L.redG.isAffineHom
  have _ : Smooth L.G.X.hom := L.redG.smooth
  obtain ⟨ζ, hψc', hcentζ⟩ := exists_leviCocharacter hlevi hmax'
  rw [ha] at hcentζ
  have horth : ∀ β ∈ relativeRoots a', latticePairing S β ζ = 0 := by
    intro β hβ
    rw [latticePairing_apply, root_restrict_eq_zero_of_isCentral a' ζ isSplitTorus_gm hψc' hβ,
      map_zero]
  have hroots : ∀ β ∈ relativeRoots a', β ∈ relativeRoots a := by
    intro β hβ
    have h := roots_subset_comp l a' hβ
    rw [ha] at h
    exact h
  obtain ⟨Dr, hDr⟩ := hR
  obtain ⟨Dr', hDr'⟩ := exists_reflectionData_of_map (v := v) ha Dr hroots fun β =>
    Subgroup.mem_map.1 (hl.closure_rootFixers_le hcentζ (horth β.1 β.2)
      (hDr ⟨β.1, hroots β.1 β.2⟩))
  exact L.special_of_reflectionData v hmax' hsub' Dr' hDr'

end Chart

end Langlands.Endoscopy.Weighted.Facet
