import Langlands.Endoscopy.Weighted.FacetChamberHeights
import Langlands.Endoscopy.Weighted.FacetRationalDirection
import Langlands.Endoscopy.Weighted.FacetApartmentDescent
import Langlands.Endoscopy.Weighted.FacetNestedChart
import Langlands.Endoscopy.Weighted.FacetChartHeightProof
import Langlands.Endoscopy.Weighted.LocalChamberWall

/-! # The chamber dictionary of the rational parabolics with a given Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GMFamily
open scoped CategoryTheory.MonObj ValuativeRel RealInnerProductSpace

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {t : Transport R k} {v₀ : ToralPoint D ℚ} {I : Set D.I} {W : Words I}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace Inherited

variable (Y : Inherited t S W v₀ e P)

include Y in
/-- A root of `G` vanishes at a regular point of the central flat of `S` exactly when it is a
root of `S`. -/
theorem inner_eq_zero_iff_of_isRegular {p : t.flat e ∅}
    (hp : IsRegular (t.rootVectors e R) (t.inside e S) p) {a : D.I} (ha : a ∈ R) :
    ⟪t.rootVector e a, p⟫ = 0 ↔ a ∈ S := by
  constructor
  · intro h0
    let Q := Y.parabolics.chart 0
    have hw := Y.levi.pairing_mem_flat Y.realizes e Q
    have hμ : t.flatDirection e hw ∈ t.inside e S := by
      rw [t.mem_inside_iff e]
      intro b hb
      rw [Transport.inner_flatDirection]
      exact_mod_cast (Y.levi.pairing_root_eq_zero_iff Q (Y.sub hb)).mpr hb
    have hz : ⟪t.rootVector e a, t.flatDirection e hw⟫ = 0 := by
      by_cases hr : t.rootVector e a = 0
      · rw [hr, inner_zero_left]
      · have hmem : t.rootVector e a ∈ t.rootVectors e R :=
          (t.mem_rootVectors e).mpr ⟨hr, a, ha, rfl⟩
        have hres : restrictedRoot (t.inside e S) (t.rootVector e a) = 0 := by
          by_contra hne
          exact hp.2 _ hmem hne h0
        exact (restrictedRoot_eq_zero_iff_forall_inner _ _).mp hres _ hμ
    rw [Transport.inner_flatDirection] at hz
    exact (Y.levi.pairing_root_eq_zero_iff Q ha).mp (by exact_mod_cast hz)
  · intro haS
    exact (t.mem_inside_iff e S p).mp hp.1 a haS

/-- **Surjectivity of the chamber map**: every chamber of the root vectors of `G` on the central
flat of `S` is the chamber of a rational parabolic with Levi `M`. -/
theorem chamberMap_surjective : Function.Surjective Y.chamberMap := by
  rintro ⟨Q, hQ⟩
  obtain ⟨p, hp, rfl⟩ := mem_parabolics_iff.mp hQ
  have hzero : ∀ a ∈ R, (t.integralDirection e p (D.datum.root a) = 0 ↔ a ∈ S) := fun a ha => by
    rw [t.integralDirection_root_eq_zero_iff]
    exact Y.inner_eq_zero_iff_of_isRegular hp ha
  obtain ⟨ψ, hψ⟩ := Y.realizes.exists_inApartment (t.integralDirection e p)
    (t.integralDirection_weight e p)
  obtain ⟨ψ₀, hψ₀, -, hc₀⟩ := Y.levi.exists_cocharacter (Y.parabolics.chart 0)
  have hrep : (Dynamic.centralizer ψ).IsRepresentedBy Y.i := by
    refine ⟨Y.levi.closed.mono_overHom, ?_⟩
    rw [← hc₀]
    exact (hψ.centralizer_eq hψ₀ fun a ha => by
      rw [hzero a ha, Y.levi.pairing_root_eq_zero_iff _ ha]).symm
  let N := fixedLeviParabolicModel Y.C.redG ψ hrep
  obtain ⟨b, hb⟩ := Y.parabolics.complete N.P N.p N.l N.parabolic N.levi N.comp
  obtain ⟨ψb, hψb, hrepb, -⟩ := Y.levi.exists_cocharacter (Y.parabolics.chart b)
  have hpar : Dynamic.parabolic ψb = Dynamic.parabolic ψ := by
    rw [← hrepb.2, hb, N.parabolic_rep.2]
  have hsign := (hψb.parabolic_eq_iff hψ).mp hpar
  have hw := t.symm_realDirection_integralDirection_mem_flat e p
  refine ⟨b, Subtype.ext ?_⟩
  change Y.chamberOf (Y.parabolics.chart b) = posSet (t.rootVectors e R) p
  have h1 : Y.chamberOf (Y.parabolics.chart b) =
      posSet (t.rootVectors e R) (t.flatDirection e hw) := by
    apply Finset.Subset.antisymm
    · rw [chamberOf, Transport.posSet_flatDirection_subset_iff Y.C.neg_mem_roots]
      exact fun a ha h => (hsign a ha).mpr h
    · rw [chamberOf, Transport.posSet_flatDirection_subset_iff Y.C.neg_mem_roots]
      exact fun a ha h => (hsign a ha).mp h
  rw [h1, Transport.posSet_flatDirection, t.posSet_rootVectors e R]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, t.integralDirection_root_pos_iff]

variable {N : ℕ}

include Y in
/-- **The parabolic of a point of the central flat.** Given the rational parabolics of the
faces (`FaceParabolicStatement`), for every point `z` of the central flat of `S` there is a
rational parabolic of `Y` whose Levi roots vanish at `z` and whose root vectors outside the Levi
are positive at `z`. If no root vector is positive at `z`, this is the whole group `Y.top`. -/
theorem exists_parabolic_of_point (h3 : FaceParabolicStatement.{i,x,y,r,u,v})
    (hN : WaldspurgerGood N (ringChar k)) (hX : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (hv₀ : t.Position v₀) {z : t.flat e ∅} (hz : z ∈ t.inside e S) :
    ∃ (T q : Set D.I) (_ : Y.Parabolic T q), (∀ a ∈ T, ⟪t.rootVector e a, z⟫ = 0) ∧
      t.rootVectors e (q \ T) ⊆ posSet (t.rootVectors e R) z := by
  have hc := chartHeightStatement.{i,x,y,r,u,v} hN hX he hv₀ Y
  by_cases hne : posSet (t.rootVectors e R) z = ∅
  · refine ⟨R, R, Y.top hc, fun a ha => ?_, ?_⟩
    · rcases lt_trichotomy ⟪t.rootVector e a, z⟫ 0 with hlt | heq | hgt
      · obtain ⟨b, hb, hba⟩ := Y.C.neg_mem_roots a ha
        have hb' : 0 < ⟪t.rootVector e b, z⟫ := by
          rw [t.rootVector_neg e hba, inner_neg_left]
          linarith
        have hmem : t.rootVector e b ∈ posSet (t.rootVectors e R) z := by
          refine mem_posSet_iff.mpr ⟨(t.mem_rootVectors e).mpr ⟨?_, b, hb, rfl⟩, hb'⟩
          intro h0
          rw [h0, inner_zero_left] at hb'
          exact lt_irrefl _ hb'
        rw [hne] at hmem
        exact absurd hmem (Finset.notMem_empty _)
      · exact heq
      · have hmem : t.rootVector e a ∈ posSet (t.rootVectors e R) z := by
          refine mem_posSet_iff.mpr ⟨(t.mem_rootVectors e).mpr ⟨?_, a, ha, rfl⟩, hgt⟩
          intro h0
          rw [h0, inner_zero_left] at hgt
          exact lt_irrefl _ hgt
        rw [hne] at hmem
        exact absurd hmem (Finset.notMem_empty _)
    · intro α hα
      obtain ⟨-, a, ha, -⟩ := (t.mem_rootVectors e).mp hα
      exact absurd ha.2 (by simpa using ha.1)
  · obtain ⟨J⟩ := h3 hN hX he hv₀ Y (Y.top hc) z hz hne
    refine ⟨_, _, J, fun a ha => ha.2, ?_⟩
    rw [rootVectors_faceRoots_diff t e z, Set.sdiff_self]
    intro α hα
    rcases (@Finset.mem_union _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp hα with
      h | h
    · obtain ⟨-, a, ha, -⟩ := (t.mem_rootVectors e).mp h
      exact absurd ha (Set.notMem_empty a)
    · exact h

/-- **The chamber dictionary**: the bijection between the rational parabolics of `Y` with Levi
`M` and the chambers of the root vectors of `G` on the central flat of `S`, sending a parabolic
to its chamber `Y.chamberMap b`. -/
def chamberEquiv :
    Fin (Y.parabolics.n + 1) ≃ GMFamily.parabolics (t.rootVectors e R) (t.inside e S) :=
  Equiv.ofBijective Y.chamberMap ⟨Y.chamberMap_injective, Y.chamberMap_surjective⟩

theorem chamberEquiv_apply (b : Fin (Y.parabolics.n + 1)) : Y.chamberEquiv b = Y.chamberMap b :=
  rfl

/-- Every rational parabolic of `Y` has the face data of the chamber dictionary. -/
theorem faceData_chamberEquiv (he : t.Invariant e) {T q : Set D.I} (J : Y.Parabolic T q) :
    J.FaceData Y.chamberEquiv :=
  J.faceData Y.chamberEquiv Y.chamberEquiv_apply he

/-- **Adjacent chamber heights differ along the wall normal.** Given the rational parabolics
of the faces, for two chambers `p`, `p'` adjacent along `v` the difference of the negative
chamber heights at every point lies on the line through `v`. -/
theorem neg_chamberHeights_sub_mem_span (h3 : FaceParabolicStatement.{i,x,y,r,u,v})
    (hN : WaldspurgerGood N (ringChar k)) (hX : Module.finrank ℤ D.X ≤ N)
    (he : t.Invariant e) (hv₀ : t.Position v₀)
    {p p' : Finset (t.flat e ∅)} (hp : p ∈ GMFamily.parabolics (t.rootVectors e R) (t.inside e S))
    (hp' : p' ∈ GMFamily.parabolics (t.rootVectors e R) (t.inside e S)) {v : t.inside e S}
    (hv : IsAdjacentAlong (t.rootVectors e R) (t.inside e S) p p' v) (g : rationalPoints Y.C.G) :
    (-Y.chamberHeights Y.chamberEquiv g) p - (-Y.chamberHeights Y.chamberEquiv g) p' ∈
      Submodule.span ℝ {v} := by
  classical
  obtain ⟨W⟩ := ChamberWall.nonempty hp hp' hv
  obtain ⟨T, q, J, hT, hJq⟩ :=
    Y.exists_parabolic_of_point h3 hN hX he hv₀ W.point.property
  have hJ := J.faceData Y.chamberEquiv Y.chamberEquiv_apply he
  set b := Y.chamberEquiv.symm ⟨p, hp⟩ with hb_def
  set b' := Y.chamberEquiv.symm ⟨p', hp'⟩ with hb'_def
  have hb : (Y.chamberEquiv b).val = p := by rw [hb_def, Equiv.apply_symm_apply]
  have hb' : (Y.chamberEquiv b').val = p' := by rw [hb'_def, Equiv.apply_symm_apply]
  have hbJ : SubgroupFunctor.range (Y.parabolics.chart b).p ≤ SubgroupFunctor.range J.Q.p :=
    (hJ.chamber b).mpr (by rw [hb]; exact hJq.trans W.left)
  have hb'J : SubgroupFunctor.range (Y.parabolics.chart b').p ≤ SubgroupFunctor.range J.Q.p :=
    (hJ.chamber b').mpr (by rw [hb']; exact hJq.trans W.right)
  have hd := Submodule.sub_mem _ (hJ.height ⟨b', hb'J⟩ g) (hJ.height ⟨b, hbJ⟩ g)
  have hP : (-Y.chamberHeights Y.chamberEquiv g) p = -Y.coord ((Y.parabolics.chart b).height g) := by
    simp only [Pi.neg_apply, chamberHeights, dif_pos hp, b]
  have hP' : (-Y.chamberHeights Y.chamberEquiv g) p' =
      -Y.coord ((Y.parabolics.chart b').height g) := by
    simp only [Pi.neg_apply, chamberHeights, dif_pos hp', b']
  rw [hP, hP', ← Submodule.orthogonal_orthogonal (Submodule.span ℝ {v}), Submodule.mem_orthogonal]
  intro x hx
  have hxv : ⟪v, x⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx
  have hxT : (x : t.flat e ∅).val ∈ t.flat e T := by
    change (x : t.flat e ∅) ∈ t.inside e T
    rw [t.mem_inside_iff e]
    intro a ha
    by_cases h0 : t.rootVector e a = 0
    · rw [h0, inner_zero_left]
    have hmem : t.rootVector e a ∈ t.rootVectors e R :=
      (t.mem_rootVectors e).mpr ⟨h0, a, J.sub ha, rfl⟩
    obtain ⟨s, hs⟩ := (W.zero _ hmem).mp (hT a ha)
    rw [← inner_restrictedRoot_subtype, hs]
    simp only [Submodule.coe_inner] at hxv
    simp [inner_smul_left, hxv]
  simp only [Submodule.coe_inner, Submodule.coe_sub, Submodule.coe_neg, coord_val]
  have h0 := Submodule.inner_right_of_mem_orthogonal hxT hd
  rw [← neg_eq_zero, ← inner_neg_right] at h0
  convert h0 using 2
  abel

end Inherited

end Langlands.Endoscopy.Weighted.Facet
