import Langlands.Endoscopy.MW.MatrixCentre
import Langlands.Endoscopy.MW.MatrixTripletProof
import Langlands.Endoscopy.MW.CentralClassProof
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation
import Langlands.GroupScheme.HomConjugacy
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness
import Langlands.Representation.Plancherel.TorusNormKernel.SplitCoordinates

/-! # Comparing the pinned and represented dual centers -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel.TorusNormKernel

namespace Langlands.Endoscopy.MW
open Ngo LocalDuality SimultaneousTransfer Parameter Nonstandard

namespace MatrixChart

private theorem centerCriterion (H : GroupScheme (Spec (CommRingCat.of ℂ)))
    (hH : IsConnectedReductive H) (x : rationalPoints H) :
    x ∈ (center H).carrier (Over.mk (𝟙 _)) ↔ ∀ y : rationalPoints H, Commute x y := by
  have : Smooth H.X.hom := hH.smooth
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : IsReduced H.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ H.X.hom
  constructor
  · intro hx y
    simpa only [Category.id_comp] using hx _ (𝟙 _) y
  · intro hx
    have he : (H.innerIso x).hom.hom.hom = 𝟙 H.X := by
      apply hom_ext_rationalPoints
      intro y
      rw [comp_innerIso_hom, constantPoint_self, (hx y).eq, mul_inv_cancel_right, Category.comp_id]
    intro T a y
    have hy := congrArg (fun f => y ≫ f) he
    change y ≫ (H.innerIso x).hom.hom.hom = y ≫ 𝟙 H.X at hy
    rw [comp_innerIso_hom, Category.comp_id, mul_inv_eq_iff_eq_mul] at hy
    have ha : a = (Over.homMk T.hom (by simp) : T ⟶ Over.mk (𝟙 _)) := by
      apply Over.OverMorphism.ext
      simpa using a.w
    rw [ha]
    exact hy

section Topology

private theorem continuous_split_iff {B : Type} [TopologicalSpace B]
    (T : GroupScheme (Spec (CommRingCat.of ℂ))) [IsAffine T.X.left] (ht : IsSplitTorus T)
    (f : B → rationalPoints T) :
    letI := rationalPointTopology ℂ T.X
    Continuous f ↔ ∀ χ : rationalCharacters T, Continuous (fun b => rationalCharacterEval χ (f b)) := by
  let _ := rationalPointTopology ℂ T.X
  refine ⟨fun hf χ => (continuous_rationalCharacterEval _ χ).comp hf, fun hc => ?_⟩
  obtain ⟨I, _, ⟨e⟩⟩ := ht
  let _ := Fintype.ofFinite I
  rw [(isEmbedding_rationalPointEvaluation ℂ T.X).isInducing.continuous_iff, continuous_pi_iff]
  intro a
  obtain ⟨Φ, hΦ, he⟩ := exists_continuous_of_splitCharacters e a
  change Continuous (fun b => rationalPointAlgebraHom ℂ T.X (f b) a)
  simp_rw [he]
  exact hΦ.comp (continuous_pi fun i => hc (splitCharacter e i))

variable (D : BasedDatum.{0,0,0})

private theorem eval_char (x : DualTorus D) (y : D.Y) :
    rationalCharacterEval ((rationalCharacters.equivCharacterLattice _).symm (charEquiv ℂ y))
      (dualTorusSections D x) = x (.ofAdd y) := by
  rw [charEquiv_apply]
  change Units.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.toMonoidHom
    (Gm.pointsEquiv _ _ (dualTorusSections D x ≫
      (CommGroupScheme.groupHom (charOf ℂ y)).hom.hom)) = _
  rw [gmPoints_charOf]
  simp only [dualTorusSections, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  exact (Units.mapEquiv (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.toMulEquiv).apply_symm_apply _

private theorem torusTopology {B : Type} [TopologicalSpace B] (f : B → DualTorus D)
    {n : ℕ} (R : MatrixRepresentation (complexDual D) (Fin n)) (hR : IsClosedSubgroup R) :
    (∀ y, Continuous fun b => f b y) ↔ Continuous (fun b => R.rationalMatrix (dualSection D (f b))) := by
  let T := (Tk (X := D.Y) ℂ).toGrp
  let p := splitPinning (dualDatum D) ℂ
  have : IsAffineHom T.X.hom := by
    have : IsAffineHom (complexDual D).X.hom := p.isConnectedReductive.isAffineHom
    have : IsClosedImmersion (dualTorusInclusion D).hom.hom.left := p.isMaximalTorus.2.1
    rw [← (dualTorusInclusion D).hom.hom.w]
    infer_instance
  have : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
  let _ := rationalPointTopology ℂ T.X
  let r := R.restrict (dualTorusInclusion D)
  have hr : IsClosedSubgroup r := by
    have : IsClosedImmersion R.hom.hom.left := hR
    have : IsClosedImmersion (dualTorusInclusion D).hom.hom.left := p.isMaximalTorus.2.1
    change IsClosedImmersion ((dualTorusInclusion D).hom.hom.left ≫ R.hom.hom.left)
    infer_instance
  let g : B → rationalPoints T := fun b => dualTorusSections D (f b)
  have he : (fun b => R.rationalMatrix (dualSection D (f b))) = r.rationalMatrix ∘ g :=
    funext fun b => (R.rationalMatrix_restrict _ (g b)).symm
  rw [he, ← (r.isClosedEmbedding_rationalMatrix hr).isEmbedding.isInducing.continuous_iff,
    continuous_split_iff T p.isSplitTorus]
  let e : D.Y ≃+ rationalCharacters T := (charEquiv ℂ).trans
    (rationalCharacters.equivCharacterLattice (Tk (X := D.Y) ℂ)).symm
  have ev (y : D.Y) (b : B) : rationalCharacterEval (e y) (g b) = f b (.ofAdd y) :=
    eval_char D (f b) y
  constructor
  · intro h χ
    obtain ⟨y, rfl⟩ := e.surjective χ
    simp_rw [ev]
    exact h _
  · intro h y
    have hv := h (e y.toAdd)
    simp only [ev] at hv
    exact hv

end Topology

attribute [local instance] geometricAffine

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d : GaloisPinningData F (AlgebraicClosure F) G} {W : Type} [Group W] [TopologicalSpace W]
  {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} {θ : G ≅ G}
  (C : MatrixChart d ρ θ)

theorem torusMatrix_injective : Function.Injective C.torusMatrix :=
  C.faithful.comp (dualSection_injective _)

theorem torusMatrix_center :
    (dualCentre (pinningDatum d)).map C.torusMatrix = Data.center C.L.toMatrixLGroup := by
  let D := pinningDatum d
  have hH := (splitPinning (dualDatum D) ℂ).isConnectedReductive
  rw [torusMatrix, ← Subgroup.map_map, dualCentre_map]
  ext g
  rw [Data.center, C.dual_eq, Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (((centerCriterion _ hH x).mp hx y).map C.R.rationalMatrix).symm.eq
  · rintro ⟨⟨x, rfl⟩, hx⟩
    refine ⟨x, (centerCriterion _ hH x).mpr ?_, rfl⟩
    intro y
    apply C.faithful
    rw [map_mul, map_mul]
    exact (hx _ ⟨y,rfl⟩).symm

theorem conjugate_center (x : ComplexGL C.L.n × W) (hx : x ∈ C.L.group)
    (z : dualCentre (pinningDatum d)) :
    C.torusMatrix (weilCentreAction d ρ x.2 z).val =
      x.1 * C.torusMatrix z.val * x.1⁻¹ := by
  obtain ⟨g,w⟩ := x
  obtain ⟨y, hy⟩ := (C.mem g w).mp hx
  have h : C.σ w * C.torusMatrix z.val * (C.σ w)⁻¹ =
      C.torusMatrix (weilCentreAction d ρ w z).val := by
    change C.σ w * C.R.rationalMatrix (centralPoint d z) * (C.σ w)⁻¹ =
      C.R.rationalMatrix (centralPoint d (weilCentreAction d ρ w z))
    rw [C.weil]
    exact congrArg C.R.rationalMatrix
      (dualPointAction_section (pinningDatum d) (pinningStar d (ρ w)) z.val)
  have hc : C.torusMatrix (weilCentreAction d ρ w z).val ∈ Data.center C.L.toMatrixLGroup := by
    rw [← C.torusMatrix_center]
    exact ⟨_, (weilCentreAction d ρ w z).property, rfl⟩
  have hm : C.R.rationalMatrix y ∈ C.L.dual := by rw [C.dual_eq]; exact ⟨_, rfl⟩
  have he := Subgroup.mem_centralizer_iff.mp hc.2 _ hm
  change C.torusMatrix (weilCentreAction d ρ w z).val = g * C.torusMatrix z.val * g⁻¹
  rw [← h] at he ⊢
  rw [hy] at he
  calc
    _ = (g * (C.σ w)⁻¹) * (C.σ w * C.torusMatrix z.val * (C.σ w)⁻¹) *
        (g * (C.σ w)⁻¹)⁻¹ := by rw [he, mul_inv_cancel_right]
    _ = _ := by group

/-- Lattice coordinates on the full center with the topology and action induced
by the matrix chart. -/
def centreCoordinates :
    CentreCoordinates (pinningDatum d) (weilCentreAction d ρ) C.L.toMatrixLGroup where
  equiv := ((dualCentre (pinningDatum d)).equivMapOfInjective C.torusMatrix
    C.torusMatrix_injective).trans (MulEquiv.subgroupCongr C.torusMatrix_center)
  onto w := ⟨C.σ w, by
    rw [C.mem, mul_inv_cancel]
    exact C.R.rationalMatrix.range.one_mem⟩
  topology a := torusTopology (pinningDatum d) (fun w => (a w).val) C.R C.closed
  action := C.conjugate_center

theorem matrixCocycle_iff (f : W → ComplexGL C.L.n) :
    Data.IsCocycle C.L.toMatrixLGroup f ↔ ∃! a : WeilCocycles d ρ, C.matrixCocycle a = f := by
  rw [C.centreCoordinates.cocycle_iff]
  exact existsUnique_congr (fun a => funext_iff.symm)

end MatrixChart

theorem matrixCentre : MatrixCentreStatement := by
  intro F _ G _ _ d W _ _ ρ θ C
  exact ⟨C.torusMatrix_injective, C.torusMatrix_center, ⟨C.centreCoordinates, fun _ => rfl⟩,
    C.matrixCocycle_iff, C.centreCoordinates.cohomologous_iff⟩

end Langlands.Endoscopy.MW
