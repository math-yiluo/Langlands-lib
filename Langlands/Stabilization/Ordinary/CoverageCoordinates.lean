import Langlands.Stabilization.Ordinary.CoverageSmooth
import Langlands.Stabilization.Geometric.CentralHeightLift
import Langlands.Stabilization.Geometric.Descent.IntegralLevels
import Langlands.Global.AdelicSubgroupUnimodularityProof

/-! # Local insertions and the joint archimedean slice -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open scoped CategoryTheory.MonObj Classical Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.TraceFormula.Ordinary CentralFibre Langlands.Stabilization.Ordinary.Spectral

namespace Langlands.Stabilization.Ordinary.RealizedLevels.Coverage

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom Component.pointTopology RationalTest.component_group

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {Lv : TransferLevels G}
  (i : G.Index) {A : CentralDatum F (G.component i).G}

abbrev label (v : Place F) := (G.localization v).index i
abbrev point (v : Place F) := ((G.localGroup v).component (label i v)).points
abbrev coord (v : Place F) := ((G.localization v).component i).atPlace
abbrev jointLabel := fun w : NumberField.InfinitePlace F => label i (.inl w)
abbrev Joint := ∀ w : NumberField.InfinitePlace F, point i (.inl w)

set_option quotPrecheck false in
local notation "H" => (G.component i).G
local notation "B" => AdelicGroupPoints F H
local notation "Bf" => FiniteAdelicGroupPoints F H
local notation "M" => InfiniteAdelicGroupPoints F H
set_option quotPrecheck false in
local notation "loc" => fun v => (G.localization v).component i

/-- Single-place insertion in component coordinates. -/
def ins (v : Place F) : point i v →* B :=
  (ofPlace F H v).comp ((loc) v).toPlacePoints

theorem continuous_ins (v : Place F) : Continuous (ins i v) :=
  (continuous_ofPlace F H v).comp ((loc) v).continuous_toPlacePoints

theorem continuous_coord (v : Place F) : Continuous (coord i v) := by
  have he : coord i v = ((loc) v).fromPlacePoints.comp (atPlace F H v).toMonoidHom := by
    ext1 x
    exact (((loc) v).fromPlacePoints_atPlace x).symm
  rw [he]
  exact ((loc) v).continuous_fromPlacePoints.comp (atPlace F H v).continuous

@[simp] theorem coord_ins (v : Place F) (x : point i v) : coord i v (ins i v x) = x := by
  apply toPlacePoints_injective ((loc) v)
  rw [toPlacePoints_atPlace]
  exact atPlace_ofPlace_same F H v _

theorem coord_ins_ne {v w : Place F} (h : w ≠ v) (x : point i v) :
    coord i w (ins i v x) = 1 := by
  apply toPlacePoints_injective ((loc) w)
  rw [toPlacePoints_atPlace, map_one]
  exact atPlace_ofPlace_of_ne F H v w h _

theorem ins_embed (v : Place F) (z : Z.LocalPoints v) :
    let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
    ins i v (rationalPoints.map ((Z.localTorus v).embed (label i v)) z) =
      Z.embedAdeles i (ofPlace F Z.Z.toGrp v (Z.toPlacePoints v z)) := by
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  apply ext_atPlace F H
  intro w
  change atPlace F H w (ofPlace F H v _) =
    atPlace F H w (AdelicGroupPoints.map F Z.Z.toGrp H (Z.embed i) (ofPlace F _ v _))
  rw [atPlace_map]
  by_cases hw : w = v
  · subst w
    rw [atPlace_ofPlace_same, atPlace_ofPlace_same]
    exact (centralHeight Z).1 i v z
  rw [atPlace_ofPlace_of_ne F H v w hw, atPlace_ofPlace_of_ne F _ v w hw, map_one]

/-- Central equivariance in the coordinates of any one place. -/
theorem central_ins (hA : Matches Z ζ i A) (d : Correction A) (g : B → ℂ) (v : Place F)
    (z : Z.LocalPoints v) (x : B) :
    d.full g (ins i v (rationalPoints.map ((Z.localTorus v).embed (label i v)) z) * x) =
      ((ζ.localCharacter v z)⁻¹ : ℂˣ).val * d.full g x := by
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  let a := ofPlace F Z.Z.toGrp v (Z.toPlacePoints v z)
  have ha : Z.embedAdeles i a ∈ A.Z := by rw [hA.image]; exact ⟨a, rfl⟩
  rw [ins_embed i v z, d.full_central g ⟨_, ha⟩, hA.character a ha,
    Units.val_inv_eq_inv_val]
  rfl

/-- A central multiplier moving an adelic point into the support induces
such a multiplier at every place. -/
theorem move (hA : Matches Z ζ i A) (z : A.Z) (v : Place F) :
    ∃ t : Z.LocalPoints v, rationalPoints.map ((Z.localTorus v).embed (label i v)) t =
      coord i v z.val := by
  have hz := (congrArg (fun U : Subgroup B => z.val ∈ U) hA.image).mp z.property
  obtain ⟨a, ha⟩ := hz
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  obtain ⟨t, ht⟩ := Z.toPlacePoints_surjective v (atPlace F Z.Z.toGrp v a)
  refine ⟨t, ?_⟩
  apply toPlacePoints_injective ((loc) v)
  rw [toPlacePoints_atPlace, ← ha, (centralHeight Z).1 i v, ht]
  exact (atPlace_map F Z.Z.toGrp (Z.embed i) v a).symm

/-- Identify the entire infinite tuple with one infinite adelic point. -/
def assemble : Joint i →* M :=
  (InfiniteAdelicGroupPoints.completions F H).symm.toMulEquiv.toMonoidHom.comp
    (MonoidHom.pi fun w => (((loc) (.inl w)).toPlacePoints.comp
      (Pi.evalMonoidHom (fun w => point i (.inl w)) w)))

theorem assemble_place (a : Joint i) (w : NumberField.InfinitePlace F) :
    InfiniteAdelicGroupPoints.atPlace F H w (assemble i a) =
      ((loc) (.inl w)).toPlacePoints (a w) :=
  InfiniteAdelicGroupPoints.atPlace_assemble F H (fun w =>
    ((G.localization (.inl w)).component i).toPlacePoints (a w)) w

theorem joint_coord (a : Joint i) (b : Bf) (w : NumberField.InfinitePlace F) :
    coord i (.inl w) (pair F H (assemble i a) b) = a w := by
  apply toPlacePoints_injective ((loc) (.inl w))
  rw [toPlacePoints_atPlace]
  change atInfinitePlace F H w _ = _
  rw [atInfinitePlace_eq_atPlace_infinite, infinite_pair, assemble_place]

theorem assemble_coord (x : B) :
    assemble i (fun w => coord i (.inl w) x) = infinite F H x := by
  apply (InfiniteAdelicGroupPoints.completions F H).injective
  funext w
  rw [InfiniteAdelicGroupPoints.completions_apply, assemble_place, toPlacePoints_atPlace]
  exact atInfinitePlace_eq_atPlace_infinite F H w x

open NumberField.InfinitePlace.Completion GaloisPointComparison

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_place {w : NumberField.InfinitePlace F} {C : Component F}
    {D : Component (AtPlace F (.inl w))} (e : ComponentLocalization C D)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] (p : X → D.points)
    (hp : D.G.CoordinateSmooth (CommAlgCat.of w.Completion w.Completion) (extensionEmbedding w)
      𝓘(ℝ,E) (fun x => rationalCoeffEquiv w.Completion D.G (p x))) :
    C.G.CoordinateSmooth (CommAlgCat.of F w.Completion) (extensionEmbedding w)
      𝓘(ℝ,E) (fun x => e.toPlacePoints (p x)) := by
  let q := e.iso.inv.hom.hom.left ≫ CategoryTheory.Limits.pullback.fst C.G.X.hom
    (baseMap F w.Completion)
  intro a
  apply (hp (q.appTop a)).congr
  intro x
  have he : e.toPlacePoints (p x) = baseChangeCoeffEquiv F w.Completion C.G
      (rationalPoints.map e.iso.inv (p x)) := by
    change C.G.affinePointMap (𝟙 (CommAlgCat.of F w.Completion)) _ = _
    rw [C.G.affinePointMap_id]
    rfl
  dsimp only
  rw [he]
  simp only [affinePointEvaluation, rationalCoeffEquiv_left, baseChangeCoeffEquiv_left,
    rationalPoints.map_apply, Over.comp_left, Category.assoc, q]
  rfl

/-- Smoothness in the mixed model follows from all completion coordinates
of a single plot, with the same parameter space at every place. -/
theorem joint_smooth (Lv : TransferLevels G) (ζ : Z.Character) {f : M → ℂ}
    (hf : f ∈ InfinitePlotSmoothFunctions F H) :
    (fun a => f (assemble i a)) ∈ (Lv.tests ζ).infinite.smooth (jointLabel i) := by
  intro E _ _ X _ _ p hp
  apply hf E X (fun x => assemble i (p x))
  apply (InfiniteAdelicGroupPoints.coordinateSmooth_iff_completions F H 𝓘(ℝ,E) _).mpr
  have hc (w : NumberField.InfinitePlace F) : (H).CoordinateSmooth (CommAlgCat.of F w.Completion)
      (extensionEmbedding w) 𝓘(ℝ,E) (fun x => InfiniteAdelicGroupPoints.atPlace F H w
        (assemble i (p x))) := by
    have eq : (fun x => InfiniteAdelicGroupPoints.atPlace F H w (assemble i (p x))) =
        (fun x => ((loc) (.inl w)).toPlacePoints (p x w)) :=
      funext (fun x => assemble_place i (p x) w)
    rw [eq]
    exact smooth_place ((loc) (.inl w)) (fun x => p x w) (hp w)
  refine ⟨fun w a => ?_, fun w => hc w.val⟩
  apply (Complex.reCLM.contDiff.contMDiff.comp (hc w.val a)).congr
  intro x
  symm
  change Complex.re (extensionEmbedding w.val _) = extensionEmbeddingOfIsReal w.property _
  rw [← extensionEmbeddingOfIsReal_apply w.property, Complex.ofReal_re]

private theorem joint_central (hA : Matches Z ζ i A) (d : Correction A)
    (g : B → ℂ) (b : Bf) (z : ∀ w : NumberField.InfinitePlace F, Z.LocalPoints (.inl w))
    (a : Joint i) :
    d.full g (pair F H (assemble i (fun w => rationalPoints.map
      ((Z.localTorus (.inl w)).embed (jointLabel i w)) (z w) * a w)) b) =
      (∏ w, ((ζ.localCharacter (.inl w) (z w))⁻¹ : ℂˣ).val) *
        d.full g (pair F H (assemble i a) b) := by
  let r (w : NumberField.InfinitePlace F) := rationalPoints.map
    ((Z.localTorus (.inl w)).embed (jointLabel i w)) (z w)
  let y (s : Finset (NumberField.InfinitePlace F)) : Joint i := fun w =>
    if w ∈ s then r w * a w else a w
  let x (s : Finset (NumberField.InfinitePlace F)) := pair F H (assemble i (y s)) b
  have aux (s : Finset (NumberField.InfinitePlace F)) : d.full g (x s) =
      (∏ w ∈ s, ((ζ.localCharacter (.inl w) (z w))⁻¹ : ℂˣ).val) *
        d.full g (pair F H (assemble i a) b) := by
    induction s using Finset.induction_on with
    | empty => simp [x, y]
    | insert w s hw ih =>
      have he : x (insert w s) = ins i (.inl w) (r w) * x s := by
        apply ext_atPlace F H
        rintro (v|p)
        · suffices coord i (.inl v) (x (insert w s)) =
              coord i (.inl v) (ins i (.inl w) (r w) * x s) by
            simpa only [toPlacePoints_atPlace] using congrArg ((loc) (.inl v)).toPlacePoints this
          rw [map_mul]
          simp only [x, joint_coord]
          by_cases hv : v = w
          · subst v; rw [coord_ins]; simp [y, hw]
          rw [coord_ins_ne i (by simp [hv]), one_mul]
          simp [y, hv]
        · rw [map_mul, show atPlace F H (.inr p) (ins i (.inl w) (r w)) = 1 from
            atPlace_ofPlace_of_ne F H _ _ (by simp) _, one_mul]
          change atFinitePlace F H p _ = atFinitePlace F H p _
          rw [atFinitePlace_eq_finite, atFinitePlace_eq_finite, finite_pair, finite_pair]
      rw [he, central_ins i hA d g (.inl w) (z w), ih, Finset.prod_insert hw, mul_assoc]
  simpa only [x, y, Finset.mem_univ, ite_true, r] using aux Finset.univ

/-- Each fixed finite argument gives a test on the joint archimedean
component, including two-sided finiteness and support modulo the centre. -/
theorem joint_test (hA : Matches Z ζ i A) (hK : ArchFits (coordinates Lv ζ) i A)
    (d : Correction A) (g : A.D.ordinary.space) (b : Bf) :
    (fun a => d.full g.val (pair F H (assemble i a) b)) ∈
      (Lv.tests ζ).infinite.componentTests (jointLabel i) := by
  refine ⟨joint_smooth i Lv ζ (d.full_smooth (G.component i).reductive g b), ?_,
    joint_central i hA d g.val b, ?_⟩
  · obtain ⟨W, hW, hw⟩ := d.full_finite g
    let J := (Lv.tests ζ).infinite.level (jointLabel i)
    have hk (k : J) : assemble i k.val ∈ A.D.K := by
      apply (hK _).mpr
      intro w
      change coord i (.inl w) (pair F H (assemble i k.val) 1) ∈ _
      erw [joint_coord i k.val 1 w]
      exact k.property w (Set.mem_univ w)
    let R : (B → ℂ) →ₗ[ℂ] (Joint i → ℂ) :=
      { toFun := fun f a => f (pair F H (assemble i a) b)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨W.map R, (inferInstance : FiniteDimensional ℂ (W.map R)), fun k m => ⟨_, hw ⟨_, hk k⟩ ⟨_, hk m⟩, ?_⟩⟩
    funext a
    change d.full g.val (ofInfinite F H (assemble i k.val) * pair F H (assemble i a) b *
      ofInfinite F H (assemble i m.val)) = d.full g.val (pair F H (assemble i (k.val * a * m.val)) b)
    rw [ofInfinite_eq_pair, ofInfinite_eq_pair, pair_mul, pair_mul, one_mul, mul_one]
    have hmul (k a m : Joint i) : assemble i k * assemble i a * assemble i m =
        assemble i (k * a * m) := by rw [map_mul, map_mul]
    exact congrArg (fun x => d.full g.val (pair F H x b)) (hmul k.val a m.val)
  · let r : B → Joint i := fun x w => coord i (.inl w) x
    have hr : Continuous r := continuous_pi fun w => continuous_coord i _
    refine ⟨r '' tsupport g.val, (A.D.isTest g).2.1.image hr, fun a ha => ?_⟩
    obtain ⟨z, hz⟩ := d.full_support g.val _ ha
    choose t ht using fun w : NumberField.InfinitePlace F => move i hA z (.inl w)
    refine ⟨t, _, subset_tsupport _ hz, ?_⟩
    funext w
    change coord i (.inl w) (z.val * pair F H (assemble i a) b) =
      rationalPoints.map ((Z.localTorus (.inl w)).embed (jointLabel i w)) (t w) * (show point i (.inl w) from a w)
    rw [map_mul, ht w]
    exact congrArg (fun x => coord i (.inl w) z.val * x) (joint_coord i a b w)

end Langlands.Stabilization.Ordinary.RealizedLevels.Coverage
