import Langlands.Ngo.Local.IntegralOrbitSequence
import Langlands.GroupScheme.Torus.AffineValuesProof

/-! # Assembling the integral orbits of a sequence of loops -/

noncomputable section

universe u

open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace IntegralOrbitSequence

private def proj (B : Type u) [CommRing B] (n : ℕ) :
    CommRingCat.of (ℕ → B) ⟶ CommRingCat.of B :=
  CommRingCat.ofHom (Pi.evalRingHom (fun _ => B) n)

private theorem compare {B T : CommRingCat.{u}} {Y : Scheme.{u}} (f : Spec B ⟶ Y)
    (g : Spec T ⟶ Y) (a : B ⟶ T) (h : Spec.map a ≫ f = g) :
    Spec.preimage (f ≫ Y.toSpecΓ) ≫ a = Spec.preimage (g ≫ Y.toSpecΓ) := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc, h]

private theorem coord_ext (B : Type u) [CommRing B] {Y : Scheme.{u}} [IsAffine Y]
    (f g : Spec (CommRingCat.of (ℕ → B)) ⟶ Y)
    (h : ∀ n, Spec.map (proj B n) ≫ f = Spec.map (proj B n) ≫ g) : f = g := by
  rw [← cancel_mono Y.isoSpec.hom]
  suffices Spec.preimage (f ≫ Y.isoSpec.hom) = Spec.preimage (g ≫ Y.isoSpec.hom) by
    simpa only [Spec.map_preimage] using congrArg Spec.map this
  ext z : 2
  funext i
  have e := (compare f _ (proj B i) (h i)).trans (compare g _ (proj B i) rfl).symm
  exact congr($(e).hom z)

private theorem assemble (B : Type u) [CommRing B] {S : Scheme.{u}} [IsAffine S]
    {Y : Over S} [IsAffine Y.left] {a : Spec (CommRingCat.of B) ⟶ S}
    {b : Spec (CommRingCat.of (ℕ → B)) ⟶ S} (u : ℕ → (Over.mk a ⟶ Over.mk b))
    (hu : ∀ i, (u i).left = Spec.map (proj B i)) (x : ℕ → (Over.mk a ⟶ Y)) :
    ∃ p : Over.mk b ⟶ Y, ∀ i, u i ≫ p = x i := by
  let f := RingHom.pi (f := fun _ : ℕ => B)
    fun i => (Spec.preimage ((x i).left ≫ Y.left.isoSpec.hom)).hom
  let p := Spec.map (CommRingCat.ofHom f) ≫ Y.left.isoSpec.inv
  have hp (i : ℕ) : Spec.map (proj B i) ≫ p = (x i).left := by
    have ha : CommRingCat.ofHom f ≫ proj B i = Spec.preimage ((x i).left ≫ Y.left.isoSpec.hom) := by
      ext z : 2
      rfl
    dsimp only [p]
    rw [← Category.assoc, ← Spec.map_comp, ha, Spec.map_preimage, Category.assoc,
      Y.left.isoSpec.hom_inv_id, Category.comp_id]
  have hw : p ≫ Y.hom = b := by
    apply coord_ext B
    intro i
    rw [← Category.assoc, hp, Over.w, ← hu]
    exact (Over.w (u i)).symm
  refine ⟨Over.homMk p hw, fun i => ?_⟩
  apply Over.OverMorphism.ext
  change (u i).left ≫ p = _
  rw [hu, hp]

private theorem map_fst {B Z : Scheme.{u}} (b : Z ⟶ B) {J G : GroupScheme B} (i : J ⟶ G) :
    ((baseChange b).map i).hom.hom.left ≫ pullback.fst G.X.hom b =
      pullback.fst J.X.hom b ≫ i.hom.hom.left := pullback.lift_fst _ _ _

private theorem reference {k : CommRingCat.{u}} {G J : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
    {D : SpringerDatum G} {C : Over (Spec (CommRingCat.of (PowerSeries k)))} {χ : D.V ⟶ C}
    (s : D.CentralizerFamily J χ) (A : CommAlgCat.{u} k) (j : puncturedSpec A ⟶ J.X) :
    (s.referenceLoop A j : puncturedSpec A ⟶ G.X) = j ≫ s.hom.hom.hom := by
  change sectionsEquiv G (puncture A) ((sectionsEquiv J (puncture A)).symm j ≫
    ((baseChange (discSpec A).hom).map s.hom).hom.hom) = _
  apply Over.OverMorphism.ext
  rw [sectionsEquiv_left, Over.comp_left, Over.comp_left, Category.assoc, map_fst,
    ← Category.assoc, sectionsEquiv_symm_fst]

variable (K : Type u) [Field K]
local notation "R₀" => PowerSeries K
local notation "F" => LaurentSeries K
local notation "A" => CommAlgCat.of K K
local notation "k₀" => CommRingCat.of K
local notation "S" => CommRingCat.of R₀
local notation "U" => Functor.obj (algSpec S) (op (CommAlgCat.of R₀ (ℕ → R₀)))
local notation "W" => Functor.obj (algSpec S) (op (CommAlgCat.of R₀ (ℕ → F)))

private theorem map_self : PowerSeries.map (algebraMap K K) = RingHom.id R₀ := by
  ext f n
  rfl

private def discProj (i : ℕ) : discSpec (k := k₀) A ⟶ U :=
  Over.homMk (Spec.map (proj R₀ i)) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ (ℕ → R₀))) =
      Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K K)))
    rw [map_self, ← Spec.map_comp]
    rfl)

private def fieldProj (i : ℕ) : puncturedSpec (k := k₀) A ⟶ W :=
  Over.homMk (Spec.map (proj F i)) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ (ℕ → F))) =
      Spec.map (CommRingCat.ofHom ((algebraMap R₀ F).comp (PowerSeries.map (algebraMap K K))))
    rw [map_self, RingHom.comp_id, ← Spec.map_comp]
    rfl)

private abbrev extend : W ⟶ U :=
  (algSpec S).map (CommAlgCat.ofHom ((Algebra.ofId R₀ F).compLeft ℕ)).op

private theorem proj_extend (i : ℕ) :
    fieldProj K i ≫ extend K = puncture (k := k₀) A ≫ discProj K i := by
  apply Over.OverMorphism.ext
  change Spec.map (proj F i) ≫ Spec.map (CommRingCat.ofHom ((Algebra.ofId R₀ F).compLeft ℕ).toRingHom) =
    Spec.map (CommRingCat.ofHom (algebraMap R₀ F)) ≫ Spec.map (proj R₀ i)
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

private theorem extend_injective {Y : Over (Spec S)} [IsAffine Y.left]
    (p q : U ⟶ Y) (h : extend K ≫ p = extend K ≫ q) : p = q := by
  let a := CommRingCat.ofHom ((Algebra.ofId R₀ F).compLeft ℕ).toRingHom
  have e : Spec.map a ≫ p.left = Spec.map a ≫ q.left := congrArg Over.Hom.left h
  have d := (compare p.left _ a e).trans (compare q.left _ a rfl).symm
  apply Over.OverMorphism.ext
  rw [← cancel_mono Y.left.isoSpec.hom]
  suffices Spec.preimage (p.left ≫ Y.left.isoSpec.hom) =
      Spec.preimage (q.left ≫ Y.left.isoSpec.hom) by
    simpa only [Spec.map_preimage] using congrArg Spec.map this
  ext z : 2
  funext i
  apply IsFractionRing.injective R₀ F
  exact congrFun (congr($(d).hom z)) i

private theorem field_ext {Y : Over (Spec S)} [IsAffine Y.left]
    (p q : W ⟶ Y) (h : ∀ i, fieldProj K i ≫ p = fieldProj K i ≫ q) : p = q := by
  apply Over.OverMorphism.ext
  apply coord_ext F
  exact fun i => congrArg Over.Hom.left (h i)

end IntegralOrbitSequence

open IntegralOrbitSequence

/-- Integral Springer loops assembled over product rings and evaluated after translation. -/
theorem integralOrbitSequence : IntegralOrbitSequenceStatement.{u} := by
  intro K _ G J _ D _ C _ χ s
  let : ModObj G.X D.V := D.action
  intro R F A W g hg
  choose y hy using hg
  obtain ⟨x, hx⟩ := assemble F (Y := G.X) (fieldProj K) (fun _ => rfl) g
  obtain ⟨z, hz⟩ := assemble R (Y := D.V) (discProj K) (fun _ => rfl) y
  have orbit : extend K ≫ z = (x⁻¹ : W ⟶ G.X) • (toUnit W ≫ D.gamma) := by
    apply field_ext K
    intro i
    rw [← Category.assoc, proj_extend, Category.assoc, hz, hy, ModObj.comp_smul,
      GrpObj.comp_inv, hx, comp_toUnit_assoc]
  refine ⟨x, z, ?_, orbit, ?_⟩
  · apply extend_injective K
    rw [← Category.assoc, orbit, s.invariant, Category.assoc, comp_toUnit_assoc]
  intro t ht
  let j : ℕ → (loop (k := CommRingCat.of K) J).obj A := fun i => fieldProj K i ≫ t
  let p : W ⟶ G.X :=
    @HMul.hMul (W ⟶ G.X) (W ⟶ G.X) (W ⟶ G.X) _ (t ≫ s.hom.hom.hom) x
  have hp (i : ℕ) : fieldProj K i ≫ p = s.referenceLoop A (j i) * g i := by
    dsimp only [p]
    rw [reference, MonObj.comp_mul, hx, ← Category.assoc]
  refine ⟨j, ?_⟩
  erw [(AffineCoordinates.affineValues R G (ℕ → F) p).1] at ht
  intro w
  apply ht
  refine ⟨w, ?_⟩
  funext i
  have e := compare p.left (fieldProj K i ≫ p).left (proj F i) rfl
  rw [hp] at e
  exact congr($(e).hom w)

end Langlands.GroupScheme.Loop
