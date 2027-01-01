import Langlands.GroupScheme.Loop.SpringerOverlap
import Langlands.GroupScheme.Loop.SequenceLoopsProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.StageBoundProof

/-! # Bounding all translations meeting a second bounded set -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
universe u v
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop
open Langlands.IndSchemePresentation
namespace SpringerOverlap

section Interpolation
variable {K : Type u} [Field K] {F : CommAlgCat.{u} K ⥤ Type (u+1)}

private theorem common {T U : Set (F.obj (CommAlgCat.of K K))}
    (hT : Interpolates F T) (hU : Interpolates F U)
    (x y : ℕ → F.obj (CommAlgCat.of K K)) (hx : ∀ i, x i ∈ T) (hy : ∀ i, y i ∈ U) :
    ∃ (φ : ℕ → ℕ) (p q : F.obj (CommAlgCat.of K (ℕ → K))),
      StrictMono φ ∧ (∀ i, F.map (sequenceEval K i) p = x (φ i)) ∧
        ∀ i, F.map (sequenceEval K i) q = y (φ i) := by
  obtain ⟨φ, p, hφ, hp⟩ := hT x hx
  obtain ⟨ψ, q, hψ, hq⟩ := hU (y ∘ φ) (fun i => hy (φ i))
  let r : CommAlgCat.of K (ℕ → K) ⟶ CommAlgCat.of K (ℕ → K) :=
    CommAlgCat.ofHom (AlgHom.pi (A := fun _ : ℕ => K) fun i => (sequenceEval K (ψ i)).hom)
  refine ⟨φ ∘ ψ, F.map r p, q, hφ.comp hψ, fun i => ?_, hq⟩
  have he : r ≫ sequenceEval K i = sequenceEval K (ψ i) := by ext a; rfl
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, he]
  exact hp (ψ i)

private theorem finite_preimage (P : IndSchemePresentation (k := CommRingCat.of K) F)
    (ft : P.FiniteType) {W : Set (F.obj (CommAlgCat.of K K))} (hw : ∃ n, W ⊆ P.stageRange n)
    (Λ : Type v) (l : Λ → F.obj (CommAlgCat.of K K)) :
    letI := P.geometricTopology
    (∀ i j, l j ∈ connectedComponent (l i) → j = i) → (l ⁻¹' W).Finite := by
  let _ := P.geometricTopology
  intro hl
  have hi : Function.Injective l := by
    intro i j e
    exact hl j i (by rw [e]; exact mem_connectedComponent)
  apply Set.Finite.of_finite_image (f := l) _ hi.injOn
  apply (stageBound P ft _).2
  · obtain ⟨n, hn⟩ := hw
    exact ⟨n, (Set.image_preimage_subset l W).trans hn⟩
  · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ h
    exact congrArg l (hl i j h)

end Interpolation

section Loops
variable {k : CommRingCat.{u}} {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  {A B : CommAlgCat.{u} k}

private theorem representative [Smooth G.X.hom] (hs : Function.Surjective (ofCoset G A))
    (p : Grassmannian G A) : ∃ g : (loop G).obj A, ofCoset G A (QuotientGroup.mk g) = p := by
  obtain ⟨z, rfl⟩ := hs p
  exact Quotient.inductionOn z (fun g => ⟨g, rfl⟩)

private theorem eval_coset [Smooth G.X.hom] (f : A ⟶ B) (g : (loop G).obj A) :
    (grassmannian G).map f (ofCoset G A (QuotientGroup.mk g)) =
      ofCoset G B (QuotientGroup.mk ((loop G).map f g)) :=
  ofCoset_natural G f (QuotientGroup.mk g)

variable {D : SpringerDatum G} {C : Over (Spec (CommRingCat.of (PowerSeries k)))}
    {χ : D.V ⟶ C} (s : D.CentralizerFamily J χ)

private theorem integral_correction [IsSeparated C.hom] [IsSeparated D.V.hom]
    [Smooth J.X.hom] [IsAffineHom J.X.hom] [IsCommMonObj J.X]
    [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (j : (loop J).obj A) (g g' : (loop G).obj A) (z : D.fibre.toFunctor.obj A)
    (hx : ofCoset G A (QuotientGroup.mk g) = z.val)
    (hy : ofCoset G A (QuotientGroup.mk g') =
      (((s.functorAction Set.univ).action A).smul (ofCoset J A (QuotientGroup.mk j)) z).val) :
    ∃ a : (positive G).obj A,
      g' * (inclusion G).app A a * g⁻¹ = s.referenceLoop A j := by
  have e := hy.trans (s.functorAction_coset Set.univ j g z hx.symm)
  obtain ⟨a, ha⟩ := QuotientGroup.eq.mp ((cosetImage G A).1 e)
  refine ⟨a, ?_⟩
  change g' * ((inclusion G).app A).hom a * g⁻¹ = _
  rw [ha, mul_inv_cancel_left, mul_inv_cancel_right]

private theorem sections_comp {S : Scheme.{u}} {J T : GroupScheme S} (f : J ⟶ T)
    {D Z : Over S} (j : Z ⟶ D) (x : Over.mk j.left ⟶ ((baseChange D.hom).obj J).X) :
    sectionsEquiv T j (x ≫ ((baseChange D.hom).map f).hom.hom) =
      sectionsEquiv J j x ≫ f.hom.hom := by
  have h := baseChangePointsEquiv_comp D.hom f (Over.mk j.left) x
  apply Over.OverMorphism.ext
  rw [Over.comp_left, sectionsEquiv_left, sectionsEquiv_left]
  have hh := congrArg (fun y => y.left) h
  rw [Over.comp_left, baseChangePointsEquiv_left, baseChangePointsEquiv_left] at hh
  exact hh

private theorem reference_eq (A : CommAlgCat.{u} k) (j : (loop J).obj A) :
    s.referenceLoop A j = (show puncturedSpec A ⟶ J.X from j) ≫ s.hom.hom.hom := by
  exact (sections_comp s.hom (puncture A) ((loopEquiv J A).symm j)).trans
    (congrArg (fun z : puncturedSpec A ⟶ J.X => z ≫ s.hom.hom.hom)
      ((loopEquiv J A).apply_symm_apply j))

end Loops

variable {K : Type u} [Field K] [IsAlgClosed K]
  {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  {D : SpringerDatum (k := CommRingCat.of K) G}
  {C : Over (Spec (CommRingCat.of (PowerSeries K)))} {χ : D.V ⟶ C}
  (s : D.CentralizerFamily J χ)
  (h : @FppfTorsor.IsOrbitStabilizer _ _ _ _ D.action s.hom D.gamma)
  [IsSeparated D.V.hom]

local notation "κ" => CommRingCat.of K
local notation "A₀" => CommAlgCat.of K K
local notation "R₀" => CommAlgCat.of K (ℕ → K)

include h in
private theorem lift_stabilizer (j : ℕ → (loop (k := κ) J).obj A₀)
    (b : (loop (k := κ) G).obj R₀)
    (hb : ∀ i, (loop (k := κ) G).map (sequenceEval K i) b = s.referenceLoop A₀ (j i)) :
    ∃ t : (loop (k := κ) J).obj R₀, ∀ i, (loop (k := κ) J).map (sequenceEval K i) t = j i := by
  let _ : ModObj G.X D.V := D.action
  let V := puncturedSpec (k := κ) R₀
  let g : V ⟶ G.X := b
  have he (i : ℕ) : puncturedSpecMap (k := κ) (sequenceEval K i) ≫ g =
      (show puncturedSpec (k := κ) A₀ ⟶ J.X from j i) ≫ s.hom.hom.hom :=
    (hb i).trans (reference_eq s A₀ (j i))
  have hg : g • (toUnit V ≫ D.gamma) = toUnit V ≫ D.gamma := by
    apply (sequenceLoops K).2 D.V
    intro i
    rw [ModObj.comp_smul, comp_toUnit_assoc, he]
    exact (h.2 _).mpr ⟨j i, rfl⟩
  obtain ⟨t, ht⟩ := (h.2 g).mp hg
  have := h.1
  refine ⟨t, fun i => ?_⟩
  change puncturedSpecMap (k := κ) (sequenceEval K i) ≫ t =
    (show puncturedSpec (k := κ) A₀ ⟶ J.X from j i)
  rw [← cancel_mono s.hom.hom.hom, Category.assoc, ht, he]

variable [IsSeparated C.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom] [IsCommMonObj J.X]
  [Smooth G.X.hom] [IsAffineHom G.X.hom]

include h in
private theorem interpolate_loops (j : ℕ → (loop (k := κ) J).obj A₀)
    (g g' : (loop (k := κ) G).obj R₀) (z : ℕ → D.fibre.toFunctor.obj A₀)
    (hx : ∀ i, ofCoset (k := κ) G A₀ (QuotientGroup.mk
      ((loop (k := κ) G).map (sequenceEval K i) g)) = (z i).val)
    (hy : ∀ i, ofCoset (k := κ) G A₀ (QuotientGroup.mk
      ((loop (k := κ) G).map (sequenceEval K i) g')) =
      (((s.functorAction Set.univ).action A₀).smul
        (ofCoset (k := κ) J A₀ (QuotientGroup.mk (j i))) (z i)).val) :
    ∃ t : (loop (k := κ) J).obj R₀, ∀ i, (loop (k := κ) J).map (sequenceEval K i) t = j i := by
  choose a ha using fun i => integral_correction s (j i) _ _ (z i) (hx i) (hy i)
  obtain ⟨k, hk⟩ := ((sequenceLoops K).1 G).2 a
  apply lift_stabilizer s h j (g' * (inclusion (k := κ) G).app R₀ k * g⁻¹)
  intro i
  have e : (loop (k := κ) G).map (sequenceEval K i) ((inclusion (k := κ) G).app R₀ k) =
      (inclusion (k := κ) G).app A₀ (a i) := by
    exact (ConcreteCategory.congr_hom ((inclusion (k := κ) G).naturality (sequenceEval K i))
      k).symm.trans (congrArg ((inclusion (k := κ) G).app A₀) (congrFun hk i))
  rw [map_mul, map_mul, map_inv, e]
  exact ha i

omit [IsSeparated D.V.hom] in
private theorem interpolate_point (x : ℕ → D.fibre.toFunctor.obj A₀)
    (p : D.fibre.toFunctor.obj R₀)
    (hp : ∀ i, D.fibre.toFunctor.map (sequenceEval K i) p = x i) :
    ∃ g : (loop (k := κ) G).obj R₀, ∀ i, ofCoset (k := κ) G A₀ (QuotientGroup.mk
      ((loop (k := κ) G).map (sequenceEval K i) g)) = (x i).val := by
  obtain ⟨g, hg⟩ := representative (k := κ) (G := G) ((sequenceLoops K).1 G).1.2 p.val
  refine ⟨g, fun i => ?_⟩
  rw [← eval_coset (k := κ) (G := G), hg]
  exact congrArg Subtype.val (hp i)

include h in
private theorem interpolate {T U : Set (D.fibre.toFunctor.obj A₀)}
    (hT : Interpolates D.fibre.toFunctor T) (hU : Interpolates D.fibre.toFunctor U) :
    Interpolates (grassmannian (k := κ) J)
      {p | ∃ z ∈ T, ((s.functorAction Set.univ).action A₀).smul p z ∈ U} := by
  intro w hw
  choose x hx hy using hw
  let y : ℕ → D.fibre.toFunctor.obj A₀ :=
    fun i => ((s.functorAction Set.univ).action A₀).smul (w i) (x i)
  obtain ⟨φ, p, q, hφ, hp, hq⟩ := common hT hU x y hx hy
  obtain ⟨g, hg⟩ := interpolate_point (D := D) (x ∘ φ) p hp
  obtain ⟨g', hg'⟩ := interpolate_point (D := D) (y ∘ φ) q hq
  have hs := (fieldCosetComparison (k := κ) J K (.inl inferInstance)).2
  choose j hj using fun i => representative (k := κ) (G := J) hs (w (φ i))
  have he (i : ℕ) : ofCoset (k := κ) G A₀ (QuotientGroup.mk
      ((loop (k := κ) G).map (sequenceEval K i) g')) =
      (((s.functorAction Set.univ).action A₀).smul
        (ofCoset (k := κ) J A₀ (QuotientGroup.mk (j i))) (x (φ i))).val := by
    rw [hj]
    exact hg' i
  obtain ⟨t, ht⟩ := interpolate_loops s h j g g' (x ∘ φ) hg he
  refine ⟨φ, ofCoset (k := κ) J R₀ (QuotientGroup.mk t), hφ, fun i => ?_⟩
  rw [eval_coset (k := κ) (G := J), ht, hj]

end SpringerOverlap

/-- All translates connecting two bounded sets lie in a single Picard stage. -/
theorem springerOverlap : SpringerOverlapStatement.{u,v} := by
  intro K _ _ J G D C χ s h _ _ _ _ _ _ _ P M ft mt A T U hT hU
  have hi := SpringerOverlap.interpolate s h ((stageBound M mt T).1.mp hT)
    ((stageBound M mt U).1.mp hU)
  have hw := (stageBound P ft _).1.mpr hi
  exact ⟨hw, SpringerOverlap.finite_preimage P ft hw⟩

end Langlands.GroupScheme.Loop
