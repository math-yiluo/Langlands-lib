import Langlands.Ngo.Local.SpringerTruncationCriterion
import Langlands.Ngo.Local.PicardSequenceProof
import Langlands.GroupScheme.Loop.SpringerCriterionProof
import Langlands.GroupScheme.Loop.SpringerClosedProof
import Langlands.GroupScheme.Loop.SequenceLaurentProof
import Langlands.GroupScheme.Loop.SequenceLoopsProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.StageBoundProof

/-! # Characterizing Springer truncation by bounded loop sequences -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.IndSchemePresentation
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Local
namespace TruncationCriterion

variable {K : Type u} [Field K]
local notation "κ" => CommRingCat.of K
local notation "A₀" => CommAlgCat.of K K
local notation "R₀" => CommAlgCat.of K (ℕ → K)

section Sequences
variable {P : CommAlgCat.{u} K ⥤ CommGrpCat.{u+1}} {F : CommAlgCat.{u} K ⥤ Type (u+1)}

/-- Coordinates of a single product-ring point suffice after subselection
and arbitrary Picard translations. -/
private def OrbitInterpolation (b : Picard.FunctorAction (k := CommRingCat.of K) P F) : Prop :=
  ∀ x : ℕ → F.obj A₀, ∃ (φ : ℕ → ℕ) (u : ℕ → P.obj A₀) (y : F.obj R₀),
    StrictMono φ ∧ ∀ i, (b.action A₀).smul (u i) (x (φ i)) = F.map (sequenceEval K i) y

private theorem cover_iff (b : Picard.FunctorAction (k := CommRingCat.of K) P F)
    (M : IndSchemePresentation (k := κ) F) (hM : M.FiniteType)
    {Λ : Type u} [CommGroup Λ] (l : Λ →* P.obj A₀)
    (hl : ∀ x : ℕ → P.obj A₀, ∃ (j : ℕ → Λ) (z : P.obj R₀),
      ∀ i, x i = l (j i) * P.map (sequenceEval K i) z) :
    (∃ d, ∀ x : F.obj A₀, ∃ i, ∃ z ∈ M.stageRange d, (b.action A₀).smul (l i) z = x) ↔
      OrbitInterpolation b := by
  let := b.action A₀
  constructor
  · rintro ⟨d, hd⟩ x
    choose j z hz hj using fun i => hd (x i)
    have hi := (stageBound M hM (M.stageRange d)).1.mp ⟨d, Set.Subset.rfl⟩
    obtain ⟨φ, y, hφ, hy⟩ := hi z hz
    refine ⟨φ, fun i => (l (j (φ i)))⁻¹, y, hφ, fun i => ?_⟩
    rw [hy, ← hj]
    exact inv_smul_smul _ _
  · intro hi
    by_contra! hn
    choose x hx using hn
    obtain ⟨φ, u, y, hφ, hy⟩ := hi x
    obtain ⟨j, z, hz⟩ := hl (fun i => (u i)⁻¹)
    let w := (b.action R₀).smul z y
    obtain ⟨m, q, hq⟩ := M.exhaustive _ w
    have hm : Monotone M.stageRange := by
      apply monotone_nat_of_le_succ
      rintro i _ ⟨r, rfl⟩
      exact ⟨r ≫ M.step i, M.compatible _ _ _⟩
    have hw : F.map (sequenceEval K m) w ∈ M.stageRange (φ m) := by
      rw [← hq, M.natural]
      exact hm (hφ.id_le m) ⟨_, rfl⟩
    apply hx (φ m) (j m) _ hw
    unfold w
    rw [b.map_smul, ← hy]
    change l (j m) • (P.map (sequenceEval K m) z • (u m • x (φ m))) = _
    rw [← mul_smul, ← hz, inv_smul_smul]

private theorem closed_lift {F' : CommAlgCat.{u} K ⥤ Type (u+1)} (α : F' ⟶ F)
    (hα : IsClosedImmersionOnAffines (k := κ) α) (x : F.obj R₀) (y : ℕ → F'.obj A₀)
    (hy : ∀ i, F.map (sequenceEval K i) x = α.app A₀ (y i)) :
    ∃ p : F'.obj R₀, ∀ i, y i = F'.map (sequenceEval K i) p := by
  obtain ⟨I, hI⟩ := hα.2 R₀ x
  have h : F.map (𝟙 R₀) x ∈ Set.range (α.app R₀) := by
    apply (hI _ _).mpr
    intro z hz
    change z = (0 : ℕ → K)
    funext i
    exact (hI _ (sequenceEval K i)).mp ⟨y i, (hy i).symm⟩ hz
  rw [F.map_id] at h
  obtain ⟨p, hp⟩ := h
  change α.app R₀ p = x at hp
  refine ⟨p, fun i => (hα.1 A₀) ?_⟩
  rw [← hy, ← hp, NatTrans.naturality_apply]

end Sequences

section Loops
variable {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  [Smooth G.X.hom] [IsAffineHom G.X.hom]

omit [IsAffineHom G.X.hom] in
private theorem representative {A : CommAlgCat.{u} κ}
    (hs : Function.Surjective (ofCoset (k := κ) G A))
    (p : Grassmannian (k := κ) G A) :
    ∃ g : (loop (k := κ) G).obj A, ofCoset (k := κ) G A (QuotientGroup.mk g) = p := by
  obtain ⟨z, rfl⟩ := hs p
  exact Quotient.inductionOn z (fun g => ⟨g, rfl⟩)

omit [IsAffineHom G.X.hom] in
private theorem eval_coset (i : ℕ) (g : (loop (k := κ) G).obj R₀) :
    (grassmannian (k := κ) G).map (sequenceEval K i) (ofCoset (k := κ) G R₀ (QuotientGroup.mk g)) =
      ofCoset (k := κ) G A₀ (QuotientGroup.mk ((loop (k := κ) G).map (sequenceEval K i) g)) :=
  ofCoset_natural (k := κ) G (sequenceEval K i) (QuotientGroup.mk g)

variable [IsAlgClosed K]

omit [Smooth G.X.hom] in
private theorem bounded_iff (g : ℕ → (loop (k := κ) G).obj A₀) :
    BoundedLoopSequence (K := K) G g ↔
      ∃ p : (loop (k := κ) G).obj R₀, ∀ i, (loop (k := κ) G).map (sequenceEval K i) p = g i := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have h := (sequenceLaurent K).2.2 G.X g
  refine Iff.trans h.symm ?_
  refine ⟨fun a => a.exists, ?_⟩
  rintro ⟨p, hp⟩
  refine ⟨p, hp, fun q hq => ?_⟩
  exact (sequenceLoops K).2 G.X q p (fun i => (hq i).trans (hp i).symm)

/-- Even a prescribed system of representatives of the coordinate classes
is bounded. The discrepancy with one product lift is a family of integral loops. -/
private theorem bounded_of_family (g : ℕ → (loop (k := κ) G).obj A₀)
    (x : Grassmannian (k := κ) G R₀)
    (hx : ∀ i, (grassmannian (k := κ) G).map (sequenceEval K i) x =
      ofCoset (k := κ) G A₀ (QuotientGroup.mk (g i))) : BoundedLoopSequence (K := K) G g := by
  obtain ⟨b, rfl⟩ := representative (G := G) ((sequenceLoops K).1 G).1.2 x
  have h (i : ℕ) : ∃ a : (positive (k := κ) G).obj A₀,
      (loop (k := κ) G).map (sequenceEval K i) b * (inclusion (k := κ) G).app A₀ a = g i := by
    have hi := hx i
    rw [eval_coset] at hi
    obtain ⟨a, ha⟩ := QuotientGroup.eq.mp ((cosetImage (k := κ) G A₀).1 hi)
    refine ⟨a, ?_⟩
    change _ * ((inclusion (k := κ) G).app A₀).hom a = g i
    rw [ha, mul_inv_cancel_left]
  choose a ha using h
  obtain ⟨k, hk⟩ := ((sequenceLoops K).1 G).2 a
  refine (bounded_iff g).mpr ⟨b * (inclusion (k := κ) G).app R₀ k, fun i => ?_⟩
  have e : (loop (k := κ) G).map (sequenceEval K i) ((inclusion (k := κ) G).app R₀ k) =
      (inclusion (k := κ) G).app A₀ (a i) := by
    exact (ConcreteCategory.congr_hom ((inclusion (k := κ) G).naturality (sequenceEval K i))
      k).symm.trans (congrArg ((inclusion (k := κ) G).app A₀) (congrFun hk i))
  rw [map_mul, e, ha]

private theorem loop_iff {D : SpringerDatum (k := CommRingCat.of K) G} [IsAffineHom D.V.hom]
    {C : Over (Spec (CommRingCat.of (PowerSeries K)))} {χ : D.V ⟶ C}
    (s : D.CentralizerFamily J χ) [IsSeparated C.hom]
    [Smooth J.X.hom] [IsAffineHom J.X.hom] [IsCommMonObj J.X] :
    OrbitInterpolation (K := K) (s.functorAction Set.univ) ↔
    s.HasBoundedTranslates (K := K) := by
  let F := D.fibre.toFunctor
  let b := s.functorAction Set.univ
  constructor
  · intro h g hg
    let x : ℕ → F.obj A₀ := fun i => ⟨ofCoset (k := κ) G A₀ (QuotientGroup.mk (g i)),
      (SpringerDatum.loopCriterion D (g i)).mpr (hg i)⟩
    obtain ⟨φ, u, y, hφ, hy⟩ := h x
    have hs := (fieldCosetComparison (k := κ) J K (.inl inferInstance)).2
    choose j hj using fun i => representative (G := J) hs (u i)
    refine ⟨φ, j, hφ, bounded_of_family _ y.val (fun i => ?_)⟩
    have hv := congrArg Subtype.val (hy i).symm
    rw [← hj i] at hv
    exact hv.trans (s.functorAction_coset Set.univ (j i) (g (φ i)) (x (φ i)) rfl)
  · intro h x
    have hs := (fieldCosetComparison (k := κ) G K (.inl inferInstance)).2
    choose g hg using fun i => representative (G := G) hs (x i).val
    have hi (i : ℕ) : D.IntegralOrbit (g i) := by
      apply (SpringerDatum.loopCriterion D (g i)).mp
      rw [hg]
      exact (x i).property
    obtain ⟨φ, j, hφ, hb⟩ := h g hi
    obtain ⟨r, hr⟩ := (bounded_iff _).mp hb
    let u := fun i => ofCoset (k := κ) J A₀ (QuotientGroup.mk (j i))
    let y : ℕ → F.obj A₀ := fun i => (b.action A₀).smul (u i) (x (φ i))
    let z := ofCoset (k := κ) G R₀ (QuotientGroup.mk r)
    have hy (i : ℕ) : (grassmannian (k := κ) G).map (sequenceEval K i) z = (y i).val := by
      unfold z
      rw [eval_coset, hr]
      exact (s.functorAction_coset Set.univ (j i) (g (φ i)) (x (φ i)) (hg _).symm).symm
    obtain ⟨p, hp⟩ := closed_lift D.fibre.ι (springerClosed.1 D) z y hy
    exact ⟨φ, u, p, hφ, hp⟩

end Loops

end TruncationCriterion

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
  {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
  (c : SpringerComparison p b χ ε) (a : DiscParameter K p)

local instance discAffine :
    IsAffineHom ((GroupScheme.baseChange (springerDiscStructure k K)).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (springerDiscStructure k K))
  set_option backward.isDefEq.respectTransparency false in
    exact MorphismProperty.pullback_snd _ _ (inferInstance : IsAffineHom G.X.hom)

local instance datumAffine : IsAffineHom (springerDatum p b ε a).V.hom := by
  change IsAffineHom (pullback.snd (Lie.vectorScheme G).hom (springerDiscStructure k K))
  set_option backward.isDefEq.respectTransparency false in
    exact MorphismProperty.pullback_snd _ _ (Lie.vectorPoints_spec G).1

local instance baseSeparated :
    IsSeparated ((Over.pullback (springerDiscStructure k K)).obj (toralBase k p.rootDatum)).hom := by
  change IsSeparated (pullback.snd (toralBase k p.rootDatum).hom (springerDiscStructure k K))
  infer_instance


open TruncationCriterion in
set_option maxHeartbeats 2000000 in
theorem springerTruncationCriterion : SpringerTruncationCriterionStatement.{u} := by
  intro k K _ _ _ _ G _ p b χ ε c h a ha P M hM Λ _ l hl
  have := c.smooth
  have := c.comm
  have := p.isConnectedReductive.smooth
  have : Smooth ((GroupScheme.baseChange (springerDiscStructure k K)).obj G).X.hom := by
    change Smooth (Limits.pullback.snd G.X.hom (springerDiscStructure k K))
    infer_instance
  have hseq := (picardSequence c h a ha P).2 Λ l hl
  exact (cover_iff (c.action a) M hM l hseq).trans (loop_iff (c.family a))

end

end Langlands.Ngo.Local
