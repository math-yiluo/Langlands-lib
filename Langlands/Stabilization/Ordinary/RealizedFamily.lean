import Langlands.Stabilization.Ordinary.RealizedLevelTarget
import Langlands.Stabilization.Ordinary.TransferLevels

/-! # Common levels for ordinary transfer and simultaneous coverage -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.Spectral

namespace Langlands.Stabilization.Ordinary.RealizedLevels

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
  {ζ : Z.Character} {Lv : TransferLevels G} {i : G.Index}
  {A : CentralDatum F (G.component i).G}

/-- The comparison hypotheses on one component, used for both sides of transfer. -/
structure Comparison (Lv : TransferLevels G) (ζ : Z.Character) (i : G.Index)
    (A : CentralDatum F (G.component i).G) : Prop where
  datum : Matches Z ζ i A
  arch : ArchFits (coordinates Lv ζ) i A
  fits : FitsStatement F G Z ζ Lv
  coverage : CoverageStatement F G Z ζ Lv
  enlargement : EnlargementStatement F G Z ζ Lv
  levels : LevelsStatement F G Z ζ Lv

/-- A finite family has one threshold that works at every compatible level above it. -/
theorem Comparison.threshold (C : Comparison Lv ζ i A)
    (h₀ : ∃ L : A.Level, OutsideFits (coordinates Lv ζ) i L)
    {J : Type*} [Fintype J] (f : J → A.D.normOne) :
    ∃ E : Finset (Place F), ∀ (L : A.Level), E ⊆ L.V →
      ∀ hL : ∀ w, Sum.inl w ∈ L.V, OutsideFits (coordinates Lv ζ) i L →
        ∀ j, ∃ t : (Lv.tests ζ).At L.V,
          A.project (f j) = (L.adelic (realize C.fits C.datum C.arch L hL t)).val := by
  choose V hV using fun j => C.coverage i A C.datum C.arch h₀ (f j)
  refine ⟨Finset.univ.biUnion V, fun L he hL ho j => ?_⟩
  exact hV j L ((Finset.subset_biUnion_of_mem V (Finset.mem_univ j)).trans he) hL ho

namespace Common

variable {S : Setting F} {d : S.Datum} {Z : GlobalCentralTorus S.G} {R : Realization d}
  {ζ : Z.Character} {T : TransferSetup R ζ} {i : S.G.Index}
  {A : CentralDatum F (S.G.component i).G} {B : CentralDatum F (T.aux.H.component T.aux.index).G}

/-- Compatible source and auxiliary levels over the same places. -/
structure Pair (D : TransferData T) (i : S.G.Index)
    (A : CentralDatum F (S.G.component i).G) (B : CentralDatum F (T.aux.H.component T.aux.index).G) where
  src : A.Level
  tgt : B.Level
  same : tgt.V = src.V
  outside : D.exceptional ⊆ src.V
  left : OutsideFits (coordinates T.sourceLevels ζ) i src
  right : OutsideFits (coordinates T.targetLevels T.targetCharacter) T.aux.index tgt

variable (D : TransferData T) (C : Comparison T.sourceLevels ζ i A)
  (C' : Comparison T.targetLevels T.targetCharacter T.aux.index B)

include C C' in
/-- The integral levels and good places in the transfer datum supply pairs
at every finite set containing its exceptional set. -/
theorem pair_at (V : Finset (Place F)) (h : D.exceptional ⊆ V) :
    ∃ P : Pair D i A B, P.src.V = V := by
  have ha := D.good.admissible.infinite_mem
  obtain ⟨L, hL, hl⟩ := C.levels D.exceptional ha D.good.sourceIntegral
    (fun p hp => (D.sourceGood p hp).1) i A C.datum V h
  obtain ⟨M, hM, hm⟩ := C'.levels D.exceptional ha D.good.targetIntegral
    (fun p hp => (Target.good_iff T p).mpr (D.targetGood p hp).1) T.aux.index B C'.datum V h
  exact ⟨⟨L, M, hM.trans hL.symm, hL.symm ▸ h, hl, hm⟩, hL⟩

variable {D}

theorem Pair.arch (P : Pair D i A B) : ∀ w, Sum.inl w ∈ P.src.V :=
  fun w => P.outside (D.good.admissible.infinite_mem w)

theorem Pair.targetArch (P : Pair D i A B) : ∀ w, Sum.inl w ∈ P.tgt.V :=
  fun w => P.same.symm ▸ P.arch w

/-- The projected source realization for the pair. -/
def source (P : Pair D i A B) : T.source.At P.src.V →ₗ[ℂ] P.src.space :=
  realize C.fits C.datum C.arch P.src P.arch

/-- The projected auxiliary realization in the original target coordinates. -/
def target (P : Pair D i A B) : T.target.At P.tgt.V →ₗ[ℂ] P.tgt.space :=
  Target.realize T C'.fits C'.datum C'.arch P.tgt P.targetArch

variable (D)

/-- Central projections of both finite families are covered at a common pair,
including any prescribed extra places. -/
theorem covers_finite (E : Finset (Place F)) {I J : Type*} [Fintype I] [Fintype J]
    (f : I → A.D.normOne) (g : J → B.D.normOne) :
    ∃ P : Pair D i A B, E ⊆ P.src.V ∧
      (∀ a, ∃ t, A.project (f a) = (P.src.adelic (source C P t)).val) ∧
      (∀ b, ∃ t, B.project (g b) = (P.tgt.adelic (target C' P t)).val) := by
  obtain ⟨P₀, _⟩ := pair_at D C C' D.exceptional subset_rfl
  obtain ⟨V, hv⟩ := C.threshold ⟨P₀.src, P₀.left⟩ f
  obtain ⟨W, hw⟩ := C'.threshold ⟨P₀.tgt, P₀.right⟩ g
  obtain ⟨P, he⟩ := pair_at D C C' (D.exceptional ∪ E ∪ (V ∪ W))
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have hvw : V ∪ W ⊆ P.src.V := he.symm ▸ Finset.subset_union_right
  refine ⟨P, he.symm ▸ Finset.subset_union_right.trans Finset.subset_union_left,
    hv P.src (Finset.subset_union_left.trans hvw) P.arch P.left, fun b => ?_⟩
  have hw' : W ⊆ P.tgt.V := P.same.symm ▸ Finset.subset_union_right.trans hvw
  obtain ⟨t, ht⟩ := hw P.tgt hw' P.targetArch P.right b
  refine ⟨RealizedTests.TargetLevels.ofLevels T P.tgt.V t, ?_⟩
  rw [target, Target.realize_ofLevels]
  exact ht

variable {D}

theorem source_lift {P Q : Pair D i A B} (h : P.src.V ⊆ Q.src.V) (f : T.source.At P.src.V) :
    Q.src.lift (source C Q (transition T.source.unit (blocks_mono h) f)) =
      P.src.lift (source C P f) :=
  lift_transition C.fits C.datum C.arch C.enlargement h P.arch P.left Q.left
    (fun p _ hn => (D.sourceGood p (fun hp => hn (P.outside hp))).1) f

private def liftAt (M : B.Level) (ha : ∀ w, Sum.inl w ∈ M.V)
    {V : Finset (Place F)} (he : M.V = V) : T.target.At V →ₗ[ℂ] B.D.normOne :=
  he ▸ M.lift.comp (Target.realize T C'.fits C'.datum C'.arch M ha)

/-- Use the common section of the auxiliary datum, indexing its inputs by
the same set of places as the source realization. -/
def targetLift (P : Pair D i A B) : T.target.At P.src.V →ₗ[ℂ] B.D.normOne :=
  liftAt C' P.tgt P.targetArch P.same

private theorem liftAt_transition (L M : B.Level)
    (ha : ∀ w, Sum.inl w ∈ L.V) (hb : ∀ w, Sum.inl w ∈ M.V)
    (hl : OutsideFits (coordinates T.targetLevels T.targetCharacter) T.aux.index L)
    (hm : OutsideFits (coordinates T.targetLevels T.targetCharacter) T.aux.index M)
    {V W : Finset (Place F)} (he : L.V = V) (he' : M.V = W) (h : V ⊆ W)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ W → Sum.inr p ∉ V → T.target.Good p)
    (g : T.target.At V) :
    liftAt C' M hb he' (transition T.target.unit (blocks_mono h) g) = liftAt C' L ha he g := by
  subst V W
  exact Target.lift_transition T C'.fits C'.datum C'.arch C'.enlargement h ha hl hm hg g

theorem target_lift {P Q : Pair D i A B} (h : P.src.V ⊆ Q.src.V) (g : T.target.At P.src.V) :
    targetLift C' Q (transition T.target.unit (blocks_mono h) g) = targetLift C' P g :=
  liftAt_transition C' P.tgt Q.tgt P.targetArch Q.targetArch P.right Q.right P.same Q.same h
    (fun p _ hn => (D.targetGood p (fun hp => hn (P.outside hp))).1) g

open ProjectedTransfer

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (φ : B.D.normOne →ₗ[ℂ] Y)
  (rows : ∀ P : Pair D i A B, Set (Row D P.src.V))
  (hr : ∀ P, Compatible (rows P) (source C P) (φ.comp (targetLift C' P)))

/-- With compatible rows, the paired levels give the family used in projected
transfer. The auxiliary evaluation is any fixed linear map after the common lift. -/
def family : Levels D A (Pair D i A B) Y where
  level := Pair.src
  outside := Pair.outside
  realize := source C
  evaluate P := φ.comp (targetLift C' P)
  rows := rows
  compatible := hr

theorem enlarges {P Q : Pair D i A B} (h : P.src.V ⊆ Q.src.V) :
    (family C C' φ rows hr).family.Enlarges P Q :=
  (family C C' φ rows hr).enlarges_of_lift h (source_lift C h)
    (fun g => congrArg φ (target_lift C' h g))

theorem directed : (family C C' φ rows hr).family.Directed := by
  intro P Q
  obtain ⟨U, hu⟩ := pair_at D C C' (P.src.V ∪ Q.src.V)
    (P.outside.trans Finset.subset_union_left)
  refine ⟨U, enlarges C C' φ rows hr ?_, enlarges C C' φ rows hr ?_⟩
  · rw [hu]
    exact Finset.subset_union_left
  · rw [hu]
    exact Finset.subset_union_right

theorem covers : (family C C' φ rows hr).Covers := by
  intro f
  obtain ⟨P, _, hf, _⟩ := covers_finite D C C' D.exceptional
    (fun _ : Unit => f) (fun _ : Unit => (0 : B.D.normOne))
  obtain ⟨t, ht⟩ := hf ()
  exact ⟨P, source C P t, ⟨t, rfl⟩, ht⟩

end Common
end Langlands.Stabilization.Ordinary.RealizedLevels
