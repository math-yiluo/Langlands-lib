import Langlands.Endoscopy.GlobalPacket.Exhaustion.JointProjection
import Langlands.Endoscopy.GlobalPacket.Exhaustion.BoundedRankTrace

/-! # From separated weighted identities to the joint packet comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral Langlands.TraceFormula
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe a b e u v p r g d w
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  (D : HeckeDiscrete X) {Q : Type} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)
  {A : Type a} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] {κ : Type b} (H : HeckeLevi X A κ)
  [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
  {E : Type e} (B : HeckeSystem X E) (Y : B.Classes)
  {S : Finset (FinitePlace F)} (h : X.V ⊆ S)

namespace Selected

/-- The full weighted contribution to the class, at one level. -/
abbrev weighted (S : Finset (FinitePlace F)) (y : B.Tests) : ℂ :=
  ∑ j ∈ B.active S, B.iota j *
    (B.Y j).component (q ∘ (B.M j).T.transfer.val) (Y j) c (y j)

/-- The proper contribution uses the very same level of the discrete model. -/
abbrev proper (f : X.Level S) : ℂ :=
  let J := D.level S h
  H.remainder J (J.fibre (q ∘ classOf) t c) f

/-- Restriction of a test family to the underlying Hecke module. -/
def forgetLevel {V : Type u} [AddCommGroup V] [Module ℂ V]
    (test : V →ₗ[ℂ] X.Level S) : V →ₗ[ℂ] X.D.space :=
  (Submodule.inclusion (show X.Level S ≤ X.D.space from fun _ hf => hf.1)).comp test

/-- The spectral splitting identifies the difference on any matching lift. -/
def SplitAt : Prop :=
  ∃ R, D.IsTrace q t c R ∧ ∀ (f : X.Level S) (y : B.Tests), B.Matching S f y →
    R (includeLevel f) + proper D q t c H h f = weighted q c B Y S y

variable {D q t c H B Y h}

theorem splitAt_of_comparison {C : X.U.ClassParts X.D} {R : X.D.space →ₗ[ℂ] ℂ}
    (hR : D.IsTrace q t c R)
    (hc : H.Comparison.{a,b,0,e} (D.level S h) q t c C (fun f => R (includeLevel f)))
    (hB : B.ClassIdentity q C Y) : SplitAt D q t c H B Y h := by
  refine ⟨R,hR,fun f y hy => ?_⟩
  exact (hc f).2.2.2.2.2.2 B Y hB y hy

theorem splitAt_of_ordinary [Subsingleton A]
    (split : HeckeSplitStatement.{a,b,0,e}) (fixed : FixedRadiusStatement.{a,0,b})
    (joint : HeckeJointStatement.{a,0,b,0}) (ordinary : HeckeOrdinaryStatement.{a})
    (levels : HeckeLevelsStatement) (discrete : HeckeDiscreteStatement.{0})
    (ho : H.Ordinary) {I : X.D.space →ₗ[ℂ] ℂ} {L : X.U.LevelParts X.D}
    {C : X.U.ClassParts X.D} (hr : H.AtRadius (D.level S h) t I)
    (hl : ExpandsAt X.V I L) (hg : Expands X.V I L C) (hB : B.ClassIdentity q C Y)
    (hv : D.Covers q t c) (ht : ∀ f, IsTraceClass (D.operator q t c f)) :
    SplitAt D q t c H B Y h := by
  obtain ⟨R,⟨hR,_,hc⟩,_⟩ := (split fixed joint ordinary levels discrete X H S
    (D.level S h) t I L C hr hl hg q c).2 ho D rfl hv ht
  exact splitAt_of_comparison hR hc hB

omit [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] in
/-- Transfer at this level suffices to supply a matching lift at every limit test. -/
theorem exists_matching (ha : B.Admissible) (hs : X.V ⊆ S) (f : X.Level S) :
    ∃ y, B.Matching S f y := by
  obtain ⟨b,hb⟩ := f.property.1.2.2.2
  have lift : ∀ j, ∃ g : (B.Y j).D.space, j ∈ B.active S →
      (B.M j).Matches (includeLevel f) g := by
    intro j
    by_cases hj : j ∈ B.active S
    · obtain ⟨_,hg⟩ := (ha.level S hs j hj).transfer b
      obtain ⟨g,_,he⟩ := hg f hb
      exact ⟨includeLevel g,fun _ => he⟩
    · exact ⟨0,fun e => (hj e).elim⟩
  choose y hy using lift
  exact ⟨y,hy⟩

end Selected

namespace OccurrenceModel
open Selected
variable {σ : HeckeData.Symmetries F X.G} (O : OccurrenceModel.{v,p,r,g,d,w} X σ)
  {V : Type u} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
  (test : V →ₗ[ℂ] X.Level S) (z : ∀ p, (O.P (.inr p)).Occ → ℂ)
  (trace : V →L[ℂ] (O.InfiniteTuple → ℂ)) (W : Set V)

/-- Compare on generators only. One matching lift per generator suffices. -/
def WeightedProducts : Prop :=
  ∀ b ∈ W, ∃ (y : B.Tests) (L : ∀ v : Place F, (O.P v).Occ → ℂ),
    B.Matching S (test b) y ∧
    (∀ i, trace b i = ∏ v : NumberField.InfinitePlace F, L (.inl v) (i v)) ∧
    (∀ p ∈ S, z p = L (.inr p)) ∧
    weighted q c B Y S y = projectedTrace O.C O.ε (fun s =>
      ∏ v ∈ Finset.univ.disjSum S, ∑ i : (O.P v).Occ, (O.P v).pairing i (O.loc v s) * L v i) +
        proper D q t c H h (test b)

variable {D q t c H B Y h O test z trace W}

/-- On the closed span, the transfer may be chosen independently of the
lifts used on the generators. No continuity of proper terms is required. -/
theorem WeightedProducts.extend (prod : O.WeightedProducts D q t c H B Y h test z trace W)
    (split : SplitAt D q t c H B Y h) (rank : RankBound D q t c (forgetLevel test))
    {b : V} (hb : b ∈ closure (Submodule.span ℂ W : Set V))
    {y : B.Tests} (hy : B.Matching S (test b) y) :
    weighted q c B Y S y = O.jointProjection S z (trace b) + proper D q t c H h (test b) := by
  obtain ⟨R,hR,hr⟩ := split
  have hprod : O.OnProducts S z trace (rank.trace hR) W := by
    intro a ha
    obtain ⟨y',L,hm,ht,hz,he⟩ := prod a ha
    exact ⟨L,ht,hz,add_right_cancel ((hr _ _ hm).trans he)⟩
  exact (hr _ _ hy).symm.trans (congrArg (· + proper D q t c H h (test b)) (hprod.extend hb))

/-- Return to the product formula in `Matches` whenever the table separates. -/
theorem WeightedProducts.matching (prod : O.WeightedProducts D q t c H B Y h test z trace W)
    (split : SplitAt D q t c H B Y h) (rank : RankBound D q t c (forgetLevel test))
    (ha : B.Admissible) {b : V} (hb : b ∈ closure (Submodule.span ℂ W : Set V))
    (L : ∀ v : Place F, (O.P v).Occ → ℂ) (hz : ∀ p ∈ S, z p = L (.inr p))
    (ht : ∀ i, trace b i = ∏ v : NumberField.InfinitePlace F, L (.inl v) (i v)) :
    ∃ y, B.Matching S (test b) y ∧
      weighted q c B Y S y = projectedTrace O.C O.ε (fun s =>
        ∏ v ∈ Finset.univ.disjSum S, ∑ i : (O.P v).Occ, (O.P v).pairing i (O.loc v s) * L v i) +
          proper D q t c H h (test b) := by
  obtain ⟨y,hy⟩ := exists_matching ha h (test b)
  exact ⟨y,hy,(prod.extend split rank hb hy).trans
    (congrArg (· + proper D q t c H h (test b)) (O.jointProjection_eq S z _ L ht hz))⟩

/-- On the joint trace kernel use zero local values at the infinite places.
The output for both kinds of generator keeps the same finite values. -/
theorem WeightedProducts.generators (prod : O.WeightedProducts D q t c H B Y h test z trace W)
    (split : SplitAt D q t c H B Y h) (rank : RankBound D q t c (forgetLevel test))
    (ha : B.Admissible) {b : V} (hb : b ∈ closure (Submodule.span ℂ W : Set V))
    (kind : b ∈ W ∨ trace b = 0) :
    ∃ (y : B.Tests) (L : ∀ v : Place F, (O.P v).Occ → ℂ),
      B.Matching S (test b) y ∧
      (∀ i, trace b i = ∏ v : NumberField.InfinitePlace F, L (.inl v) (i v)) ∧
      (∀ p ∈ S, z p = L (.inr p)) ∧
      weighted q c B Y S y = projectedTrace O.C O.ε (fun s =>
        ∏ v ∈ Finset.univ.disjSum S, ∑ i : (O.P v).Occ, (O.P v).pairing i (O.loc v s) * L v i) +
          proper D q t c H h (test b) := by
  rcases kind with hw | hk
  · exact prod b hw
  let L : ∀ v : Place F, (O.P v).Occ → ℂ
    | .inl _ => 0
    | .inr p => z p
  have hz : ∀ p ∈ S, z p = L (.inr p) := fun _ _ => rfl
  have ht : ∀ i, trace b i = ∏ v : NumberField.InfinitePlace F, L (.inl v) (i v) := by
    intro i
    obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
    rw [hk,Pi.zero_apply]
    exact (Finset.prod_eq_zero (Finset.mem_univ v) rfl).symm
  obtain ⟨y,hy,he⟩ := prod.matching split rank ha hb L hz ht
  exact ⟨y,L,hy,ht,hz,he⟩

end OccurrenceModel
end Langlands.Endoscopy.GlobalPacket.Exhaustion
