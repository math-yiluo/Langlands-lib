import Langlands.Stabilization.Geometric.UnipotentMixedGenerators

/-! # Weyl comparison with proper and distinguished flags -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricTests RegularOrbit

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {V S : Finset (Place F)} {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

namespace CoefficientSystem.Resolved.StableBlock.Common

open StableLeviLabel.OriginalTest

variable {U B : X.StableBlock S} {A : U.Presentations V} {E : B.Presentations V}
    (C : Common A E) (i : U.Index)

local notation "Ω" => C.target.data (C.left.change.matching.index i)

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ξ : Z.Character}
    {T : GeometricTests ξ V} {D : DistributionBasis ξ V T}
    (R : AuxiliaryTransfer D) (L : T.space →ₗ[ℂ] R.tests.space)
    (s : T.space → (U.label i).OriginalTest V)
    (t : R.tests.space → (B.label (C.change.matching.index i)).OriginalTest V)
    (hs : ∀ f, (s f).data = A.data i) (ht : ∀ g, (t g).data = E.data (C.change.matching.index i))


/-- On a spanning set for each regular class, allow a change of representative
of the ambient transfer before taking the target constant term. -/
def Mixed : Prop :=
  ∃ (N : (Ω).D.RegularNormalization) (P : HaarFamily (Ω).Z V) (K : ArchCompact (Ω).Z V)
    (frame : V → HaarFrame.{0}) (hζ : (Ω).ζ.IsUnitary) (Q : Set ((Ω).ζ.RegularStableClass V)),
    P.OnLifts N ∧ (∀ δ ∉ Q, Nonempty ((Ω).D.Approximation Q δ)) ∧
    ∀ δ ∈ Q, Submodule.span ℂ {f | ∃ g, R.Match f g ∧ L f - g ∈ R.basis.stablyNull ∧
      P.MixedPair K frame hζ N δ ((C.pullRight i (t g) (ht g)).old.test (t g).test)
        ((C.pullLeft i (s f) (hs f)).old.test (s f).test)} = ⊤

theorem null_of_mixed_section (ls : LinearFamily s) (st : StableFamily R.basis.stablyNull t)
    (m : C.Mixed i R L s t hs ht) (f : T.space) :
    C.Null i (s f) (t (L f)) (hs f) (ht (L f)) := by
  obtain ⟨N,P,K,frame,hζ,Q,hw,dense,test⟩ := m
  obtain ⟨l,hl,he⟩ := C.stable_right i t ht st
  have lt : LinearFamily (fun x => t (L x)) := by
    obtain ⟨p,hp,v,hv,_⟩ := st
    exact ⟨p,hp,v.comp L,fun x => hv (L x)⟩
  refine C.null_of_comparisons i s (fun x => t (L x)) hs (fun x => ht (L x)) ls lt
    N P hw K frame hζ Q dense _ test ?_ f
  rintro δ _ x ⟨g,_,hg,h⟩
  have hn : (Ω).D.stablyNull ≤ P.comparisonSpan K frame hζ N δ := le_sup_left
  have hm : l (L x) - l g ∈ (Ω).D.stablyNull := by
    rw [← map_sub]
    exact hl hg
  rw [he,he] at hm
  unfold difference
  rw [← sub_add_sub_cancel _ ((C.pullRight i (t g) (ht g)).old.test (t g).test)]
  exact Submodule.add_mem _ (hn hm) (h.mem hw)

section Realized

variable {G : Setting F} {Z : GlobalCentralTorus G.G} {ξ : Z.Character}
    {T : GeometricTests ξ V} {D : DistributionBasis ξ V T} {c : ProperClass G V}
    (R : RealizedTransfer D c)
    (s : T.space → (U.label i).OriginalTest V)
    (t : R.tests.space → (B.label (C.change.matching.index i)).OriginalTest V)
    (hs : ∀ f, (s f).data = A.data i) (ht : ∀ g, (t g).data = E.data (C.change.matching.index i))

    (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F))

/-- Only one local match per pure tensor and class is required. -/
theorem mixed_of_pure {L : T.space →ₗ[ℂ] R.tests.space} (hL : ∀ f, R.Match f (L f))
    (onto : Function.Surjective R.src)
    (N : (Ω).D.RegularNormalization) (P : HaarFamily (Ω).Z V) (hw : P.OnLifts N)
    (K : ArchCompact (Ω).Z V) (frame : V → HaarFrame.{0}) (hζ : (Ω).ζ.IsUnitary)
    (Q : Set ((Ω).ζ.RegularStableClass V)) (dense : ∀ δ ∉ Q, Nonempty ((Ω).D.Approximation Q δ))
    (test : ∀ δ ∈ Q, ∀ x : ∀ j : ↥(blocks V), R.setup.source.Local j,
      ∃ y : ∀ j : ↥(blocks V), R.setup.target.Local j,
      (∀ j : ↥(blocks V), R.data.matrix.family.MatchesLocal j (x j) (y j)) ∧
      let f := R.src (PiTensorProduct.tprod ℂ x)
      let g := R.tgt (PiTensorProduct.tprod ℂ y)
      P.MixedPair K frame hζ N δ ((C.pullRight i (t g) (ht g)).old.test (t g).test)
        ((C.pullLeft i (s f) (hs f)).old.test (s f).test)) :
    C.Mixed i (R.auxiliary hR hQ hP) L s t hs ht := by
  refine ⟨N,P,K,frame,hζ,Q,hw,dense,fun δ hδ => top_unique ?_⟩
  rw [← R.span_source_pure onto]
  refine Submodule.span_mono ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,h⟩ := test δ hδ x
  exact ⟨R.tgt (PiTensorProduct.tprod ℂ y),
    ⟨PiTensorProduct.tprod ℂ x,PiTensorProduct.tprod ℂ y,rfl,
      ⟨R.good,R.data.matrix.family.matchesAt_tprod hy⟩,by simp⟩,
    R.linear_match_pure hL x y hy,h⟩

end Realized

end CoefficientSystem.Resolved.StableBlock.Common

open CoefficientCase CoefficientCase.IdentityAuxiliaries CoefficientSystem.Resolved.StableBlock
open CoefficientCase.StableLevel.Sources.ProductData

variable {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {q : FinitePlace F}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}

namespace CoefficientCase.IdentityAuxiliaries.LinearTests

open Sources StableLeviLabel.OriginalTest

variable (U : H.LinearTests R K) (ht : H.TestLaws R K)
    (hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs)
    {B : X.StableBlock S} {E : B.Presentations A.V} (i : B.Index)
    (s : A.T.space → (B.label i).OriginalTest A.V) (he : ∀ f, (s f).data = E.data i)

/-- Proper overgroups use ambient transfer followed by restriction. The
distinguished overgroup uses the restriction in the original group. -/
def FlagDescent : ∀ (z : H.FlagPosition R K) (h : FlagData X z),
    Common E (presentations ht hs z h) → Prop
  | .inl ⟨e,j⟩, h, C => C.Mixed i (A.C.proper.aux e) (U.transfer e) s
      (U.properTest ht e j h (C.change.matching.index i)) he
      (U.properTest_data ht hs e j h (C.change.matching.index i))
  | .inr j, h, C => C.Descent i s
      (fun f => flagTest (U.matched f) ht hs (.inr j) h (C.change.matching.index i)) he
      (fun f => flagTest_data ht hs (U.matched f) (.inr j) h (C.change.matching.index i))

theorem flag_null (stable : ∀ e, (U.aux e).Preserves) (ls : LinearFamily s)
    (z : H.FlagPosition R K) (h : FlagData X z) (C : Common E (presentations ht hs z h))
    (d : U.FlagDescent ht hs i s he z h C) (f : A.T.space) :
    C.Null i (s f) (flagTest (U.matched f) ht hs z h (C.change.matching.index i)) (he f)
      (flagTest_data ht hs (U.matched f) z h (C.change.matching.index i)) := by
  rcases z with ⟨e,j⟩ | j
  · have m := C.null_of_mixed_section i (A.C.proper.aux e) (U.transfer e) s
      (U.properTest ht e j h (C.change.matching.index i)) he
      (U.properTest_data ht hs e j h (C.change.matching.index i)) ls
      (U.properTest_stable ht e j h _ (stable e)) d f
    simpa only [flagTest_proper] using m
  · exact C.null_of_descent i s _ he (fun x => flagTest_data ht hs (U.matched x) (.inr j) h _)
      ls (U.flag_linear ht hs (.inr j) h _) d f

end CoefficientCase.IdentityAuxiliaries.LinearTests

namespace CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.Pullbacks

variable {Y : R.LeviLists} {G : Y.Original} {C : G.Comparison q (H.FlagPosition R K)}
    {N : C.Normalization} {J : Fibres (C := C) L X}
    {ht : H.TestLaws R K} {hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs}
    (P : Pullbacks N J ht hs)

namespace Products

variable {P} (B : P.Products) (U : H.LinearTests R K)

local notation "baseAt" => reference (C := C)
local notation "prodAt" => product N J


/-- Weyl comparisons on the original set of places, with the order of
transfer and restriction determined by the flag position. -/
structure MixedDescents : Prop where
  levi : ∀ (z : C.family.LeviPositions) (i : ↥(prodAt (baseAt z.1)).visible),
    (P.levi z).Descent i.val (fun f => (B.tests U (baseAt z.1) f).atTest i.val)
      (fun f => (B.tests U z f).atTest ((P.levi z).change.matching.index i.val))
      (B.data U (baseAt z.1) i.val) (B.data U z ((P.levi z).change.matching.index i.val))
  group : ∀ (z : C.family.GroupPositions) (i : (prodAt (baseAt z.1.1)).block.Index)
    (l : C.family.Label z.1.1), i ∈ (prodAt (baseAt z.1.1)).visible ∨
      H.indexStable R K (P.blocks.selection.flagAt z i l) ≠ 0 →
    U.FlagDescent ht hs i (fun f => (B.tests U (baseAt z.1.1) f).atTest i)
      (B.data U (baseAt z.1.1) i) (N.positions.group z) (J.atFlag N z) (P.group z)

variable {B U}

theorem MixedDescents.generators (d : B.MixedDescents U) (stable : ∀ e, (U.aux e).Preserves)
    (detect : ∀ (z : C.family.GroupPositions) (i : (prodAt (baseAt z.1.1)).block.Index)
    (l : C.family.Label z.1.1), i ∉ (prodAt (baseAt z.1.1)).visible →
      H.indexStable R K (P.blocks.selection.flagAt z i l) ≠ 0 →
        i ∈ ((B.rows (baseAt z.1.1)).family 0).extra) : B.Generators U where
  levi z i := (P.levi z).generators_of_descent i.val _ _ (B.data U _ _) (B.data U _ _)
    (applyRows_linear (B.rows _) U.base _) (applyRows_linear (B.rows _) U.base _) (d.levi z i)
  group z i l hi := ⟨Set.univ,Submodule.span_univ,fun f _ =>
    U.flag_null ht hs i _ (B.data U _ _) stable (applyRows_linear (B.rows _) U.base _)
      _ _ (P.group z) (d.group z i l hi) f⟩
  detect := detect

end Products
end CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.Pullbacks
end Langlands.Stabilization.Geometric
