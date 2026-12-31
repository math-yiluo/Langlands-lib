import Langlands.Stabilization.Geometric.UnipotentHaarTargets
import Langlands.Stabilization.Geometric.UnipotentTransferProducts
import Langlands.Stabilization.Geometric.UnipotentRegularSpan

/-! # Stable nullity from measured comparisons on the original places -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricTests RegularOrbit LeviMeasuredPlaces
attribute [local instance] Component.pointTopology partTopology

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {W : GlobalCentralTorus G} {V : Finset (Place F)} {ζ : W.Character}
    {δ : ζ.RegularStableClass V} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    {K : ArchCompact W V} {L : LeviMeasuredPlaces.{0,0} ζ K}

namespace LeviMeasuredPlaces.JointTest

variable {f g : L.fullSpace} (J : L.JointTest f) (J' : L.JointTest g)
    (hV : ∀ v : InfinitePlace F, Sum.inl v ∈ V)

/-- Allow different local transfer data on different components. The
component cuts are made in the full space, before height restriction. -/
def PairedAt (x y : G.Points V) (U : L.FactorChoice δ) : Prop :=
  ∃ (A B C E H I : PlaceTests F) (a : A.Source) (b : B.Target) (c : C.Source)
    (d : E.Target) (e : H.Source) (h : I.Target)
    (M : PlaceMatching a b) (N : PlaceMatching c d) (P : PlaceMatching e h)
    (R : Factors.ComponentPaths hV N P M x y
      ((J.onPiece hV x.1).integrals U) ((J'.onPiece hV y.1).integrals U)), R.ProductLaw

theorem PairedAt.match_pieces {J : L.JointTest f} {J' : L.JointTest g} {hV}
    {x y : G.Points V} {U : L.FactorChoice δ} (hp : J.PairedAt J' hV x y U) :
    ((J.onPiece hV x.1).integrals U).Match ((J'.onPiece hV y.1).integrals U) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,R,hr⟩ := hp
  exact R.match_of_law (J.supported_piece hV x) (J'.supported_piece hV y) hr

def Paired (R : DistributionBasis.RegularLifts δ) : Prop :=
  ∃ e : Equiv.Perm ↥R.represented, ∀ (i : ↥R.represented) (U : L.FactorChoice δ),
    U.OverPoint (R.pointOf i) → U.OverPoint (R.pointOf (e i)) →
      J.PairedAt J' hV (R.pointOf i) (R.pointOf (e i)) U

end LeviMeasuredPlaces.JointTest

namespace HaarFamily

variable {P : HaarFamily W V} {frame : V → HaarFrame.{0}} {hζ : ζ.IsUnitary}
    {N : D.RegularNormalization}
local notation "ℒ" => P.measuredPlaces K frame hζ

theorem stable_sum_of_paired (hw : P.OnLifts N) {f g : (ℒ).fullSpace}
    {J : (ℒ).JointTest f} {J' : (ℒ).JointTest g}
    (hf : (ℒ).restrictHeight f ∈ T.space) (hg : (ℒ).restrictHeight g ∈ T.space)
    (hp : J.Paired J' T.arch (N.lifts δ)) :
    D.regularStableSum δ ⟨_,hf⟩ = D.regularStableSum δ ⟨_,hg⟩ := by
  obtain ⟨A,ha,hA⟩ := P.simultaneous_choice K frame hζ (N.lifts δ) T.arch
  obtain ⟨e,he⟩ := hp
  refine stable_sum hw A ha J J' hf hg e fun i => ?_
  have h := (he i A (hA i) (hA (e i))).match_pieces
  rwa [(N.lifts δ).pointOf_index i,(N.lifts δ).pointOf_index (e i)] at h

/-- Allow a separate decomposition for each regular row and arbitrary
changes of representatives by stably null tests. -/
def comparisonSpan (P : HaarFamily W V) (K : ArchCompact W V) (frame : V → HaarFrame.{0})
    (hζ : ζ.IsUnitary) (N : D.RegularNormalization) (δ : ζ.RegularStableClass V) :
    Submodule ℂ T.space :=
  let E := P.measuredPlaces K frame hζ
  D.stablyNull ⊔ Submodule.span ℂ {t | ∃ (f g : E.fullSpace) (J : E.JointTest f)
    (J' : E.JointTest g) (hf : E.restrictHeight f ∈ T.space) (hg : E.restrictHeight g ∈ T.space),
      J.Paired J' T.arch (N.lifts δ) ∧ t = ⟨_,hf⟩ - ⟨_,hg⟩}

theorem mem_comparisonSpan {f g : (ℒ).fullSpace} {J : (ℒ).JointTest f} {J' : (ℒ).JointTest g}
    (hf : (ℒ).restrictHeight f ∈ T.space) (hg : (ℒ).restrictHeight g ∈ T.space)
    (hp : J.Paired J' T.arch (N.lifts δ)) {s t : T.space}
    (hs : s - ⟨_,hf⟩ ∈ D.stablyNull) (ht : t - ⟨_,hg⟩ ∈ D.stablyNull) :
    s - t ∈ P.comparisonSpan K frame hζ N δ := by
  refine Submodule.mem_sup.mpr ⟨_,D.stablyNull.sub_mem hs ht,_,Submodule.subset_span
    ⟨f,g,J,J',hf,hg,hp,rfl⟩,?_⟩
  abel

theorem comparisonSpan_le (hw : P.OnLifts N) :
    P.comparisonSpan K frame hζ N δ ≤ LinearMap.ker (D.regularStableSum δ) := by
  refine sup_le ?_ (Submodule.span_le.mpr ?_)
  · rw [N.kernel,DistributionBasis.regularStableKernel]
    exact iInf_le _ δ
  rintro _ ⟨f,g,J,J',hf,hg,hp,rfl⟩
  change D.regularStableSum δ (⟨_,hf⟩ - ⟨_,hg⟩) = 0
  rw [map_sub,sub_eq_zero]
  exact stable_sum_of_paired hw hf hg hp

theorem null_of_comparisons (hw : P.OnLifts N) {R : Set (ζ.RegularStableClass V)}
    (dense : ∀ d ∉ R, Nonempty (D.Approximation R d)) {t : T.space}
    (hp : ∀ d ∈ R, t ∈ P.comparisonSpan K frame hζ N d) : t ∈ D.stablyNull := by
  rw [N.kernel,D.mem_regularStableKernel]
  have hz : ∀ d ∈ R, D.regularStableSum d t = 0 :=
    fun d hd => comparisonSpan_le hw (hp d hd)
  intro d
  by_cases hd : d ∈ R
  · exact hz d hd
  · exact (dense d hd).some.vanish hz

/-- It suffices to compare a spanning family of input tests. -/
theorem null_of_comparison_span {X : Type*} [AddCommGroup X] [Module ℂ X]
    (hw : P.OnLifts N) {R : Set (ζ.RegularStableClass V)}
    (dense : ∀ d ∉ R, Nonempty (D.Approximation R d))
    (l r : X →ₗ[ℂ] T.space) (s : Set X) (x : X) (hx : x ∈ Submodule.span ℂ s)
    (hp : ∀ d ∈ R, ∀ a ∈ s, l a - r a ∈ P.comparisonSpan K frame hζ N d) :
    l x - r x ∈ D.stablyNull := by
  refine null_of_comparisons (K := K) (frame := frame) (hζ := hζ) hw dense fun d hd => ?_
  have h : Submodule.span ℂ s ≤ (P.comparisonSpan K frame hζ N d).comap (l - r) :=
    Submodule.span_le.mpr fun a ha => hp d hd a ha
  exact h hx

end HaarFamily
end Langlands.Stabilization.Geometric
