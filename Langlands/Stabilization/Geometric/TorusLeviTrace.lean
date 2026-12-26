import Langlands.Stabilization.Geometric.OrbitalTraceValues
import Langlands.Stabilization.Geometric.GeometricExpansionProof
import Langlands.GroupScheme.Absolute.BorelContaining
import Langlands.GroupScheme.Derived.CommutativeTriviality
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Torus.BaseChange

/-! # The geometric trace at a torus -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F]

theorem Component.derivedDimension_of_torus (C : Component F) (ht : IsTorus C.G) :
    C.derivedDimension = 0 := by
  let := ht.isCommMonObj
  let := C.reductive.isAffineHom
  let := C.derived.1.isAffineHom
  have : Mono C.d.hom.hom := C.derived.isRepresentedBy.1
  have h (U : Over (Spec (CommRingCat.of F))) : Subsingleton (U ⟶ C.der.X) := by
    have key (x : U ⟶ C.der.X) : x ≫ C.d.hom.hom = 1 := by
      have hx : x ≫ C.d.hom.hom ∈ (SubgroupFunctor.range C.d).carrier U := ⟨x, rfl⟩
      rw [C.derived.2, derivedSubgroup_eq_bot_of_isCommMonObj C.G] at hx
      exact hx
    exact ⟨fun a b => (cancel_mono C.d.hom.hom).mp ((key a).trans (key b).symm)⟩
  have : Subsingleton (Additive (lieKernel C.der F)) := by
    refine ⟨fun a b => Additive.toMul.injective (Subtype.ext ?_)⟩
    exact (h _).allEq _ _
  exact Module.finrank_zero_of_subsingleton

private theorem borel_of_torus {k : Type u} [Field k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (h : IsTorus G) :
    IsBorelSubgroup (𝟙 G) := by
  let T : CommGroupScheme (Spec (CommRingCat.of k)) := { G with comm := h.isCommMonObj }
  refine ⟨?_, h.smooth, h.connectedSpace, isSolvableGroupScheme_of_commutative (T := T), ?_⟩
  · change IsClosedImmersion (𝟙 G.X.left)
    infer_instance
  intro B i f hi _ _ _ hfi
  have : IsClosedImmersion i.hom.hom.left := hi
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  refine ⟨i, hfi, ?_⟩
  have he : (i ≫ f) ≫ i = 𝟙 B ≫ i := by rw [Category.assoc, hfi, Category.comp_id, Category.id_comp]
  exact Grp.hom_ext _ _ ((cancel_mono i.hom.hom).mp (congrArg (fun g => g.hom.hom) he))

theorem GlobalKGroup.quasiSplit_of_torus (G : GlobalKGroup F) (i : G.Index)
    (ht : IsTorus (G.component i).G) : G.toMultipleGroup.IsQuasiSplit := by
  refine ⟨i, (G.component i).reductive, _, 𝟙 _, borel_of_torus _ ht, ?_⟩
  rw [CategoryTheory.Functor.map_id]
  exact borel_of_torus _ (ht.baseChange (K := AlgebraicClosure F))

variable {A : CoefficientCase.{u,v,w,r} F} (i : A.G.Index) (ht : IsTorus (A.G.component i).G)

include ht

theorem OrbitalLevis.isEmpty_of_torus (L : OrbitalLevis A) : IsEmpty L.Index := by
  refine ⟨fun j => ?_⟩
  have h := (L.levi j).proper (L.levi j).M.G.nonempty.some i
  rw [Component.derivedDimension_of_torus _ ht] at h
  exact Nat.not_lt_zero _ h

theorem CoefficientCase.noProper_of_torus : IsEmpty A.C.proper.reps.Index := by
  refine ⟨fun e => ?_⟩
  let a := A.C.proper.aux e
  rcases a.smaller a.H.nonempty.some i with h | h
  · rw [Component.derivedDimension_of_torus _ ht] at h
    exact Nat.not_lt_zero _ h
  exact h.2.2 (A.G.quasiSplit_of_torus i ht)

theorem CoefficientCase.support_of_torus (k : GeometricRange)
    (hs : A.T.LocallyFinite {p | A.C.invariant k p ≠ 0}) : A.C.FormSupport k := by
  have he := CoefficientCase.noProper_of_torus i ht
  exact ⟨hs, fun e => (he.false e).elim, fun e => (he.false e).elim⟩

theorem CoefficientCase.properSum_of_torus (k : GeometricRange) (p : A.ζ.Part A.V) :
    A.C.properSum k p = 0 := by
  have he := CoefficientCase.noProper_of_torus i ht
  have : IsEmpty (A.C.proper.Fibre p) := ⟨fun x => he.false x.val.1.1⟩
  unfold CoefficientFamilies.properSum CoefficientFibre.proper
  rw [Subsingleton.elim (A.C.lowerFibre k p) 0, map_zero]

theorem GeometricTrace.proper_of_torus (T : GeometricTrace A) : T.proper = 0 := by
  have := CoefficientCase.noProper_of_torus i ht
  rw [proper, finsum_of_isEmpty]

theorem GeometricTrace.residual_of_torus (T : GeometricTrace A)
    (h : A.G.toMultipleGroup.IsQuasiSplit) : T.residual h = T.invariant := by
  rw [residual, T.proper_of_torus i ht, sub_zero]

variable (hs : A.T.LocallyFinite {p | A.C.invariant orbital p ≠ 0})

/-- The trace given by the sole geometric term of a torus. There are no
smaller auxiliary groups on which to choose stable traces. -/
def CoefficientCase.torusTrace : GeometricTrace A where
  invariant := IsLinearMap.mk' _ ((geometricExpansion A.C).1 orbital
    (CoefficientCase.support_of_torus i ht orbital hs)).1
  transfer e := ((CoefficientCase.noProper_of_torus i ht).false e).elim
  onMatch e := ((CoefficientCase.noProper_of_torus i ht).false e).elim
  lower e := ((CoefficientCase.noProper_of_torus i ht).false e).elim

theorem TraceExpansion.invariantInput_of_torus_iff {I : Type*} (Y : TraceExpansion A I) :
    Y.InvariantInput ↔ Y.trace.invariant = (CoefficientCase.torusTrace i ht hs).invariant := by
  have empty := OrbitalLevis.isEmpty_of_torus i ht Y.levis
  constructor
  · intro h
    apply LinearMap.ext
    intro f
    have he := h.1 f
    rw [finsum_of_isEmpty] at he
    exact sub_eq_zero.mp he
  · intro h
    refine ⟨fun f => ?_, fun j => (empty.false j).elim⟩
    rw [finsum_of_isEmpty, h]
    exact sub_self _

theorem CoefficientCase.residualForm_of_torus (k : GeometricRange)
    (h : A.G.toMultipleGroup.IsQuasiSplit) (f : A.T.space) :
    A.C.residualForm k h f = A.C.invariantForm k f := by
  have hzero : A.C.properSum k = 0 := funext (CoefficientCase.properSum_of_torus i ht k)
  rw [CoefficientFamilies.residualForm, hzero, DistributionBasis.blockSum]
  exact sub_eq_self.mpr (finsum_eq_zero_of_forall_eq_zero fun _ => rfl)

variable {I : Type*} (Y : TraceExpansion A I) (hy : Y.InvariantInput)

include hy

theorem TraceExpansion.invariant_of_torus (f : A.T.space) :
    Y.trace.invariant f = A.C.invariantForm orbital f := by
  rw [(Y.invariantInput_of_torus_iff i ht Y.support.1).mp hy]
  rfl

theorem TraceExpansion.residual_of_torus (h : A.G.toMultipleGroup.IsQuasiSplit)
    (f : A.T.space) :
    Y.trace.residual h f = A.C.residualForm orbital h f := by
  rw [Y.trace.residual_of_torus i ht, CoefficientCase.residualForm_of_torus i ht,
    Y.invariant_of_torus i ht hy]

/-- On a torus with zero stably null space, the invariant expansion already
determines the stable trace on the image of the cuspidal tests. -/
theorem TraceExpansion.hatStable_of_torus (h : A.G.toMultipleGroup.IsQuasiSplit)
    (hn : A.D.stablyNull = ⊥) (φ : ↥A.D.Δ → ℂ)
    (hφ : ∃ g ∈ TraceProducts.cuspidal Y.tests, ∀ δ : ↥A.D.Δ, A.D.endoscopic δ.val g = φ δ) :
    Y.hatStable h φ = ∑ᶠ δ, A.C.stable orbital h δ * φ δ := by
  refine basisTrace_apply _ _ _ _ ?_ φ hφ
  intro f _
  have cover : A.C.Covers orbital Set.univ A.D.Δ :=
    ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ δ _ => by
      change A.D.stablyNull ≤ LinearMap.ker (A.D.endoscopic δ)
      exact hn ▸ bot_le⟩
  rw [Y.residual_of_torus i ht hy h f,
    (((geometricExpansion A.C).1 orbital Y.support).2.2.2.2.2 _ _ cover).2.2.1 h f,
    ← finsum_set_coe_eq_finsum_mem]
  rfl

end Langlands.Stabilization.Geometric
