import Langlands.Stabilization.Geometric.Descent.RepresentativeRatios
import Langlands.Stabilization.Geometric.Descent.RationalTransport
import Langlands.Stabilization.Geometric.Descent.SemisimpleCentralizerProof

/-! # Descent when lifted conjugation fixes the unipotent classes -/

noncomputable section

open Langlands.Global Langlands.TraceFormula
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

attribute [local instance] GeometricTests.partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_locallyCompact
  GlobalCentralTorus.domain_secondCountable

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q}
    {j : G.Indices S} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {k : H.Indices S} {Z : GlobalCentralTorus H} {ζ : Z.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

namespace LocalDescendant

/-- All local lifts preserve the ordinary conjugacy class of each unipotent tuple. -/
def FixesUnipotentClasses (d : LocalDescendant q x k) : Prop :=
  ∀ (l : localLifts q x) (y : H.ComponentPoints S k),
    (∀ v : S, ((H.localGroup v.val).component (k v)).Unipotent (y v)) →
    IsConj y (d.liftAut l y)

theorem fixesUnipotentClasses_of_subsingleton (d : LocalDescendant q x k)
    (hs : Subsingleton (LocalRationalComponents x)) : d.FixesUnipotentClasses := by
  intro l y _
  obtain ⟨t, ht⟩ := d.pointsEquiv.surjective ⟨l, hs.elim _ _⟩
  have he : d.inclusion t = l.val := congrArg (fun b => b.val.val) ht
  refine isConj_iff.mpr ⟨t, d.inclusion_injective ?_⟩
  rw [map_mul, map_mul, map_inv, d.inclusion_liftAut, he]
  rfl

namespace FixesUnipotentClasses

variable {d : LocalDescendant q x k} (h : d.FixesUnipotentClasses)

include h in
theorem isConj {l : localLifts q x} {a b : UnipotentLift D k}
    (he : d.ConjugateAt l.val a b) : IsConj a.point.val b.point.val := by
  obtain ⟨t, ht⟩ := he
  refine (h l a.point.val a.unipotent).trans (isConj_iff.mpr ⟨t, d.inclusion_injective ?_⟩)
  rw [map_mul, map_mul, map_inv, d.inclusion_liftAut]
  rw [map_mul, MulAut.mul_apply, MulAut.conj_apply (d.inclusion t)] at ht
  exact ht

include h in
/-- The original orbital label supplies the ratio on a lift. -/
theorem transportable (a : UnipotentLift D k) : d.Transportable a := by
  intro l
  let y := d.liftPoint l a
  have hc : IsConj a.point.val y.val := h l _ a.unipotent
  obtain ⟨u, hu⟩ := isConj_iff.mp hc
  obtain ⟨g, hg⟩ := (Z.heightCorrection T.arch).conjugator k a.point.val y.val
    (fun v => isConj_iff.mpr ⟨u v, congrFun hu v⟩)
  have he : Z.orbit (Z.domain S) k y.val = a.orbit.val := by
    apply Z.orbit_eq_of_point (x := ⟨k, y.val⟩)
    rw [← a.normalized.represents]
    refine ⟨1, g, congrArg (Sigma.mk k) ?_⟩
    rw [map_one, one_mul, hg]
  have hy : y = twistedConj (MonoidHom.id _) g⁻¹ a.point := by
    apply Subtype.ext
    rw [twistedConj_apply, inv_inv]
    exact hg.symm
  have hm : ∃ m : OrbitalLift.QuotientMeasure y, D.OrbitalRatio a.orbit m a.ratio := by
    rw [hy] at he ⊢
    exact ⟨a.measure.move g⁻¹, he,
      fun f => (a.measure.move_integrable g⁻¹ _).mpr (a.normalized.integrable f),
      fun f => (a.measure.move_eval g⁻¹ _).trans (a.normalized.value_eq f)⟩
  obtain ⟨m, hm⟩ := hm
  obtain ⟨s, hs⟩ := RepresentativeRatios.rescale hm (d.liftMeasure l a)
  exact ⟨⟨y, fun v => d.liftAut_unipotent l _ v (a.unipotent v), a.orbit, a.identity,
    d.liftMeasure l a, s, hs⟩, d.inclusion_liftAut l _, ⟨d.liftTransport l a⟩⟩

end FixesUnipotentClasses
end LocalDescendant

variable {χ : q.globalKernel.Character} {U : GeometricTests χ S} {A : DistributionBasis χ S U}
    {e : A.Γ} (X : InvariantTerm.{u,v,w,r} A e)
    {hb : UnipotentBoundedStatement.{u}} {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}
    {M : UnipotentIndices.Ratios X.D X.l hb hS}

theorem InvariantTerm.imageCentralizer_connected (hsc : Q.toMultipleGroup.SimplyConnectedDerived) :
    ConnectedSpace (fullCentralizer (Q.component (q.index X.i)).reductive X.image).group.X.left := by
  have hs := X.semisimple.map (D := Q.component (q.index X.i)) (q.map X.i)
  exact ((semisimpleCentralizer F _ (Q.component (q.index X.i)).reductive X.image
    (((Q.component (q.index X.i)).semisimple_iff _).mp hs)).2 (hsc _)).connectedSpace

theorem InvariantTerm.fixed_of_simplyConnectedDerived (hsc : Q.toMultipleGroup.SimplyConnectedDerived) :
    X.d.FixesUnipotentClasses :=
  X.d.fixesUnipotentClasses_of_subsingleton (subsingleton_localRationalComponents
    (connected_localCentralizer (q.index X.i) X.image _ (q.quotientAt_eq S X.i X.s)
      (X.imageCentralizer_connected hsc)))

/-- Conjugate normalized rows have the same index. No invariance of the
raw function under outer automorphisms is needed. -/
theorem InvariantTerm.preservesRows_of_fixed (h : X.d.FixesUnipotentClasses)
    (N : NormalizedRows M.lifts (X.H.indices S X.l)) (a : RawInvariant X.character S) :
    X.PreservesRows N a := by
  intro g l hl b c hbc
  have he := M.distinct N b c (h.isConj hbc)
  subst c
  exact ⟨rfl, LocalDescendant.transport_of_conjugateAt X.compatible (determinesMeasure X.D _)
    (h.transportable _) (N.detects b) hbc rfl⟩

end Langlands.Stabilization.Geometric.Descent
