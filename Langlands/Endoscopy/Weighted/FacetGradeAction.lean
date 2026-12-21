import Langlands.Endoscopy.Weighted.FacetHeightLaw

/-! # Recovering the action on a Levi grade from a larger grade -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {I R R₀ S : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v : ToralPoint D ℚ} {d : ℚ}

namespace Transport.Restricts

variable {h : R ⊆ R₀} (s : t₀.Restricts t h)

include s in
theorem index_mem (τ : TameOperator k) (a : R₀) : (t₀.index τ a).val ∈ R ↔ a.val ∈ R := by
  constructor
  · intro ha
    let b : R := ⟨_, ha⟩
    have eq : Set.inclusion h ((t.index τ).symm b) = a := by
      apply (t₀.index τ).injective
      rw [← s.index, Equiv.apply_symm_apply]
    rw [← eq]
    exact ((t.index τ).symm b).property
  · intro ha
    have eq := s.index τ ⟨_, ha⟩
    change Set.inclusion h _ = t₀.index τ a at eq
    rw [← eq]
    exact (t.index τ ⟨_, ha⟩).property

include s in
theorem insert_mem_grade (z : t.grade v d) :
    (z.val.1, insertRoots h z.val.2) ∈ t₀.grade v d := by
  obtain ⟨ht, hr, et, er⟩ := z.property
  refine ⟨ht, ?_, ?_, ?_⟩
  · intro a ha
    by_cases he : a.val ∈ R
    · exact (dite_eq_left he).trans (hr ⟨_, he⟩ ha)
    · exact dite_eq_right he
  · intro τ χ
    rw [← s.weight]
    exact et τ χ
  · intro τ a
    by_cases he : a.val ∈ R
    · let b : R := ⟨_, he⟩
      change insertRoots h z.val.2 (t₀.index τ (Set.inclusion h b)) =
        (t₀.residue τ (Set.inclusion h b) : AlgebraicClosure k) *
          τ.onGrade (rootDepth v d (Set.inclusion h b)) (insertRoots h z.val.2 (Set.inclusion h b))
      rw [← s.index, ← s.residue]
      simp only [insertRoots, Set.inclusion, dite_eq_left (t.index τ b).property,
        dite_eq_left b.property]
      exact er τ b
    · have hn : (t₀.index τ a).val ∉ R := mt (s.index_mem τ a).mp he
      simp [insertRoots, he, hn]

/-- Extend by zero outside the Levi roots. -/
def gradeEmbedding (s : t₀.Restricts t h) (v : ToralPoint D ℚ) (d : ℚ) :
    t.grade v d ↪ t₀.grade v d where
  toFun z := ⟨_, s.insert_mem_grade z⟩
  inj' := by
    intro a b hab
    have e := congrArg Subtype.val hab
    apply Subtype.ext
    refine Prod.ext (congrArg (fun z : Residues R₀ k => z.1) e) ?_
    funext i
    have hi : insertRoots h a.val.2 (Set.inclusion h i) =
        insertRoots h b.val.2 (Set.inclusion h i) :=
      congrFun (congrArg Prod.snd e) _
    simpa [insertRoots, Set.inclusion, i.property] using hi

/-- Evaluate the restriction of a permutation where it preserves the embedded grade. -/
def pullAction (s : t₀.Restricts t h) (σ : Equiv.Perm (t₀.grade v d))
    (z : t.grade v d) : t.grade v d :=
  Function.invFun (s.gradeEmbedding v d) (σ (s.gradeEmbedding v d z))

end Transport.Restricts

namespace Inherited.At

variable [Finite k] {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v}
  {U : Y.At Z} {U₀ : Y₀.At Z₀} (i : U.Inclusion U₀)

namespace Inclusion

theorem embed_reduce (hc : Y₀.f.Restricts Y.f i.sub i.j) (X : Y.f.lattice v d) :
    i.transport.gradeEmbedding v d (Y.f.reduce v d t (U.compact.range_eq d).le X) =
      Y₀.f.reduce v d t₀ (U₀.compact.range_eq d).le
        ⟨Lie.targetMapLinear i.j F X.val, (hc.lattice v d _).mpr X.property⟩ :=
  Subtype.ext (hc.leading v d X).symm

theorem embed_action (hc : Y₀.f.Restricts Y.f i.sub i.j) (y : U.compact.K) (z : t.grade v d) :
    i.transport.gradeEmbedding v d (U.action d y z) =
      i.action d y (i.transport.gradeEmbedding v d z) := by
  obtain ⟨X, rfl⟩ := Y.f.reduce_surjective v d t (U.compact.range_eq d) z
  change i.transport.gradeEmbedding v d (U.compact.red y • _) = U₀.compact.red (i.map y) • _
  rw [← U.compact.equivariant, i.embed_reduce hc, i.embed_reduce hc, ← U₀.compact.equivariant]
  apply congrArg
  apply Subtype.ext
  exact GeometricLie.target_smul Y.C.G i.j y.val X.val

theorem pull_action (hc : Y₀.f.Restricts Y.f i.sub i.j) (y : U.compact.K) (z : t.grade v d) :
    i.transport.pullAction (i.action d y) z = U.action d y z := by
  unfold Transport.Restricts.pullAction
  rw [← i.embed_action hc, Function.leftInverse_invFun (i.transport.gradeEmbedding v d).injective]

theorem inflate_action (hc : Y₀.f.Restricts Y.f i.sub i.j) (y : U.compact.K)
    (φ : t.grade v d → ℂ) (X : RationalLie.Space Y.C.G) :
    Y.f.inflate (U.compact.range_eq d) φ (y.val • X) =
    Y.f.inflate (U.compact.range_eq d) (fun z => φ (i.transport.pullAction (i.action d y) z)) X := by
  have he : y.val • X ∈ Y.f.lattice v d ↔ X ∈ Y.f.lattice v d := by
    constructor
    · intro h
      simpa only [Subgroup.coe_inv, inv_smul_smul] using U.compact.stable d y⁻¹ ⟨_, h⟩
    exact fun h => U.compact.stable d y ⟨_, h⟩
  unfold Chart.Coordinates.inflate
  by_cases hx : X ∈ Y.f.lattice v d
  · simp only [dite_eq_left (he.mpr hx), dite_eq_left hx, i.pull_action hc]
    exact congrArg φ (U.compact.equivariant d y ⟨X, hx⟩)
  rw [dite_eq_right (mt he.mp hx), dite_eq_right hx]

end Inclusion
end Inherited.At
end Langlands.Endoscopy.Weighted.Facet
