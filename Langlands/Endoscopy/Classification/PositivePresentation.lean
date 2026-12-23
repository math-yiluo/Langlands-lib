import Langlands.Endoscopy.Classification.ExtendedParameters
import Langlands.Endoscopy.Classification.ProperInduction
import Langlands.Endoscopy.CoTempered.MiddleParameters

/-! # Positive exponents and the bounded residual parameter -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Parameter.GlobalGL Matrix CoTempered.PacketCoordinates
open scoped Classical
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W]

/-- Canonical identification of the two Weil groups over the same extension. -/
def Index.sameWeil (G H : Index (Quadratic W)) (h : G.extension = H.extension) :
    G.Weil ≃* H.Weil := by
  cases G <;> cases H <;> simp only [Index.extension, Option.some.injEq,
    reduceCtorEq] at h
  all_goals try subst_vars
  all_goals exact MulEquiv.refl _

namespace PacketTable
variable {G : Index (Quadratic W)} [IsTopologicalGroup G.Weil]

/-- One nonempty general linear factor, allowing several bounded blocks to have
one exponent. The trace test counts each copy. -/
structure PositiveFactor (B : PacketTable.{u,v,w,i,g,r,o} G.extension) where
  exponent : ℝ
  positive : 0 < exponent
  blocks : Multiset B.C.Block
  dim_pos : 0 < B.C.dimension blocks
  ρ : ARep nonarchimedean G.Weil (B.C.dimension blocks)
  trace_eq : ∀ z, Matrix.trace (ρ.val z).val =
    (blocks.map fun b => Matrix.trace ((B.block G rfl b).val z).val).sum

namespace PositiveFactor
variable {B : PacketTable.{u,v,w,i,g,r,o} G.extension} (F : PositiveFactor (G := G) B)

abbrev dim := B.C.dimension F.blocks
abbrev Space := Fin F.dim → ℂ

/-- Action of the positive summand in standard coordinates. -/
def up (ν : WeilNorm G.Weil) (z : ASource nonarchimedean G.Weil) (x : F.Space) : F.Space :=
  ((ν.norm z.1.1 ^ F.exponent : ℝ) : ℂ) • ((F.ρ.val z).val *ᵥ x)

/-- Action of its conjugate contragredient when the norm is invariant. -/
def down (ν : WeilNorm G.Weil) (z : ASource nonarchimedean G.Weil) (x : F.Space) : F.Space :=
  ((ν.norm z.1.1 ^ (-F.exponent) : ℝ) : ℂ) •
    ((((F.ρ.val ((familyConj G).c z))⁻¹).val)ᵀ *ᵥ x)

end PositiveFactor

/-- A decomposition of an enlarged parameter in the open chamber. The factors
are ordered starting at the residual group. The split even torus endpoint is
allowed here, without asserting it gives a proper connected parabolic. -/
structure PositivePresentation (B : PacketTable.{u,v,w,i,g,r,o} G.extension)
    (ν : WeilNorm G.Weil) (x : G.PlusParam) where
  nontrivial : ∃ w, 1 < ν.norm w
  invariant : ∀ z, ν.norm ((familyConj G).c z).1.1 = ν.norm z.1.1
  residual : Key G.extension
  same : G.SameFamily residual.G
  t : ℕ
  nonempty : 0 < t
  gl : Fin t → PositiveFactor (G := G) B
  chamber : StrictMono (fun j => (gl j).exponent)
  base : ARep nonarchimedean residual.G.Weil residual.G.degree
  base_eq : aClassOf base = residual.ψ.val
  total : PlusRep nonarchimedean G.Weil G.degree
  total_eq : plusClassOf total = x.val
  split : (Fin G.degree → ℂ) ≃ₗ[ℂ] (Fin residual.G.degree → ℂ) ×
    (∀ j, (gl j).Space) × (∀ j, (gl j).Space)
  intertwines : ∀ z y, split ((total.val z).val *ᵥ y) =
    ((base.val ((G.sameWeil residual.G residual.field_eq.symm z.1.1,z.1.2),z.2)).val *ᵥ (split y).1,
     fun j => (gl j).up ν z ((split y).2.1 j), fun j => (gl j).down ν z ((split y).2.2 j))

namespace PositivePresentation
variable {B : PacketTable.{u,v,w,i,g,r,o} G.extension} {ν : WeilNorm G.Weil}
    {x : G.PlusParam} (p : PositivePresentation B ν x)

theorem balance : G.degree = p.residual.G.degree + 2 * ∑ j, (p.gl j).dim := by
  simpa only [PositiveFactor.Space, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, two_mul] using p.split.finrank_eq

theorem gl_smaller (j : Fin p.t) : (p.gl j).dim < G.degree := by
  have h := Finset.single_le_sum (f := fun j => (p.gl j).dim) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)
  have h' : 0 < (p.gl j).dim := (p.gl j).dim_pos
  have := p.balance
  omega

theorem smaller : p.residual.G.Smaller G := by
  have h : 0 < ∑ j, (p.gl j).dim := Finset.sum_pos (fun j _ => (p.gl j).dim_pos)
    ⟨⟨0,p.nonempty⟩,Finset.mem_univ _⟩
  have := p.balance
  unfold Index.Smaller
  omega

theorem residual_relations {L : LocalSystem.{u,v,w,i,g,r,o,a} W} {C : Comparisons W}
    (below : (L.claims C).Below G) : L.Relations p.residual.G p.residual.ψ := by
  obtain ⟨_,_,_,_,_,_,_,allH,_⟩ := below p.residual.G p.smaller
  exact allH p.residual.ψ

private theorem conj_arthur (a : SL₂) :
    (familyConj G).c (1,a) = (1,a) := by
  cases G with
  | unitary E n =>
    refine Prod.ext ?_ rfl
    exact map_one ((ConjugationData.ofLift E.val.ker E.property.2.1.choose
      (by change E.val (_ ^ 2) = 1; rw [map_pow, E.property.2.2])).prodTrivial SL₂).c
  | _ => rfl

private theorem split_arthur (a : SL₂) (y : Fin G.degree → ℂ) :
    p.split ((p.total.val (1,a)).val *ᵥ y) =
      ((p.base.val (1,a)).val *ᵥ (p.split y).1,
       (fun j => ((p.gl j).ρ.val (1,a)).val *ᵥ (p.split y).2.1 j),
       (fun j => ((((p.gl j).ρ.val (1,a))⁻¹).val)ᵀ *ᵥ (p.split y).2.2 j)) := by
  rw [p.intertwines]
  simp only [PositiveFactor.up,PositiveFactor.down,conj_arthur (G := G) a]
  change ((p.base.val ((G.sameWeil p.residual.G p.residual.field_eq.symm 1,1),a)).val *ᵥ (p.split y).1,
    (fun j => ((ν.norm 1 ^ (p.gl j).exponent : ℝ) : ℂ) •
      (((p.gl j).ρ.val (1,a)).val *ᵥ (p.split y).2.1 j)),
    (fun j => ((ν.norm 1 ^ (-(p.gl j).exponent) : ℝ) : ℂ) •
      (((((p.gl j).ρ.val (1,a))⁻¹).val)ᵀ *ᵥ (p.split y).2.2 j))) = _
  simp only [map_one,Real.one_rpow,Complex.ofReal_one,one_smul]
  rfl

/-- On the Langlands locus the bounded residual parameter and every untwisted
GL factor are tempered. The converse holds for the given decomposition. -/
theorem langlands_iff : x ∈ Set.range G.langlandsInclusion ↔
    p.residual.G.Tempered p.residual.ψ ∧ ∀ j, TemperedA (p.gl j).ρ := by
  rw [G.langlands_range,← p.total_eq,arthurTrivial_iff,Index.Tempered,← p.base_eq,
    temperedA_iff,← show plusClassOf (forgetBound p.base) =
      forgetBoundClass (aClassOf p.base) from rfl,arthurTrivial_iff]
  change (∀ a, p.total.val (1,a) = 1) ↔
    (∀ a, p.base.val (1,a) = 1) ∧ ∀ j, TemperedA (p.gl j).ρ
  constructor
  · intro h
    have fix (a : SL₂) (y : (Fin p.residual.G.degree → ℂ) ×
        (∀ j, (p.gl j).Space) × (∀ j, (p.gl j).Space)) :=
      p.split_arthur a (p.split.symm y)
    simp only [h, Units.val_one, one_mulVec, LinearEquiv.apply_symm_apply] at fix
    constructor
    · intro a
      apply Units.ext
      apply Matrix.mulVec_injective
      funext y
      rw [Units.val_one,one_mulVec]
      exact (congrArg Prod.fst (fix a (y,0,0))).symm
    · intro j a
      apply Units.ext
      apply Matrix.mulVec_injective
      funext y
      rw [Units.val_one,one_mulVec]
      have e := congrArg (fun z => z.2.1 j) (fix a (0,Pi.single j y,0))
      simpa only [Pi.single_eq_same] using e.symm
  · rintro ⟨h,h'⟩ a
    apply Units.ext
    apply Matrix.mulVec_injective
    funext y
    apply p.split.injective
    simp only [p.split_arthur,h,show ∀ j, (p.gl j).ρ.val (1,a) = 1 from fun j => h' j a,
      inv_one,Units.val_one,transpose_one,one_mulVec]

end PositivePresentation
end PacketTable
end Langlands.Endoscopy.Classification
