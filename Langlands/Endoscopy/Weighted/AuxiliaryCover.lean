import Langlands.Endoscopy.Weighted.AuxiliaryDescent
import Langlands.Endoscopy.Weighted.CoverPresentation

/-! # Central translates and cover presentations at the auxiliary nodes -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified
open RationalLie CentralProjection
open scoped ValuativeRel

universe v w e k a b d s t u z l a' b' i' j' k'

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {P : InducedRegular.{a,b,d,0,e,0} F} {j : P.L.rows.regular} {n : P.Y}

/-- Auxiliary matching at the given regular argument, prior to choosing
any central translate. -/
structure AuxiliaryArgument (P : InducedRegular.{a,b,d,0,e,0} F) (j : P.L.rows.regular) (n : P.Y) where
  C : Type t
  [top : TopologicalSpace C]
  p : P.B.Index → C
  rows : AuxiliaryRows (P.aux n) p {j.val}

namespace AuxiliaryArgument
attribute [instance] top
variable (A : AuxiliaryArgument.{e,a,b,d,t} P j n)

abbrev index : A.rows.m.regular := ⟨j.val, A.rows.sub (Set.mem_singleton _)⟩

/-- Every summand with nonzero coefficient has an integral presentation
on a class missing the unit, for every central translate. -/
def Misses : Prop :=
  ∃ T : OrbitalTopology (P.aux n).ordinary, ∀ c, ∀ i ∈ (A.rows.translatedRow A.index c).support,
    ∃ δ H x, @IsUnitEvaluation.{a,b,e,0,0} F _ _ _ _ (P.aux n).aux (P.aux n).ordinary T.topX
      ((P.aux n).aux.eval i) δ H x ∧ ∀ g, (P.aux n).ordinary.space.conj g δ ∉ (P.aux n).ordinary.coset

omit [CharZero F] in
theorem offUnit (h : A.Misses) : P.OffUnit j n := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun c => ?_⟩
  rw [show j.val = A.index.val from rfl, A.rows.atCenter_row, Finsupp.linearCombination_apply]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hT c i hi))

end AuxiliaryArgument

/-- In the contributing case identify the character-weighted auxiliary
row on indices and use a cover for that ordinary transfer. -/
structure AuxiliaryCover (P : InducedRegular.{a,b,d,0,e,0} F) (j : P.L.rows.regular) (n : P.Y)
    extends AuxiliaryArgument.{e,a,b,d,t} P j n where
  c : (P.aux n).C
  height : rows.height.UnitFiber j.val c
  Q : InducedRegular.{a,b,d,0,e,0} F
  q : Q.L.rows.regular
  coeff : (⟨(P.aux n).aux, (P.aux n).ordinary, rows.translatedRow toAuxiliaryArgument.index c⟩ :
      Σ B : Tests.{a,b}, Ordinary B × (B.Index →₀ ℂ)) =
    ⟨Q.A, Q.R, (↑((P.aux n).χ c) : ℂ) • Q.L.rows.coeff q⟩
  cover : CoverPresentation.{v,w,e,k,a,b,d,s} Q q

namespace AuxiliaryCover
variable (A : AuxiliaryCover.{v,w,e,k,a,b,d,s,t} P j n)

theorem expansion {Λ : Type*} [Fintype Λ] {W : Λ → LieDescentRow.{0,a',b',i',j',k'} F}
    (h : LieDescentRow.Groups W (A.Q.transferTerm A.q)) : P.CenterExpansion j n W := by
  have hp := P.comparison unitEvaluation.2.2 movingOrder
  have hq := A.Q.comparison unitEvaluation.2.2 movingOrder
  exact InducedRegular.center_of_transfer hp hq A.height
    (A.rows.liftAt A.index A.c hq A.coeff) h

theorem cancellation (hc : ToralOrbitClosedStatement.{0})
    (hr : CoverReductionStatement.{0}) (ht : CoverTorusMeasuresStatement.{0})
    (h : A.cover.Ramified) :
    ∃ (Λ : Type e) (_ : Fintype Λ) (W : Λ → LieDescentRow.{0,0,0,e,e,k} F),
      P.CenterExpansion j n W ∧ ∀ r, (W r).Cancels := by
  obtain ⟨Λ, f, W, hg, hh⟩ := A.cover.cancellation hc hr ht h
  exact ⟨Λ, f, W, A.expansion hg, hh⟩

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {p : ℕ} {P₀ : InducedRegular.{a,b,d,0,e,0} U.F} {j₀ : P₀.L.rows.regular} {n₀ : P₀.Y}
  (B : AuxiliaryCover.{v,w,e,k,a,b,d,s,t} P₀ j₀ n₀)
  (R : CompactLieData.{0,u,l,z,a',b',i',j',k'} U p)

theorem barred (hc : ToralOrbitClosedStatement.{0})
    (hr : CoverReductionStatement.{0}) (ht : CoverTorusMeasuresStatement.{0})
    (h : B.cover.Barred R) : P₀.CenterExpansion j₀ n₀ R.barredRow :=
  B.expansion (B.cover.groups R hc hr ht h)

end AuxiliaryCover
end Langlands.Endoscopy.Weighted.Unramified
