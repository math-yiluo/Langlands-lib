import Langlands.Endoscopy.Weighted.PairedSimpleEvaluation
import Langlands.Endoscopy.Weighted.PairedNearbyDescent
import Langlands.Endoscopy.Weighted.DiagonalBranchList

/-! # Paired auxiliary tables on a diagonal model -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.PairedCut
open Nonstandard Ngo LocalField InvariantCoordinates RootInduction RootInduction.DiagonalModel
open scoped ValuativeRel

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

variable {Γ : Type v} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {V : Type w} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters A}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {π : UnramifiedQuotient F Γ} {p : ℕ} [Fact p.Prime] [CharP F p]
  (hd : LeviDirections ρ.first M.first) (he : InvariantFrame ρ.first e)
  (hp : ψ.LatticeCompatible p) (hw : ¬ p ∣ Nat.card A.datum.weylGroup)
  {r : ℕ} [NeZero r] {D : (trivial M.levi₁).DiagonalModel π r}
  {Z : ToralPoint A (SeparableClosure F)} {N m : ℕ} {J : D.Jet Z N}
  {x : Fin (Module.finrank ℤ A.X) → D.twist.P.Pair} {hx : J.Sections m x}
  (R : TameResultant D.k A.datum (trivial M.levi₁).endoscopicDatum)
  (ht : Transverse.{u,v,u} D R x) (T : D.BranchList p hx)

/-- The split place and one branch per exceptional place, with the degrees
and evaluation points read from the same section. -/
structure BranchTables (e : V ≃ₗ[ℝ] RealCocharacters A) where
  split : Table M
  exceptional : ↥(D.exceptionalPlaces hx) → Table M
  at_split : split.AtEvaluation e D.splitAuxiliary.degree
    (D.splitAuxiliary.evaluation hx R ((splitAuxiliary_order hx R).le.trans zero_le_one))
  at_exceptional (q) : (exceptional q).AtEvaluation e (T.branch q).toBranch.degree
    ((T.branch q).toBranch.evaluation hx R (T.order ht q).2)

namespace BranchTables

include hd hp hw in
theorem nonempty (e : V ≃ₗ[ℝ] RealCocharacters A) : Nonempty (BranchTables R ht T e) := by
  obtain ⟨Y, hy⟩ := Table.exists_atEvaluation hd hp hw e D.splitAuxiliary.degree
    (D.splitAuxiliary.evaluation hx R ((splitAuxiliary_order hx R).le.trans zero_le_one))
  have hxq (q : ↥(D.exceptionalPlaces hx)) :=
    Table.exists_atEvaluation hd hp hw e (T.branch q).toBranch.degree
      ((T.branch q).toBranch.evaluation hx R (T.order ht q).2)
  exact ⟨Y, fun q => (hxq q).choose, hy, fun q => (hxq q).choose_spec⟩

omit [Fact p.Prime] [CharP F p]
variable {R ht T} (U : BranchTables R ht T e)

/-- The split factor is first, followed by the exceptional factors in the
order of the enumeration of places downstairs. -/
def tables : List (Table M) := U.split :: T.places.map U.exceptional

theorem length_tables : U.tables.length = T.places.length + 1 := by
  rw [tables, List.length_cons, List.length_map]

include he in
theorem removable : ∀ Y ∈ U.tables, Y.Removable hd := by
  intro Y hY
  rcases List.mem_cons.mp hY with rfl | hy
  · exact U.at_split.removable hd he
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
    exact (U.at_exceptional q).removable hd he

/-- Match the convolution of the retained table and all the auxiliary tables. -/
def Whole (X : Table M) : Prop :=
  (X.product (Table.productList hd e U.tables) hd e).Matches hd

include he in
theorem Whole.compared {U : BranchTables R ht T e} {X : Table M} (h : U.Whole hd X) :
    X.Compared hd e :=
  ⟨U.tables, U.removable hd he, h⟩

end BranchTables
end Langlands.Endoscopy.Weighted.PairedCut
