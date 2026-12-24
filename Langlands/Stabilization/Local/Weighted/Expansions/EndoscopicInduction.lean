import Langlands.Stabilization.Local.Weighted.Expansions.RowInduction
import Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicCoefficient
import Langlands.Stabilization.Local.Weighted.DescentDiagram

/-! # Induction and the transfer of stable germ coefficients -/

noncomputable section
open Classical Filter Langlands.Endoscopy.Weighted.LogGerm
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z a b h

variable {A B : Tests.{u,v}} {p : Filter A.Index} {q : Filter B.Index}
  {W : Type w} [Group W] [TopologicalSpace W]
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {N : ℕ}
  {E : Type a} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I K I' K' : Type} [Fintype I] [Fintype K] [Fintype I'] [Fintype K']
  {L₀ : WeightedTransfer A W} {M₀ : WeightedTransfer B W}
  {P₀ : CoefficientTransfer p L₀ F K K'} {Q : CoefficientTransfer q M₀ F I I'}

namespace EndoscopicRow

variable (Y : EndoscopicRow.{u,v,w,x,y} Q N)

/-- Stable tensor before transfer, summed over the classes lifting `J`. -/
def source (i : Y.U) (J : Submodule ℤ (I → ℤ)) (δ : stableFibre Q.p' Q.s) :
    Germ (atOne F I') ℂ ⊗[ℂ] (stableFibre Q.p' Q.s ⧸ stableAnn Q.p' Q.s (Y.r' i)) :=
  ∑ J' : Y.above i J, includeGerm _ _ (Y.smaller i J'.val (Finset.mem_filter.mp J'.prop).1 δ)

/-- Pullback by the split isogeny together with transfer on the quotient. -/
def push (i : Y.U) := TensorProduct.map Q.e.toLinearMap
  (Q.quotient Y.r (Y.E i) (Y.r' i) (Y.square i))

end EndoscopicRow

/-- The descent parameters and the two constant terms. The upper parameter
set contains the elliptic terms. In each lower set `none` records a
nonelliptic projection. `stable` is induction on the primed stable fibre. -/
structure EndoscopicDiagram (D : LeviRootRestriction E I K)
    (Y : EndoscopicRow.{u,v,w,x,y} Q N) (X : D.levis → EndoscopicRow.{u,v,w,x,y} P₀ N)
    (H : Type h) [CommGroup H]
    extends DescentDiagram D.levis Y.U (fun l => Option (X l).U) E H where
  spaces : G = D.aG ∧ R = D.aR ∧ M = D.aM ∧
    ∀ l, L l = l.val
  roots : Y.S = D.T ∧ Y.n = D.n ∧ ∀ l, (X l).S = D.lower l ∧ (X l).n = D.n
  indices : m = matrixCenterIndex M₀.datum ∧ r = matrixCenterIndex L₀.datum
  top : ∀ i, ambientElliptic i ∧ ambientIndex i = matrixCenterIndex (Y.E i).datum
  absent : ∀ l, ¬ leviElliptic l none
  present : ∀ l j, leviElliptic l (some j) ∧
    leviIndex l (some j) = matrixCenterIndex ((X l).E j).datum
  constant : B.Q →ₗ[ℂ] A.Q
  supported : ∀ f ∈ vanishing B q, constant f ∈ vanishing A p
  ann : ∀ l, orbitalAnn p (X l).r ≤ (orbitalAnn q Y.r).comap (induceAt p q constant supported)
  constant' : M₀.target.Q →ₗ[ℂ] L₀.target.Q
  square : P₀.Commutes constant M₀ constant'
  stable : stableFibre P₀.p' P₀.s →ₗ[ℂ] stableFibre Q.p' Q.s
  transpose : ∀ δ f, (stable δ).val f = δ.val (constant' f)
  stableAnn_le : ∀ l i j, project l i = some j → stableAnn P₀.p' P₀.s ((X l).r' j) ≤
    (stableAnn Q.p' Q.s (Y.r' i)).comap stable

namespace EndoscopicDiagram

variable {D : LeviRootRestriction E I K} {Y : EndoscopicRow.{u,v,w,x,y} Q N}
  {X : D.levis → EndoscopicRow.{u,v,w,x,y} P₀ N} {H : Type h} [CommGroup H]
  (C : EndoscopicDiagram D Y X H)
  (R : D.levis → Germ (atOne F K) ℂ →ₗ[ℂ] Germ (atOne F I) ℂ)

/-- Induce the unprimed quotient and restrict the logarithmic factor. -/
def transport (l : D.levis) := TensorProduct.map (R l)
  ((orbitalAnn p (X l).r).mapQ (orbitalAnn q Y.r) (induceAt p q C.constant C.supported) (C.ann l))

/-- In the primed coordinates use the restriction conjugated by the two
split isogenies. The second factor uses only stable induction. -/
def primed (l : D.levis) (i : Y.U) (j : (X l).U) (hij : C.project l i = some j) :=
  TensorProduct.map (Q.e.symm.toLinearMap ∘ₗ R l ∘ₗ P₀.e.toLinearMap)
    ((stableAnn P₀.p' P₀.s ((X l).r' j)).mapQ (stableAnn Q.p' Q.s (Y.r' i)) C.stable
      (C.stableAnn_le l i j hij))

/-- Projected stable contribution to the individual induction formula. -/
def projected (J : Submodule ℤ (I → ℤ)) (δ : stableFibre P₀.p' P₀.s) (l : D.levis) (i : Y.U) :
    (j : Option (X l).U) → C.project l i = j →
      Germ (atOne F I') ℂ ⊗[ℂ] (stableFibre Q.p' Q.s ⧸ stableAnn Q.p' Q.s (Y.r' i))
  | none, _ => 0
  | some j, hj => ∑ J' ∈ D.above l J, C.primed R l i j hj ((X l).source j J' δ)

end EndoscopicDiagram

/-- II.3.12 for the transferred terms, given the stable induction formulas
on the corresponding classes in primed coordinates. -/
def TransferredInductionStatement : Prop :=
  ∀ (A B : Tests.{u,v}) (p : Filter A.Index) (q : Filter B.Index)
    (W : Type w) [Group W] [TopologicalSpace W]
    (F : Type y) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ), 0 < N →
  ∀ (E : Type a) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (I K I' K' : Type) [Fintype I] [Fintype K] [Fintype I'] [Fintype K']
    (D : LeviRootRestriction E I K) (L : WeightedTransfer A W) (M : WeightedTransfer B W)
    (P : CoefficientTransfer p L F K K') (Q : CoefficientTransfer q M F I I')
    (Y : EndoscopicRow.{u,v,w,x,y} Q N) (X : D.levis → EndoscopicRow.{u,v,w,x,y} P N)
    (H : Type h) [CommGroup H] (C : EndoscopicDiagram D Y X H)
    (R : D.levis → Germ (atOne F K) ℂ →ₗ[ℂ] Germ (atOne F I) ℂ), D.Restricts N R →
  ∀ (J : Submodule ℤ (I → ℤ)) (δ : stableFibre P.p' P.s),
    (∀ i, Y.source i J (C.stable δ) = ∑ l : D.levis,
      C.e i l • C.projected R J δ l i (C.project l i) rfl) →
    includeGerm _ _ (rhoEndoscopicJ Y J (C.stable δ)) =
      ∑ l : D.levis, (descentD D.aG D.aR D.aM l : ℂ) • ∑ J' ∈ D.above l J,
        C.transport R l (includeGerm _ _ (rhoEndoscopicJ (X l) J' δ))

/-- The quasi-split inner identity convention is covered separately. -/
def EndoscopicInductionStatement : Prop :=
  TransferredInductionStatement.{u,v,w,x,y,a,h} ∧
  ∀ (A B : Tests.{u,v}) (p : Filter A.Index) (q : Filter B.Index)
    (s : A.Index → A.Index →₀ ℂ) (t : B.Index → B.Index →₀ ℂ)
    (W : Type w) [Group W] [TopologicalSpace W]
    (F : Type y) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ), 0 < N →
  ∀ (E : Type a) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (I K : Type) [Fintype I] [Fintype K] (D : LeviRootRestriction E I K)
    (Y : StableRow.{u,v,w,x,y,z} q t F N I W)
    (X : D.levis → StableRow.{u,v,w,x,y,z} p s F N K W)
    (O : OrbitRows.{u,v,w,x,y,z,a,b} D Y X)
    (R : D.levis → Germ (atOne F K) ℂ →ₗ[ℂ] Germ (atOne F I) ℂ), D.Restricts N R →
  ∀ (J : Submodule ℤ (I → ℤ)) (δ : stableFibre p s) (δ' : stableFibre q t),
    forgetStable q t δ' = induceAt p q O.r O.hr (forgetStable p s δ) →
    includeGerm _ _ (rhoIdentityJ Y J δ') =
      ∑ l : D.levis, (descentD D.aG D.aR D.aM l : ℂ) •
        ∑ J' ∈ D.above l J, O.transport R l J' (rhoIdentityJ (X l) J' δ)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicDiagram
#check Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicInductionStatement
