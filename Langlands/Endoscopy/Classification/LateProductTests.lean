import Langlands.Endoscopy.Classification.LateSimpleIsolation
import Langlands.Endoscopy.Classification.StableHeckeSquares

/-! # From separate transfers to a stable test at the globalized parameter -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.Classification
open GlobalPacket Packet
universe u v w i g r o d b m n k l j t e p q z s₀ c₁ c₂ α β

namespace Late

/-- The full class expansion at one radius, its map to ambient classes and a test.
These data can be compared before evaluating the contribution. -/
structure TransferredClass {F : Type} [Field F] [NumberField F] (Z : HeckeStage F) where
  Y : HeckeStage F
  map : ↥(Y.U.CA Y.D) → Z.U.CA Z.D
  classes : Y.U.ClassParts Y.D
  test : Y.D.space

/-- Twisted stabilization and inputs at the resulting class expansions. The
specified ordinary test must itself match the linear test on the chosen simple
member, after identifying the stage, embedding and class expansion. -/
def SimpleOrigin {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{d}} {N : ℕ} {Z : HeckeStage F}
    (P : HeckeParameter Z K A N) (R : HeckeRanks F K A) (ψ : LinearParameters A N)
    (Y : TransferredClass Z) (target : ℂ) : Prop :=
  ∃ (E : Type j) (W : Type t) (_ : Group W) (_ : TopologicalSpace W)
    (L : TwistedMatrixLGroup W) (a : W → ComplexGL L.n) (B : HeckeSystem Z E)
    (I : ℝ → Z.D.space →ₗ[ℂ] ℂ) (U : ℝ → Z.U.LevelParts Z.D) (S : ℝ → B.Forms),
    B.Stabilizes I U S ∧ ∀ C U' C', B.Expansions I U S C U' C' →
      ∃ (J : B.SimpleFamily P C' L a) (i : J.simple) (f : Z.D.space) (y : B.Tests)
        (pred : E → ℂ) (D : J.Determinants) (g : (B.Y i.val).D.space),
        (∀ e, (B.M e).Matches f (y e)) ∧ (B.M i.val).Matches f g ∧
        Y = ⟨B.Y i.val, (B.M i.val).T.transfer.val, C' (P.t ψ) i.val, g⟩ ∧
        pred i.val = target ∧ P.HasDeterminant ψ (D.η i) ∧ (D.η i ≠ 1 ∨ Odd N) ∧
        TwistedEvaluation.{d,c₁,c₂,n,j,t} P R ψ B C C' J i f y pred

end Late

namespace PacketTable.SimpleLifts.Assembly
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x}
    {places : D.Places} (A : SimpleLifts.Assembly places)

/-- At cofinally many levels, give one matched representative per datum.
There is no zero-test condition at inactive data. -/
def SeparateTransfers (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    {R : PairFactors A.globalization.blocks} (h : R.Signs) (C' : ℝ → M.system.Classes)
    (f : M.X.D.space) (T : A.globalization.Cmp → ℂ) : Prop :=
  let Γ := A.globalization
  let ψ := M.embed.parameter Γ.blocks Γ.degree
  let q₀ := M.transfer.transfer.val
  let V := M.system.contribution M.P q₀ C' ψ
  ∀ S₀ : Finset (FinitePlace M.F), ∃ (S : Finset (FinitePlace M.F))
      (L : Late.StableLifts.{b,m,n} Γ.blocks x.G.kind M.system S),
    S₀ ⊆ S ∧ L.original.val ∈ M.system.active S ∧
    ∀ a : L.data, ∃ y : (M.system.Y a.val).D.space,
      (M.system.M a.val).Matches f y ∧
      (a = L.original →
        Late.SimpleOrigin.{d,n,j,t,c₁,c₂} M.P M.ranks ψ
          ⟨M.system.Y a.val, q₀ ∘ (M.system.M a.val).T.transfer.val, C' (M.P.t ψ) a.val, y⟩
          (Late.Slice.scalar (s := Γ.blocks) (k := x.G.kind) *
            (h.epsilon (Late.arthur Γ.blocks x.G.kind).val * T 0)) ∨
        Late.Supplement.Defect.{u,v,w,i,g,r,o,j,t,k,e,p,q,z,s₀} places h
          (Y₀ := M.system.Y a.val) (V a.val) y (T 0)) ∧
      (a ≠ L.original → ∃ σ,
        Late.ProperValue.{d,c₁,c₂,n,b} M.P M.ranks ψ M.system q₀ C' a.val y σ (L.orbits.parts a)
          (fun r => parityCharacter (Late.splitParity R (L.vector a r)))
          (fun r => T (L.orbits.element a r)))

end PacketTable.SimpleLifts.Assembly

/-- Specialize twisted stabilization on the principal datum and the lower
inductions on the proper data, selecting one common level and family of tests. -/
def LateProductTestsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x}
    {places : D.Places} (A : PacketTable.SimpleLifts.Assembly places)
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    {R : PairFactors A.globalization.blocks} (h : R.Signs),
    ∀ C U' C', M.system.Expansions M.I M.levels M.stable C U' C' →
    ∀ f T, A.SeparateTransfers.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M h C' f T →
      A.StableTest.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M h C' f T

end Langlands.Endoscopy.Classification
