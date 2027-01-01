import Langlands.Endoscopy.Classification.LateCutValues
import Langlands.Endoscopy.Classification.LateLiftMatching

/-! # The connected comparison on the span of ordered product tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.Classification
open GlobalPacket Packet
universe u v w i g r o d b m n k l j t e p q z c₁ c₂ α β α₀ β₀

namespace PacketTable.SimpleLifts.Assembly
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {places : D.Places}
    (A : SimpleLifts.Assembly places) (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    {R : PairFactors A.globalization.blocks} (h : R.Signs) (C' : ℝ → M.system.Classes)

/-- One ordinary level and separate transfers, with prescribed values indexed
by the barred cuts. Each proper datum uses lower formulas at the actual labels. -/
def CutComparison (f : M.X.D.space) (T : A.globalization.Cmp → ℂ) : Prop :=
  let Γ := A.globalization
  let ψ := M.embed.parameter Γ.blocks Γ.degree
  let q₀ := M.transfer.transfer.val
  ∃ (S : Finset (FinitePlace M.F)) (u₀ : M.X.Level S)
      (L : Late.BlockLifts.{b,m,n} Γ.blocks x.G.kind M.system S),
    M.X.V ⊆ S ∧ includeLevel u₀ = f ∧ L.Classified ∧ L.original.val ∈ M.system.active S ∧
    ∀ a₀ : L.data, ∃ y : (M.system.Y a₀.val).D.space,
      (M.system.M a₀.val).Matches f y ∧
      (a₀ = L.original →
        A.PrincipalClass.{u,v,w,i,g,r,o,d,b,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀} M h
          ⟨M.system.Y a₀.val, q₀ ∘ (M.system.M a₀.val).T.transfer.val, C' (M.P.t ψ) a₀.val, y⟩
          (T 0)) ∧
      (a₀ ≠ L.original → ∃ (σ : HeckeData.Symmetries M.F (M.system.Y a₀.val).G)
        (P : Late.ClassProduct M.P M.ranks (M.P.t ψ) (M.P.c ψ) (Y := M.system.Y a₀.val) σ
          (q₀ ∘ (M.system.M a₀.val).T.transfer.val) (C' (M.P.t ψ) a₀.val))
        (hy : y.val ∈ (M.system.Y a₀.val).D.symmetric σ),
        Nonempty ((P.fibre (ψ := ψ) ⟨y.val,hy⟩).CutLifts.{d,c₁,c₂,n} R (L.cut a₀)
          (fun p => T (Late.barCut Γ.blocks x.G.kind (L.cut a₀ p)))))

/-- Span the pairs simultaneously so that the same linear combinations
act on the source test and all transferred values. -/
def cutSpan : Submodule ℂ (M.X.D.space × (A.globalization.Cmp → ℂ)) :=
  Submodule.span ℂ {p | A.CutComparison.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀}
    M h C' p.1 p.2}

end PacketTable.SimpleLifts.Assembly

/-- The single-level input gives a stable test. On the joint span the
same component average computes the trace and sums the discrete series. -/
def LateCutComparisonStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {places : D.Places}
    (A : PacketTable.SimpleLifts.Assembly places)
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    {R : PairFactors A.globalization.blocks} (h : R.Signs),
    (∀ C U' C', M.system.Expansions M.I M.levels M.stable C U' C' →
      ∀ f T, A.CutComparison.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀} M h C' f T →
        A.StableTest.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,0,c₁,c₂,α,β} M h C' f T) ∧
    ∀ (O : A.OrdinaryAverage.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,0,c₁,c₂,α,β} M h)
      (f : M.X.D.space) (T : A.globalization.Cmp → ℂ),
      (f,T) ∈ A.cutSpan.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀} M h O.C' →
      let Γ := A.globalization
      letI := Fintype.ofFinite Γ.Cmp
      let ψ := M.embed.parameter Γ.blocks Γ.degree
      let q₀ := M.transfer.transfer.val
      let avg := Late.Slice.scalar (s := Γ.blocks) (k := x.G.kind) *
        ∑ y : Γ.Cmp, h.epsilon y.val * T (Late.arthur Γ.blocks x.G.kind + y)
      M.P.form q₀ O.C ψ f = avg ∧
        HasSum (fun a : M.discrete.parts q₀ (M.P.t ψ) (M.P.c ψ) =>
          (M.discrete.mult a.val : ℂ) * M.discrete.character a.val f) avg

end Langlands.Endoscopy.Classification
