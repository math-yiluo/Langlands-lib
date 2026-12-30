import Langlands.Endoscopy.Classification.OutsideRoot
import Langlands.Endoscopy.Classification.OutsideHecke

/-! # Matching with a linear distribution in the complementary test -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Langlands.Endoscopy.Classification
open GlobalPacket MeasureTheory
open scoped Classical
universe u v w i g r o a d b m n k l j t e p q z s₀ c₁ c₂ α β
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace PacketTable.Globalization.HeckeSetup
variable {Γ : B.Globalization.{u,v,w,i,g,r,o,0} x}
    (M : Γ.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β}) (S : OutsideSpace M.tensor.away)

/-- Tests formed in the same adelic coordinates as the measure decomposition. -/
def outsideFunction (s : S.tests) (t : ∀ v, (Γ.jointGroup v).IdentityTest)
    (x₀ : Langlands.Global.AdelicGroupPoints M.F M.X.G) : ℂ :=
  (∏ v, (t v).val ((M.tensor.coordinates x₀).1 v)) * s.val (M.tensor.coordinates x₀).2

/-- Smoothness, support, equivariance and bounds in the global Hecke space. -/
def AdmissibleOutside : Prop :=
  ∀ s : S.tests, ∀ t, M.outsideFunction S s t ∈ M.X.D.space

def outsideTest (h : M.AdmissibleOutside S) (s : S.tests)
    (t : ∀ v, (Γ.jointGroup v).IdentityTest) : M.X.D.space :=
  ⟨M.outsideFunction S s t, h s t⟩

/-- Replace the root and its product tests, retaining the groups, measures,
coordinates and spectral data. -/
def withRoot (h : M.AdmissibleOutside S) (u₀ : S.roots) : Γ.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β} :=
  { M with
    tensor := { M.tensor with
      root := u₀.val
      integrable := S.integrable u₀
      test := M.outsideTest S h (S.cross u₀ u₀)
      value := fun _ _ => rfl }
    local_eq := M.local_eq }

end PacketTable.Globalization.HeckeSetup

namespace PacketTable.SimpleLifts.Assembly
variable {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places} (A : SimpleLifts.Assembly T)

/-- Matching on the span of complementary products before any nonzero
square is selected. The distributions are indexed after the Arthur shift. -/
def ProductMatching (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    (S : OutsideSpace M.tensor.away) (h : M.AdmissibleOutside S)
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a})
    {R : PairFactors A.globalization.blocks} (η : R.Signs)
    (Λ : A.globalization.Cmp → S.tests →ₗ[ℂ] ℂ) : Prop :=
  let Γ := A.globalization
  ∀ C U' C', M.system.Expansions M.I M.levels M.stable C U' C' →
    ∀ f, (B.group x).IsIdentitySquare f → ∀ t₀ : Γ.Tests,
    (∀ v, (Γ.pointGroup v).IsIdentitySquare (t₀ v)) → ∀ s ∈ S.products,
    ∃ (c : ℝ) (Y : Γ.Cmp → ℂ), 0 < c ∧ Γ.TransferProduct E U c f t₀ Y ∧
      A.StableTest.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M η C'
        (M.outsideTest S h s (Γ.jointTest f t₀)) (Γ.withOutside (fun z => Λ z s) Y)

end PacketTable.SimpleLifts.Assembly

/-- One common root works for every tuple at the variable places and
for every expansion, provided the shifted origin detects the product span. -/
def OutsideMatchingStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places} (A : PacketTable.SimpleLifts.Assembly T)
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    (S : OutsideSpace M.tensor.away) (h : M.AdmissibleOutside S)
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a})
    {R : PairFactors A.globalization.blocks} (η : R.Signs)
    (Λ : A.globalization.Cmp → S.tests →ₗ[ℂ] ℂ),
    A.ProductMatching.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M S h E U η Λ →
    (∃ s ∈ S.products, Λ 0 s ≠ 0) →
    ∃ u₀ : S.roots, Λ 0 (S.cross u₀ u₀) ≠ 0 ∧
      A.OutsideTests.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β}
        (M.withRoot S h u₀) E U η (fun z => Λ z (S.cross u₀ u₀))

end Langlands.Endoscopy.Classification
