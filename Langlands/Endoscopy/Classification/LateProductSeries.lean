import Langlands.Endoscopy.Classification.LateAuxiliaryLabels
import Langlands.Endoscopy.Classification.LateDiscreteSeries
import Langlands.Endoscopy.Classification.FixedPacketComparison

/-! # The earlier fibre from the product trace series -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Classification
universe u v w i g r o a k l b n
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.Globalization
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)

/-- The terms of the spectral expansion with the fixed outside factors
included in the weights. -/
structure ProductTerms where
  I : Type n
  term : ∀ v, I → (Γ.jointGroup v).DiscreteTerm.{g,r,b}
  weight : I → ℝ
  nonneg : ∀ i, 0 ≤ weight i

namespace ProductTerms
variable {Γ} (A : Γ.ProductTerms.{u,v,w,i,g,r,o,b,n})

def label (i : A.I) : Γ.AwayLabel :=
  Γ.awayLabel (fun v => (A.term (some v) i).label)

/-- The series uses unscaled local traces at every place. -/
def SumsTo (M : (B.group x).IdentityTest → Γ.Tests → ℂ) : Prop :=
  ∀ f t, HasSum (fun i => (A.weight i : ℂ) * (B.group x).theta (A.term none i).label f.val *
    ∏ v, (Γ.pointGroup v).theta (A.term (some v) i).label (t v).val) (M f t)

def normalized (Z : Γ.Factors) (i : A.I) : ℝ := A.weight i / Γ.traceScale Z (A.label i)

/-- Coefficients on the scaled independent traces, including labels outside
all auxiliary packets. -/
def Coefficients (Z : Γ.Factors) (m : (B.group x).IdentityTest → Γ.AwayLabel →₀ ℂ) : Prop :=
  ∀ f l, HasSum (fun i => if A.label i = l then
    (A.normalized Z i : ℂ) * (B.group x).theta (A.term none i).label f.val else 0) (m f l)

end ProductTerms

/-- Normalization on the common family after removal of proper terms. -/
def seriesSlice (Z : Γ.Factors) (m : (B.group x).IdentityTest → Γ.AwayLabel →₀ ℂ)
    (chosen : AddChar Γ.Cmp ℂ → Γ.AwayLabel) :
    Late.Slice Γ.blocks x.G.kind (B.group x).IdentityTest Γ.AwayLabel Γ.Tests where
  roots := Z.roots
  signs := Z.signs
  trace := Γ.awayTrace Z
  chosen := chosen
  auxiliary := Γ.awayCoefficients
  distinguished := Z.distinguished
  main := m
  proper _ := 0

variable {Γ} {D : B.Transfers.{u,v,w,i,g,r,o,a}}

def FixedStage.jointValue (S : Γ.FixedStage.{u,v,w,i,g,r,o,a,k,l} D)
    (f : (B.group x).IdentityTest) (t : Γ.Tests) : ℂ :=
  S.trace (S.tensor.test (Γ.jointTest f t))

end PacketTable.Globalization

/-- Fixed-field comparison and a pointwise series on the same tests. -/
def LocalSystem.SeriesPrior (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, L.GlobalCase G ψ →
    ∃ (Γ : (L.table G.extension).Globalization.{u,v,w,i,g,r,o,0} (G.key ψ))
      (S : Γ.FixedStage.{u,v,w,i,g,r,o,a,k,l} (L.transfer G.extension))
      (A : Γ.ProductTerms.{u,v,w,i,g,r,o,b,n}), A.SumsTo S.jointValue

/-- Restricted comparison with the main coefficients given by the spectral
series, and its specialization to all keys in the global range. -/
def LateProductSeriesStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)
    (S : Γ.FixedStage.{u,v,w,i,g,r,o,a,k,l} D) (A : Γ.ProductTerms.{u,v,w,i,g,r,o,b,n}),
    0 < x.G.degree → D.ECR2 x → A.SumsTo S.jointValue →
      ∃ m chosen, A.Coefficients S.factors m ∧
        (∀ f, Finsupp.linearCombination ℂ (Γ.awayTrace S.factors) (m f) = S.jointValue f) ∧
        let R := Γ.seriesSlice S.factors m chosen
        let F := Γ.fibre (D := D) R
        Γ.Realizes R Γ.packetLabel ∧ F.Earlier ∧ F.Discrete.{u,v,w,i,g,r,o,a,0,g,g,b}) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)), (∀ ψ, L.GlobalCase G ψ → (L.transfer G.extension).ECR2 (G.key ψ)) →
    L.SeriesPrior.{u,v,w,i,g,r,o,a,k,l,b,n} G → L.EarlierInput.{u,v,w,i,g,r,o,a,0,g,g,b} G

end Langlands.Endoscopy.Classification
