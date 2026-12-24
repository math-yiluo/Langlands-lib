import Langlands.Endoscopy.Tempered.CriticalSpectralStatement
import Langlands.Stabilization.Global.HeckeBlocks
import Langlands.Stabilization.Global.FiniteSlices

/-! # The proper Levi parameter and the transferred joint fibre of a critical row -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Filter WeakGlobalization Generic Parameter Parameter.GlobalGL Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality HeckeSpectrum

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ M

namespace CriticalRow

/-- The source family lifts from a single element of the endoscopic subgroup
at each good place. We test the ambient matrix only on the standard summands,
using the GL part, its dual and the residual parameter. -/
def BlockMatch {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {A : CuspidalData.{B}} {n : ℕ} {X Z : HeckeStage F}
    (D : HeckeParameter Z K A n) (T : HeckeTransfer X.U X.D Z.U Z.D)
    (s r : FormalSum A.Class) {S : Finset (FinitePlace F)} (b : X.U.CAAt X.D S) : Prop :=
  ∀ᶠ v in cofinite, ∀ hv : v ∉ T.bad, ∀ hb : v ∉ S,
    let L := T.embedding v hv
    ∃ x : L.datum.group, ∃ y : FrobeniusLift (X.U.L v).toMatrixLGroup,
      ∃ z : FrobeniusLift (Z.U.L v).toMatrixLGroup,
        (L.ξ x).val = (y.val, Langlands.Stabilization.Global.frobenius) ∧ x.val = (z.val, Langlands.Stabilization.Global.frobenius) ∧
        Quotient.mk _ y = b.val.value v hb ∧
        ∀ w : FinitePlacesAbove K v,
          let j := D.std.index v (fun h => hv (T.target h)) w
          Matrix.charpoly ((z.val.val ^ w.val.asIdeal.inertiaDeg (𝓞 F)).submatrix j j) =
            D.poly s w.val * D.poly (dual A s) w.val * D.poly r w.val

end CriticalRow

/-- Characterize the transferred class and joint fibre at the assembled seed.
The ordinary datum also separates the test spaces at every place. -/
def CriticalTransferStatement : Prop :=
  ∀ {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple)
    {Z : HeckeStage E.setting.K} {Idx : Type M} {H : HeckeSystem Z Idx}
    {D : HeckeParameter Z E.setting.E E.setting.C E.setting.N} {C' : ℝ → H.Classes}
    {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (e : J.simple),
    let φ := E.linear assembled deg
    let G := J.stage e
    let s := E.simple.glPart
    let r := E.simple.residual
    (∀ v, G.X.D.Separated v) ∧ D.LeviBlocks (D.t φ) (D.c φ) s r ∧
    (D.Separates → ∀ S,
      (∀ b : G.X.U.CAAt G.X.D S, G.T.transfer.val (classOf b) = D.c φ ↔
        CriticalRow.BlockMatch (X := G.X) D G.T s r b) ∧
      ∀ h : G.X.V ⊆ S, let L := G.D.level S h
        ∀ a : L.pairs, a ∈ L.fibre (G.T.transfer.val ∘ classOf) (D.t φ) (D.c φ) ↔
          L.radius a = HeckeParameter.radius E.setting.E E.setting.N
            (fun j => D.arch s j + D.arch (dual E.setting.C s) j + D.arch r j) ∧
          CriticalRow.BlockMatch (X := G.X) D G.T s r (L.family a))

end Langlands.Endoscopy.Tempered
