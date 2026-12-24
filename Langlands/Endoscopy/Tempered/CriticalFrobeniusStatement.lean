import Langlands.Endoscopy.Tempered.CriticalTransferStatement

/-! # A global Frobenius test for the ordinary constituents of a critical row -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Filter WeakGlobalization Generic Parameter Parameter.GlobalGL Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality HeckeSpectrum

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ M V₁

namespace CriticalRow

/-- After ordering the three summands and changing basis, an upper triangular
block matrix with the specified diagonal polynomials. -/
def TriangularBlocks {n : ℕ} (d m : ℕ) (P Q R : Polynomial ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (e : Fin n ≃ (Fin d ⊕ Fin d) ⊕ Fin m) (c : ComplexGL n)
    (B C : Matrix (Fin d) (Fin d) ℂ) (D : Matrix (Fin m) (Fin m) ℂ)
    (U : Matrix (Fin d) (Fin d) ℂ) (V : Matrix (Fin d ⊕ Fin d) (Fin m) ℂ),
    Matrix.reindex e e (c.val * A * c.val⁻¹) =
      Matrix.fromBlocks (Matrix.fromBlocks B U 0 C) V 0 D ∧
    B.charpoly = P ∧ C.charpoly = Q ∧ D.charpoly = R

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {A : CuspidalData.{B}} {n : ℕ} {X Z : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (D : HeckeParameter Z K A n) (T : HeckeTransfer X.U X.D Z.U Z.D)
    (s r : FormalSum A.Class) {S : Finset (FinitePlace F)}
    (L : HeckeJoint X S) (a : L.pairs)
    {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (D₀ : EndoscopicDatum N a₀) {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* D₀.group)

/-- At one unramified place, transport the global datum along the Weil map
and compare the joint character to the auxiliary image. The global matrix
at the chosen lift supplies all the blocks above this place. -/
structure FrobeniusChart (v : FinitePlace F) (hv : v ∉ T.bad) where
  weilMap : UnramifiedWeil →* V₀
  coord : Fin (Z.U.L v).n ≃ Fin N.n
  change : ComplexGL N.n →* ComplexGL (Z.U.L v).n
  entries : ∀ g i j, (change g).val i j = g.val (coord i) (coord j)
  pull : ∀ g w, (g, weilMap w) ∈ D₀.group → (change g, w) ∈ (T.embedding v hv).datum.group
  u : R₀
  weil : (ξ u).val.2 = weilMap Langlands.Stabilization.Global.frobenius
  semisimple : Module.End.IsSemisimple (Matrix.toLin' (change (ξ u).val.1).val)
  auxiliary : FrobeniusLift (X.U.L v).toMatrixLGroup
  image : ∀ x : (T.embedding v hv).datum.group,
    x.val = (change (ξ u).val.1, Langlands.Stabilization.Global.frobenius) →
    ((T.embedding v hv).ξ x).val.1 = auxiliary.val
  character : ∀ g, (L.label a).c (atOnePlace F X.G v g) = X.U.eval v (Quotient.mk _ auxiliary) g
  blocks : ∀ w : FinitePlacesAbove K v,
    let j := D.std.index v (fun h => hv (T.target h)) w
    let i := coord ∘ j
    TriangularBlocks (degree s) (degree r)
      (D.poly s w.val) (D.poly (dual A s) w.val) (D.poly r w.val)
      (((ξ u).val.1.val ^ w.val.asIdeal.inertiaDeg (𝓞 F)).submatrix i i)

end CriticalRow

/-- Locate a joint label and all its ordinary constituents in the fibres
used for the Hecke comparison at the assembled parameter. -/
def CriticalFrobeniusStatement : Prop :=
  CriticalTransferStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,U₁,M} →
  ∀ {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple)
    {Z : HeckeStage E.setting.K} {Idx : Type M} {H : HeckeSystem Z Idx}
    {D : HeckeParameter Z E.setting.E E.setting.C E.setting.N} {C' : ℝ → H.Classes}
    {V₀ : Type U₁} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (e : J.simple)
    {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group), D.Separates →
    let φ := E.linear assembled deg
    let G := J.stage e
    let s := E.simple.glPart
    let r := E.simple.residual
    ∀ S (h : G.X.V ⊆ S), let L := G.D.level S h
      ∀ a : L.pairs, L.radius a = HeckeParameter.radius E.setting.E E.setting.N
          (fun j => D.arch s j + D.arch (dual E.setting.C s) j + D.arch r j) →
        (∀ᶠ v in cofinite, ∀ hv : v ∉ G.T.bad, v ∉ S →
          Nonempty (CriticalRow.FrobeniusChart D G.T s r L a (J.datum e.val) ξ v hv)) →
        G.T.transfer.val (classOf (L.family a)) = D.c φ ∧
        a ∈ L.fibre (G.T.transfer.val ∘ classOf) (D.t φ) (D.c φ) ∧
        L.ordinaryParts G.D.reductive a ⊆ J.fibre (D.t φ) (D.c φ) e

end Langlands.Endoscopy.Tempered
