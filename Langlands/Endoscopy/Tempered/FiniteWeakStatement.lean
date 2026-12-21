import Langlands.Endoscopy.Tempered.ProjectedWeakWithCompanionsStatement
import Langlands.Endoscopy.Tempered.FiniteSelectionStatement

/-! # Common weak scalar at a finite place -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous WeakGlobalization NumberField Real.RestrictedTrace MeasureTheory HarmonicAnalysis
open Induction GenericIntertwining TablePlace

universe u v w i g r o a j l q x c G V f h s b W Y k R d m n I S L J U K B O α β γ δ ε η
universe j' v' j₁ b₁ h₁ z₁ e₁
universe uSg uHg uSv uHv uFam uGrp uLeft uRight uBasis uReg uAux

/-- Compare the fixed Levi family with the ordered endoscopic product on
projected tests, and the packet expressions on supported tests, with one scalar. -/
def FiniteWeakStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    [NonarchimedeanGroup P.H], P.B.Presents P.x →
    (P.R.lift P.p P.z.toWeyl).rep ∈ P.H → Function.Involutive P.c →
  ∀ {ι : Type I} [Fintype ι] (L₀ : LocalData ι P.x.G.Weil) (R₀ : P.StandardRow L₀)
    (P₀ : Setting.{K,B}) [CompactSpace (Global.AdeleQuotient P₀.E)]
    (A₀ : L₀.Simple P₀.C) (Hf : WeakGlobalization.Places.{I,K,B,u,O} P₀ A₀) (T₀ : Infinity P₀ A₀),
    P₀.seed = A₀.param → T₀.spectrum.ImageRules →
    (∀ p, P₀.InFamily p → Finite (Subgroup.center (P₀.centralizer p)) →
      Nonempty (T₀.spectrum.Coordinates p)) →
  ∀ (A : L₀.signs.Presentation.{I,x}) (M : L₀.signs.residual.Presentation.{I,S})
    (Q : L₀.signs.Presentation.{I,U})
    (cse : Regime) [Fintype (Signs.X A cse)],
    L₀.signs.Pattern cse → (L₀.signs.special = true → P.p.component P.z ∈ (P.B.P P.x).family.plus) →
    (cse = .regular → P.Reflects) →
  ∀ {N : Lifts.{x,c} (Signs.X A cse)} {F : Type f}
    (D : Family.{x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} N F)
    (C : Signs.Coordinates A Q cse D.distinguished.loc), D.Inputs →
    (A₀.Assembled → Hf.FiniteTests → Spectrum.Tests (P := P₀) →
      (Signs.ArthurCase.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux}
        A cse D ∨
       Signs.MokCase.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,uSg,uHg,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux}
        A cse D) ∨
      (Signs.ArthurCompanion.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux}
        A cse D ∨
       Signs.MokCompanion.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,uSg,uHg,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux}
        A cse D)) →
  ∀ (Treal : T₀.Packets.{I,K,B,u,S,L,J} M) (τ : D.A ≃ InfinitePlace P₀.K)
    (Rreal : ∀ v, RealInduction.{I,S,L,J,α,β,γ,δ,ε,η} (Treal.packet (τ v)))
    (ψ : ∀ v, (Rreal v).D.allowed → D.archTest v),
  ∀ (P₁ : Parabolic P.H) (w₁ : Lift P₁ P₁) {J₁ : Type j'} [Fintype J₁]
    (ρ : CharacterFamily.{g,j',v'} P₁.M J₁),
    let I₁ := FixedClass ρ w₁.levi.toMulEquiv
    let π := fun a : I₁ => ρ.rep a.val
    let Y := fixedInduction P₁.P P₁.split.projection P₁.half ρ w₁.levi.toMulEquiv
  ∀ (hY : ∀ a, IsAdmissible (Y a))
    (R₁ : ∀ a, (P₁.ind (π a)).IntertwiningMap (P₁.ind (w₁.act (π a))))
    (A₁ : ∀ a, (w₁.act (π a)).Equiv (π a)),
    let T := fun a => w₁.selfMap (π a) (R₁ a) (A₁ a)
    FiniteLocal.Selection.{u,v,w,i,g,r,o,a,j,l,q,j',max g v'} P Y T →
  ∀ {F₁ : Type} [Field F₁] [CharZero F₁] [ValuativeRel F₁]
    [TopologicalSpace F₁] [IsNonarchimedeanLocalField F₁]
    (X₁ : Generic.ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j₁,b₁,h₁,z₁,e₁}
      F₁ P.B.S P.pair.split.pos.param)
    (X₂ : Generic.ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j₁,b₁,h₁,z₁,e₁}
      F₁ P.B.S P.pair.split.neg.param),
    X₁.full X₁.w₀ = P.pair.posPacket → X₂.full X₂.w₀ = P.pair.negPacket →
  ∀ (A₂ : Generic.ClassicalPacket.ProductData X₁ X₂)
    (V₁ : Generic.TableChart P.B X₁ X₁.w₀) (V₂ : Generic.TableChart P.B X₂ X₂.w₀)
    (matchTest : SchwartzBruhat P.H → SchwartzBruhat (X₁.G × X₂.G) → Prop),
    let β₀ := factorChart P.positiveGroup P.negativeGroup V₁.β V₂.β
    (∀ J₀ : L₀.signs.Classes (P.B.P P.x).family,
      (∀ j, R₀.block (J₀.tag ((P.B.P P.x).family.classOf j)) = (P.B.P P.x).block j) →
      ∀ i : Signs.X A cse,
        let loc := D.distinguished.loc
        Signs.AtPacket Q J₀ (C.read (loc.fromN (loc.normalizer (N.u i)))) (P.p.component P.z) →
        Signs.AtPacket Q J₀ (C.read (loc.fromS (loc.semisimple (N.s i)))) (P.p.component P.z) →
        (∃ φ, P.SourceAt D.distinguished i φ ∧
          P.ProjectedAt (D.distinguished.target i) φ β₀ V₁.c V₂.c matchTest 1) ∧
        (∀ v, ∃ Q' : TablePlace.{u,v,w,i,g,r,o,a},
          (Nonempty (FiniteLocal.Cover.{u,v,w,i,g,r,o,a,j,l,q} Q') ∨
           Nonempty (FiniteLocal.Inside.{u,v,w,i,g,r,o,a,l,q} Q')) ∧
          ∃ φ, Q'.SourceAt (D.aux v) i φ) ∧
        ∀ (j₀ : M.S →ₗ[Bit] A.S), Signs.FromLevi A M j₀ → Function.Injective j₀ →
          ∀ e : Signs.X A cse ≃ M.S, e i = 0 → (∀ y, j₀ (e y) = y.val - i.val) →
            ∀ v, Nonempty ((Rreal v).Localizes e.toEmbedding (D.arch v) (ψ v))) →
    let op := operatorSum P.haar Y hY T
    let st := (A₂.characters X₁ X₂).weighted (X₁.μ.prod X₂.μ) (fun _ => 1)
    let rel := P.projectedMatch V₁.c V₂.c matchTest
    let s := P.p.component P.z + (P.B.P P.x).sArthur
    (∀ f, P.R.value P.p P.z (P.extend f) = op (outerAverage P.c f)) ∧
    (∃ f, op (outerAverage P.c f) ≠ 0) ∧
    ∃ e : ℂ, e ≠ 0 ∧ Proportional rel op st e ∧
      (∀ f, P.B.S.Support (P.B.P P.x) s f → ∀ h, (P.D.E P.x s).Matches f h →
        (P.D.E P.x s).value h = e * P.R.value P.p P.z f) ∧
      ((∀ f, ∃ h, matchTest f h) → ∀ z, Proportional rel op st z → z = e)

end Langlands.Endoscopy.Tempered
