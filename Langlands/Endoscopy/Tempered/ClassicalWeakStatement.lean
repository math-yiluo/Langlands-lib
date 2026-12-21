import Langlands.Endoscopy.Tempered.GlobalizedWeakStatement
import Langlands.Endoscopy.Tempered.SelectedTraceStatement
import Langlands.Endoscopy.Tempered.CriticalSumStatement
import Langlands.Endoscopy.GenericIntertwining.Models

/-! # The weak identity for selected fixed Levi classes -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous WeakGlobalization NumberField Real.RestrictedTrace MeasureTheory HarmonicAnalysis
open Induction GenericIntertwining TablePlace

universe u v w i g r o a j y t l q x c G V f h s b W Y k R d m n I S L J U K B O α β γ δ ε η
universe j' v' t' h' b' w' z' p'
universe uSg uHg uSv uHv uFam uGrp uLeft uRight uBasis uReg uAux

/-- From the critical global pairs to the distributions used in connected scalar removal.
The comparison on the packet table retains its original normalization. -/
def ClassicalWeakStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    [NonarchimedeanGroup P.H], P.B.Presents P.x →
    (P.R.lift P.p P.z.toWeyl).rep ∈ P.H → P.LocalDetection.{u,v,w,i,g,r,o,a,j,y,t,l,q} →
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
  ∀ (ε₁ : (P.B.group P.x).X),
    (∀ s : P.H, (s : (P.B.group P.x).X) * ε₁ = ε₁ * (P.c s : (P.B.group P.x).X)) →
    MeasurePreserving P.c P.haar P.haar →
  ∀ (S₁ : BlockResolution.{g,j',max g v',t',o,max g r} (restrictedInd P.R P.p)
      (occurrenceMap P.R P.p P.z) Y T) (n₁ : ℕ), n₁ ≠ 0 → (∀ a, S₁.count a = n₁) →
  ∀ {H : Type h'} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    {Z : Type b'} [Fintype Z] (σ : CharacterFamily.{h',b',w'} H Z) (weight : Z → ℂ)
    (matchTest : SchwartzBruhat P.H → SchwartzBruhat H → Prop) (m₁ : ℕ), m₁ ≠ 0 →
  ∀ u₀ : ℂ, u₀ ≠ 0 →
    (∀ J₀ : L₀.signs.Classes (P.B.P P.x).family,
      (∀ j, R₀.block (J₀.tag ((P.B.P P.x).family.classOf j)) = (P.B.P P.x).block j) →
      ∀ i : Signs.X A cse,
        let loc := D.distinguished.loc
        Signs.AtPacket Q J₀ (C.read (loc.fromN (loc.normalizer (N.u i)))) (P.p.component P.z) →
        Signs.AtPacket Q J₀ (C.read (loc.fromS (loc.semisimple (N.s i)))) (P.p.component P.z) →
        (∃ φ, P.SourceAt D.distinguished i φ ∧ P.TargetAt D.distinguished i φ ∧
          ∃ χ : SchwartzBruhat H → (D.distinguished.target i).Y,
            Nonempty (P.StableBlocks.{u,v,w,i,g,r,o,a,h',b',w',z',p'} ν σ weight m₁
              (fun h => (D.distinguished.target i).value (χ h))) ∧
            ∀ f h, matchTest f (u₀ • h) → (D.distinguished.target i).Matches (φ f) (χ h)) ∧
        (∀ v, ∃ Q' : TablePlace.{u,v,w,i,g,r,o,a},
          Q'.LocalDetection.{u,v,w,i,g,r,o,a,j,y,t,l,q} ∧ (∃ φ, Q'.SourceAt (D.aux v) i φ)) ∧
        ∀ (j₀ : M.S →ₗ[Bit] A.S), Signs.FromLevi A M j₀ → Function.Injective j₀ →
          ∀ e : Signs.X A cse ≃ M.S, e i = 0 → (∀ y, j₀ (e y) = y.val - i.val) →
            ∀ v, Nonempty ((Rreal v).Localizes e.toEmbedding (D.arch v) (ψ v))) →
    let op := operatorSum P.haar Y hY T
    let st := σ.weighted ν weight
    let a := scale P.sourceIndex n₁
    let b := scale P.targetIndex m₁
    ∃ e : ℂ, e ≠ 0 ∧ Proportional matchTest (a • op) (b • st) (u₀ * e) ∧
      (u₀ * (b⁻¹ * e * a) ≠ 0 ∧ Proportional matchTest op st (u₀ * (b⁻¹ * e * a))) ∧
      let s := P.p.component P.z + (P.B.P P.x).sArthur
      ∀ f, P.B.S.Support (P.B.P P.x) s f → ∀ h, (P.D.E P.x s).Matches f h →
        (P.D.E P.x s).value h = e * P.R.value P.p P.z f

end Langlands.Endoscopy.Tempered
