import Langlands.Endoscopy.Tempered.CriticalOriginStatement
import Langlands.Endoscopy.Tempered.FiniteWeakStatement

/-! # From the restricted comparison to the finite-place tests -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous WeakGlobalization NumberField Real.RestrictedTrace MeasureTheory HarmonicAnalysis
open Induction GenericIntertwining TablePlace Langlands.Endoscopy.Classification

universe u v w i g r o a I K B O x S U c G V f h s b W Y k R d m n
universe M J Z T Q j l q L J₀ α β γ δ ε η j' v' j₁ b₁ h₁ z₁ e₁

/-- The finite-place conclusion with local realizations needed only over
the one index `y`. The selection of this index precedes the choices of
test functions, local models and packet charts. -/
def CriticalRow.FiniteAt {P : TablePlace.{u,v,w,i,g,r,o,a}}
    [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure] [NonarchimedeanGroup P.H]
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (y : Signs.X E.A E.regime) : Prop :=
  ∀ (Treal : E.infinity.Packets.{I,K,B,u,S,L,J₀} E.residual)
    (τ : E.D.A ≃ InfinitePlace E.setting.K)
    (Rreal : ∀ v, RealInduction.{I,S,L,J₀,α,β,γ,δ,ε,η} (Treal.packet (τ v)))
    (ψ : ∀ v, (Rreal v).D.allowed → E.D.archTest v),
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
    (∃ φ, P.SourceAt E.D.distinguished y φ ∧
      P.ProjectedAt (E.D.distinguished.target y) φ β₀ V₁.c V₂.c matchTest 1) →
    (∀ v, ∃ Q' : TablePlace.{u,v,w,i,g,r,o,a},
      (Nonempty (FiniteLocal.Cover.{u,v,w,i,g,r,o,a,j,l,q} Q') ∨
       Nonempty (FiniteLocal.Inside.{u,v,w,i,g,r,o,a,l,q} Q')) ∧
      ∃ φ, Q'.SourceAt (E.D.aux v) y φ) →
    (∀ (j₀ : E.residual.S →ₗ[Bit] E.A.S), Signs.FromLevi E.A E.residual j₀ →
      Function.Injective j₀ → ∀ e : Signs.X E.A E.regime ≃ E.residual.S, e y = 0 →
        (∀ z, j₀ (e z) = z.val - y.val) →
          ∀ v, Nonempty ((Rreal v).Localizes e.toEmbedding (E.D.arch v) (ψ v))) →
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

/-- Apply the restricted field of the local system on every matched row. -/
def CriticalFiniteStatement : Prop :=
  CriticalOriginStatement.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q} →
  WeakGlobalizationStatement.{I,K,B,u,O,x,S,U,S,0,0} →
  StandardRowStatement.{u,v,w,i,g,r,o,a,I,x} → PacketSignsStatement.{I,U,i} →
  FiniteWeakStatement.{u,v,w,i,g,r,o,a,j,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J₀,U,K,B,O,
    α,β,γ,δ,ε,η,j',v',j₁,b₁,h₁,z₁,e₁,0,0,0,0,M,J,0,0,Z,T,Q} →
  ∀ {F : Type u} [Group F] [TopologicalSpace F] (A : LocalSystem.{u,v,w,i,g,r,o,a} F)
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} A)
    (late spectral : Index (Quadratic F) → Prop) (H : Index (Quadratic F)),
    (𝒜.comparisons.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q}
      late spectral).restricted H →
    ∀ (site : CriticalSite A H) (E : site.Row), 𝒜 site E →
      let P := site.place
      ∀ [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure] [NonarchimedeanGroup P.H],
        P.B.Presents P.x → P.CriticalDegree E.setting E.simple ∧
        ∃ y, E.Selects y ∧
          E.FiniteAt.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
            j,l,q,L,J₀,α,β,γ,δ,ε,η,j',v',j₁,b₁,h₁,z₁,e₁} y

end Langlands.Endoscopy.Tempered
