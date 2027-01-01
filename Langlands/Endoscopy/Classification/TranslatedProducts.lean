import Langlands.Endoscopy.Classification.TranslatedLevel
import Langlands.Endoscopy.Classification.StableProducts
import Langlands.Stabilization.Global.HeckeCorollaryProof
import Langlands.Stabilization.Global.HeckeComparisonProof
import Langlands.Stabilization.Global.HeckeSumProof
import Langlands.Stabilization.Global.HeckeTermProof
import Langlands.Stabilization.Global.HeckeDescentProof
import Langlands.Stabilization.Global.HeckeLevelsProof

/-! # The product comparison on outer tests with an odd block -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket Packet Parameter.GlobalGL
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
universe u v w i g r o a b' c d' j' h l' t' p' d b l α β η m n c₁ c₂

/-- The second Hecke system used for the translated component, over the
same ground field and with the same target of standard transfer. -/
structure Late.OuterStage {F : Type} [Field F] [NumberField F] (Z : HeckeStage F) where
  X : HeckeStage F
  J : Type η
  system : HeckeSystem X J
  transfer : HeckeTransfer X.U X.D Z.U Z.D
  I : ℝ → X.D.space →ₗ[ℂ] ℂ
  levels : ℝ → X.U.LevelParts X.D
  stable : ℝ → system.Forms
  stabilizes : system.Stabilizes I levels stable

namespace PacketTable.Transfers.DiscreteSamples.ProductData
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {X : B.Transfers.{u,v,w,i,g,r,o,a}} {C : X.DiscreteSamples.{u,v,w,i,g,r,o,a,b',c,d'} x}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}
    (P : C.ProductData.{u,v,w,i,g,r,o,a,b',c,d',0,j',h,l',t',p'} T)
    (M : P.assembly.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})

/-- Unsigned product on the full quotient. -/
def fullTerm (f : B.S.Test (B.P x).group) (t : P.U.Tests) (w₀ : T.Tests)
    (y : D.blocks.family.Full) : ℂ :=
  P.gl y f * P.U.value (P.assembly.matchAt.localization.full
    ((Late.arthur D.blocks x.G.kind).val + y)) t *
    ∏ v, (T.aux v).packetFactor (P.lift y) (w₀ v)

/-- The same odd block and outer system are used for all product tests.
The level and common nonzero scalar can vary with the test. -/
def TranslatedProducts : Prop :=
  let ψ := M.embed.parameter D.blocks P.assembly.degree
  ∃ (i₀ : D.blocks.Index) (_ : Odd i₀.val.degree) (O : Late.OuterStage.{η} M.Z),
    ∀ C₀ U' C', O.system.Expansions O.I O.levels O.stable C₀ U' C' →
    ∀ f, B.S.OnComponent 1 f → ∀ (t : P.U.Tests) (w₀ : T.Tests),
      ∃ (scale : ℂ), scale ≠ 0 ∧
        Nonempty (Late.TranslatedLevel.{0,u,d,c₁,c₂,η,j',m,n} x.G i₀ P.factors
          M.P M.ranks ψ O.system O.transfer.transfer.val O.levels C'
          (fun y => scale * P.fullTerm f t w₀ y)
          (fun k => scale * (2 * ((P.rows.weight k : ℂ) * P.traceTerm f t w₀ k))))

variable {P M}

theorem cancel_outer {i₀ : D.blocks.Index} {f : B.S.Test (B.P x).group} {t : P.U.Tests}
    {w₀ : T.Tests} {scale : ℂ} (hs : scale ≠ 0)
    (h : Late.cosetValue D.blocks x.G.kind (fun y =>
      P.signs.epsilon ((Late.arthur D.blocks x.G.kind).val + y) * (scale * P.fullTerm f t w₀ y))
        (D.blocks.family.gen i₀) =
      ∑ k, scale * (2 * ((P.rows.weight k : ℂ) * P.traceTerm f t w₀ k))) :
    Late.cosetValue D.blocks x.G.kind (fun y => P.gl y f * P.coefficient t w₀ y)
      (D.blocks.family.gen i₀) = 2 * P.spectral t w₀ f := by
  rw [← mul_right_inj' hs]
  refine Eq.trans ?_ (h.trans ?_)
  · dsimp only [Late.cosetValue]
    rw [mul_left_comm scale, Finset.mul_sum]
    refine congrArg (HMul.hMul (Late.Slice.scalar (s := D.blocks) (k := x.G.kind))) ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    have hz : D.blocks.family.centralRelations.mkQ (Late.arthurVector D.blocks) =
        (Late.arthur D.blocks x.G.kind).val := rfl
    simp only [fullTerm, coefficient, hz]
    ring
  · simp only [spectral, traceTerm, Finset.mul_sum, mul_assoc]

/-- The translated comparison together with the connected one gives both
component identities with the same packet rows and local evaluations. -/
theorem TranslatedProducts.projected
    (H : P.TranslatedProducts.{u,v,w,i,g,r,o,a,b',c,d',j',h,l',t',p',d,b,l,α,β,η,m,n,c₁,c₂} M)
    (connected : P.Connected) (fib : LateHeckeFibreStatement.{α,β,b,d})
    (lower : LateLowerLiftsStatement.{d,c₁,c₂,n,η})
    (sign : LateSplitSignStatement.{0}) (odd : Late.OddPairs P.factors) : P.Projected := by
  obtain ⟨i₀,hi,O,tests⟩ := H
  obtain ⟨_,_,_,_,he⟩ := fib M.P M.ranks M.below M.separates M.injectiveClass
    M.X M.system M.I M.levels M.stable M.stabilizes M.levi M.ordinary M.discrete
    M.norms M.characters M.full M.counted
  have ell := (he M.transfer).2 M.embed D.blocks P.assembly.degree |>.1
  have K₀ := heckeCorollary.{η,d} heckeLevels heckeDescent heckeTerm heckeSum heckeComparison M.P
  obtain ⟨C₀,U',C',ex,spec⟩ := K₀.2.2 O.X O.system O.I O.levels O.stable O.stabilizes
  intro t w₀
  refine ⟨fun f hf => connected f hf t w₀, fun _ f hf => ?_⟩
  rw [ite_eq_left (show ∃ i : D.blocks.Index, Odd i.val.degree from ⟨i₀,hi⟩)]
  obtain ⟨scale,hs,⟨R⟩⟩ := tests C₀ U' C' ex f hf t w₀
  exact ⟨i₀,hi,cancel_outer hs (R.compare lower M.below M.separates M.injectiveClass
    ell (spec O.transfer) sign P.signs odd ex (K₀.1 _))⟩

end PacketTable.Transfers.DiscreteSamples.ProductData
end Langlands.Endoscopy.Classification
