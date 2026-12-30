import Langlands.Endoscopy.Classification.ProperBlockDeterminants
import Langlands.Endoscopy.Classification.ProperWeilTransport
import Langlands.Endoscopy.Classification.ProperHeadCoordinates
import Langlands.Endoscopy.Classification.ChartInduction

/-! # A common choice of coordinates for induction and determinant twists -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind CoTempered Langlands.Weil.Local Langlands.Correspondence
open Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
universe u v w i r o a
variable {p : ℕ} [Fact p.Prime] {F E : PadicField.{u} p}
    {K : Option (Quadratic (localWeilGroup F))}
local instance inducingTopology (E : PadicField.{u} p) : TopologicalSpace E.Carrier :=
  E.canonicalTopologicalData.topology

namespace PacketTable

/-- Fix the unit map on the same coefficient field as the tensor catalogue.
Both induction and determinant twists use these coordinates. -/
structure TwistCoordinates {B : PacketTable.{u,v,w,i,u,max u r,o} K}
    {ρ : ∀ b, ARep nonarchimedean (localWeilGroup E) (B.C.dim b)}
    (M : B.TensorCatalog ρ) (e : ReciprocityCandidate E) where
  packet : PacketCoordinates B
  determinants : B.OrdinaryDeterminants
  continuous : ∀ G h, Continuous (M.weil G h).symm
  chart : UnitChart E B.C
  twists : B.ReciprocityTwists (F := E) ρ e chart

namespace TwistCoordinates
section Ordinary
variable {B : PacketTable.{u,v,w,i,u,max u r,o} (W := localWeilGroup F) none}
    {ρ : ∀ b, ARep nonarchimedean (localWeilGroup F) (B.C.dim b)}

/-- The ordinary comparison also supplies the determinant condition used in pair removal. -/
theorem ordinary (R : B.OrdinaryCatalog) (M : B.TensorCatalog ρ) (e : ReciprocityCandidate F)
    (A : PacketCoordinates B) (hc : ∀ G h, Continuous (M.weil G h).symm)
    (hρ : ∀ b, aClassOf (ρ b) = aClassOf (R.rep b))
    (hs : Function.Surjective R.toUnits) (hl : B.LineTests R.rep)
    (hd : B.WeilDeterminants R.rep R.toUnits)
    (hm : ∀ L J, B.C.det (L + J) = B.C.det L * B.C.det J) :
    ∃ H : TwistCoordinates (F := F) (E := F) M e, H.chart.Realizes e R.toUnits ∧
      ∀ x, B.C.conjugate x = x := by
  obtain ⟨U,hu,ht,hf⟩ := R.units_of_quotient (F := F) e hs
    ((hl.characters hd).kernel (F := F) e _)
  exact ⟨⟨A,R.ordinary_of_singletons hm hs hd,hc,U,ht.congr hρ⟩,hu,hf⟩

end Ordinary
section Quadratic
variable {D : Quadratic (localWeilGroup F)}
    {B : PacketTable.{u,v,w,i,u,max u r,o} (some D)}
    {J : Extension F} {s : QuadraticWeilLift F J}
    {ρ : ∀ b, ARep nonarchimedean (weilSubgroup F J) (B.C.dim b)}
local notation "EP" => J.asPadicField (p := p)
local notation "j" => standaloneWeilEquiv F J

/-- Move the catalogue to the standalone extension field, retaining the
original pullback of characters and the action on the units. -/
theorem quadratic (R : ECR.WeilCatalog B.C s) (M : B.TensorCatalog ρ) (e : ReciprocityFamily F)
    (he : NormalizedReciprocity F e) (A : PacketCoordinates B)
    (hc : ∀ G h, Continuous (M.weil G h).symm)
    (hρ : ∀ b, aClassOf (ρ b) = R.realize b)
    (hs : Function.Surjective R.pull.toUnits) (hl : B.LineTests ρ)
    (hd : B.WeilDeterminants ρ R.pull.toUnits) :
    let e' := intermediateReciprocityCandidate F e J
    IsGeometricReciprocity EP e' ∧
    ∃ H : TwistCoordinates (F := F) (E := EP) (M.rebase j) e',
      H.chart.Realizes e' (UnitChart.standalone R.pull) ∧
      ∀ x, H.chart.units (Units.map s.fieldAction.toMonoidHom x) = B.C.conjugate (H.chart.units x) := by
  obtain ⟨hg,U,hu,_,ha⟩ := UnitChart.quadratic R.pull e he hs
    ((hl.characters hd).intermediate_kernel (F := F) e)
  exact ⟨hg,⟨A,(by intro h; cases h),fun G h => (hc G h).comp (j).continuous,
    U,quadratic_twists R e hu hρ⟩,hu,ha⟩

end Quadratic
section Models
variable {B : PacketTable.{u,v,w,i,u,max u r,o} K}
    {ρ : ∀ b, ARep nonarchimedean (localWeilGroup E) (B.C.dim b)}
    {M : B.TensorCatalog ρ} {e : ReciprocityCandidate E}
    (H : TwistCoordinates (F := F) (E := E) M e) {c : SupercuspidalMap.{u,0,max u r} E}
    (hc : SupercuspidalDeterminantCompatibility E e c) (ht : SupercuspidalTwistCompatibility E e c)
include hc ht

theorem blocks {T : B.GeneralLinear}
    {ι : ∀ n, (T.group n).X ≃ₜ* Langlands.GeneralLinear n E.Carrier}
    (h : T.CoherentRows c M.weilRow ι) :
    ∀ b, T.BlockTwists b (H.chart.single b (ι _)) :=
  GeneralLinear.HeadModels.blockTwists_of_reciprocity (F := E) M H.packet H.twists ht ι
    ((GeneralLinear.coherentRows_iff hc).mp h)

theorem matrix :
    ∃ f : ∀ b, LocalGroup.Irr.{u,max u r} (matrixGroup E (B.C.dim b)),
      let T : B.GeneralLinear := ⟨matrixGroup E,f⟩
      T.CoherentRows c M.weilRow (fun _ => ContinuousMulEquiv.refl _) ∧
      ∀ b, T.BlockTwists b (H.chart.single b (ContinuousMulEquiv.refl _)) := by
  obtain ⟨f,_,hf,hb⟩ := GeneralLinear.matrix_twists (F := E) M H.packet H.twists hc ht
  exact ⟨f,(GeneralLinear.coherentRows_iff hc).mpr hf,hb⟩

end Models
end TwistCoordinates
end PacketTable

namespace LocalSystem
variable {L : LocalSystem.{u,v,w,i,u,max u r,o,a} (localWeilGroup F)}
    {ρ : ∀ b, ARep nonarchimedean (localWeilGroup E) ((L.table K).C.dim b)}
    {M : (L.table K).TensorCatalog ρ} {e : ReciprocityCandidate E}
    {c : SupercuspidalMap.{u,0,max u r} E}

/-- Use the original operators of the local system, with a single system
of matrix coordinates for the centered quotients and the test functions. -/
theorem induction_twists (H : PacketTable.TwistCoordinates (F := F) (E := E) M e)
    (hc : SupercuspidalDeterminantCompatibility E e c) (ht : SupercuspidalTwistCompatibility E e c)
    {ι : ∀ n, ((L.ops K).linear.group n).X ≃ₜ* Langlands.GeneralLinear n E.Carrier}
    (h : (L.ops K).linear.CoherentRows c M.weilRow ι) :
    L.InductionCatalog.{u,v,w,i,r,o,a} F K ∧
      ∀ b, (L.ops K).linear.BlockTwists b (H.chart.single b (ι _)) :=
  ⟨⟨⟨H.packet⟩,H.determinants,E,ρ,M,e,c,H.continuous,hc,h.fromRows⟩,H.blocks hc ht h⟩

end LocalSystem
end Langlands.Endoscopy.Classification
