import Langlands.Endoscopy.Classification.OrderedUnitMatch
import Langlands.Endoscopy.EllipticSL2.NonarchimedeanImage
import Langlands.Representation.Hecke.TestFunction

/-! # Realization of the ordered unit tensor on the elliptic torus -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis LocalField Correspondence EllipticSL2 Packet
open scoped MatrixGroups
set_option autoImplicit false
set_option maxHeartbeats 1600000

universe u v w i g r o a

variable {p : ℕ} [Fact p.Prime]
private local instance (F : PadicField.{0} p) : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
private local instance (F : PadicField.{0} p) : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
private local instance (F : PadicField.{0} p) : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
private local instance (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

attribute [local instance] LocalGalois.localNormedField torus_isTopologicalGroup
attribute [local instance high] torusTopology

attribute [local instance] torus_compact

private theorem connected_one {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K) (H : B.C.G)
    (hc : IsCompact ((B.Y.group H).identity : Set (B.Y.group H).X)) :
    ∃ h : B.S.ConnectedTest H, ∀ y : (B.Y.group H).identity.toSubgroup, h.val.val y.val = 1 := by
  let U := (B.Y.group H).identity
  let f := Hecke.TestFunction.characteristic U.isClopen hc
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro y hy
    exact Set.indicator_of_notMem (show y ∉ (U : Set _) from hy) (fun _ => (1 : ℂ))
  · intro y
    exact Set.indicator_of_mem (show y.val ∈ (U : Set _) from y.property) (fun _ => (1 : ℂ))

theorem orderedUnitMatch : OrderedUnitMatchStatement.{u,v,w,i,g,r,o,a} := by
  intro p _ F d _ ψ t _ _ _ _ μ _ dt _
  let : ProperSpace F.Carrier :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
  obtain ⟨c,hc,m,hm,he⟩ := exists_padicTransfer ψ μ dt t
  let k : SchwartzBruhat (Torus d) :=
    ⟨fun _ => 1, IsLocallyConstant.const 1, HasCompactSupport.of_compactSpace _⟩
  let l : SchwartzBruhat Unit :=
    ⟨fun _ => 1, IsLocallyConstant.const 1, HasCompactSupport.of_compactSpace _⟩
  have hk : k ∈ LinearMap.range (padicTransfer d ψ μ dt t) := by
    rw [range_padicTransfer]
    exact fun _ => rfl
  obtain ⟨φ,hφ⟩ := hk
  have hne : φ ≠ 0 := by
    intro h
    rw [h, map_zero] at hφ
    exact zero_ne_one (congrArg (fun b : SchwartzBruhat (Torus d) => b 1) hφ)
  have htr := (he φ k).mpr hφ.symm
  refine ⟨c,hc,m,hm,?_⟩
  intro R
  have hmch : R φ (fun y => l y.1 * k y.2) := by
    intro z hz
    exact (one_mul (k z)).trans (htr z hz)
  refine ⟨φ,l,k,hne,rfl,fun _ => rfl,hmch,?_,fun hempty => hempty φ l k hmch,?_⟩
  · let z := cayley d 1
    have hz : z.val.val.im ≠ 0 := by
      change (cayley d 1).val.val.im ≠ 0
      rw [cayley_im]
      exact div_ne_zero (mul_ne_zero two_ne_zero one_ne_zero) (cayley_den_ne_zero d 1)
    refine ⟨z,hz,fun hv => ?_⟩
    have hd := (transfers_iff_difference φ (residueNormalizedAbsoluteValue F.Carrier)
      (padicLambda d ψ) t (localStatement.1 F.Carrier d).1 m hc k).mp htr z hz
    rw [hv,mul_zero,mul_zero] at hd
    exact one_ne_zero hd
  intro W _ _ K B D x s hkind E hpoint α β M
  let : Subsingleton (B.Y.group E.split.pos.param.group).X := hpoint
  have hp : IsCompact ((B.Y.group E.split.pos.param.group).identity :
      Set (B.Y.group E.split.pos.param.group).X) := (Set.Finite.of_subsingleton _).isCompact
  have hn : IsCompact ((B.Y.group E.split.neg.param.group).identity :
      Set (B.Y.group E.split.neg.param.group).X) :=
    isCompact_iff_compactSpace.mpr β.toHomeomorph.compactSpace
  obtain ⟨h₁,h₁e⟩ := connected_one B E.split.pos.param.group hp
  obtain ⟨h₂,h₂e⟩ := connected_one B E.split.neg.param.group hn
  let h : E.Tests := (h₁, h₂)
  let f : B.S.Test (B.P x).group := Hecke.TestFunction.pullback α.symm.toHomeomorph φ
  have hs : B.S.Support (B.P x) s f := by
    intro ho
    rw [hkind] at ho
    contradiction
  have hf (y : SL(2, F.Carrier)) : f.val (α y) = φ y :=
    congrArg φ.val (α.symm_apply_apply y)
  have hh (z : Torus d) : B.S.tensor h.1 h.2 (1, (β z).val) = 1 :=
    (congrArg₂ (· * ·) (h₁e 1) (h₂e (β z))).trans (one_mul _)
  have hM : M f h := by
    change R (fun y => f.val (α y)) (fun y => B.S.tensor h.1 h.2 (1, (β y.2).val))
    rw [show (fun y => f.val (α y)) = φ.val from funext hf]
    exact fun z hz => (hh z).trans (htr z hz)
  exact ⟨⟨f,h,hs,hf,hh,hM⟩,fun hempty hi => hempty f h (hi f h hs hM)⟩

end Langlands.Endoscopy.Classification
