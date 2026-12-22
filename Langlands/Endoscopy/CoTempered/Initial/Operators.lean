import Langlands.Endoscopy.CoTempered.Initial.Models
import Langlands.Endoscopy.CoTempered.InitialUnitary

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR
open Langlands.LocalFactor CommonClosure Finsupp
open scoped Classical

universe u g r i o w t v k a l h f
variable {W : Type w} [DecidableEq W] {V : Type t} [Group V] [TopologicalSpace V]
  {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
  (T : JacquetTable B W)

namespace InitialOperators
variable {T} (O : InitialOperators T)

theorem isolated_of_line (b : W)
    (L : UnitaryLine T.system T.spectrum.code (T.jac b 1) (O.ind b) (Multiset.replicate 2 (b,1)) 2)
    (dual : ∀ p q, O.ind b (single p 1) q = O.ind b (single (O.A p) 1) (O.A q))
    (split : ∀ t, InitialDiscrete T.system t → (∀ d, (b,d) ∉ T.system.param t) →
      InitialIsolatedSplit T.system T.spectrum.code b (T.jac b 1) (O.ind b) t)
    (alt : ∀ t, InitialDiscrete T.system t → (∀ d, (b,d) ∉ T.system.param t) →
      ∀ σ : TableOcc B, single σ.code 1 ≤ O.ind b (single (T.spectrum.code t) 1) →
      single σ.code (1 : ℕ) + single (O.A σ.code) 1 =
        O.ind b (T.jac b 1 (single σ.code 1))) :
    O.Isolated b :=
  ⟨dual,InitialRankOne.of_unitaryLine L split alt⟩

end InitialOperators

variable {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)
    (O : InitialOperators T) (U : B.Duality)

local notation "Y₀" => fieldData c.X.D.factors.F c.X.D.factors.E

namespace InitialRules
variable {T c P D O U} (Z : InitialRules T c P D O U)

def inputs
    (hg : B.Y.group D.occ.code.1 = c.X.D.inducing.group)
    (he : HEq ((B.Y.group D.occ.code.1).model (U.dual _ D.occ.code.2)) c.X.D.π₀)
    (hπ : c.X.Almost P) :
    InitialTableInputs.{u,g,r,i,o,w,t,v,k,a,l,h,f} c P T D where
  A := O.A
  D' := O.neg
  I := O.ind
  res := O.res
  seg := O.seg
  standard := O.standard
  dual b d hd := AubertDerivative.of_multiplicity (O.multiplicity b d hd)
  even := by
    have hpar : T.spectrum.param D.occ = c.X.φ₀ := D.param
    rw [← hpar]
    intro b d hd hm hk hev hv
    obtain ⟨top⟩ := T.top D.occ b d hd hm
    exact Z.even b d hd hm hk hev (top.none_iff.mp hv)
  expansion := by
    let := (Y₀).topology
    let := LocalGroup.isNonarchimedean c.X.D.inducing.group
    intro b d hd hm
    change JacquetExpansion _ _ _ _ _ (O.neg b d (single (O.A D.occ.code) 1))
    rw [Z.agrees]
    exact Z.negative.expansion Y₀ (G := c.X.D.inducing.group) P _ hg Z.parabolics he hπ b d hd hm
      (c.blocks.dim_pos hm)
  zero b hb := ⟨(Z.zero b hb).highest, AubertDerivative.of_multiplicity (Z.zero b hb).dual,
    (Z.zero b hb).restrict⟩
  rankOne b hb := ⟨AubertDerivative.of_multiplicity (Z.isolated b hb).dual,
    (Z.isolated b hb).rankOne⟩

end InitialRules
end Langlands.Endoscopy.CoTempered
