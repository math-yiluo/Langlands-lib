import Langlands.Ngo.Local.SpringerApproximation
import Langlands.Ngo.CameralTwistedFixedProof
import Langlands.Ngo.CameralTwistedRootProof
import Langlands.Ngo.ToralTwistWeylProof
import Langlands.Ngo.PinnedKostant
import Langlands.Ngo.CameralTwistedComparisonProof

/-! # Uniform comparison over all finite coefficient extensions -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.Loop
open Langlands.GroupScheme.Loop.DiscScalars Langlands.Ngo.ToralTwist
universe u v w z

namespace Langlands.Ngo.Local

theorem springerApproximation : SpringerApproximationStatement.{u,v,w,z} := by
  intro k _ _ kv _ _ _ G _ p hg X _ _ _ I _ Y _ _ _ P _ e D _ ρ a A β ha B V W U χ ε K x hx
  have hb : GoodCharacteristic k (p.base.map e) := by
    rwa [GoodCharacteristic, coxeterBound_map]
  obtain ⟨ω⟩ := toralTwistWeyl (discStructure k kv) ρ a A
  obtain ⟨F⟩ := cameralTwistedFixed k P _ hb (discStructure k kv) ρ a A
  obtain ⟨R⟩ := cameralTwistedRoot k P _ hb (discStructure k kv) ρ a A F
  obtain ⟨i, hi, _⟩ := cameralTwistedComparison hg ha K F R
  obtain ⟨N, hN, ht⟩ := CameralFrameMap.uniform_actionIso (p.base.map e) hb ω
    hi (R.evaluation_isRoot i) hg x hx
  refine ⟨N, hN, ?_⟩
  intro k' _ _ _ d hd
  obtain ⟨t⟩ := ht k' (baseParameter (k := k) x k') d rfl hd
  exact ⟨compareExtended (SectionSymmetry.ofKostant K hg) x d (twistedRegularOrbit hg K).1.subset
    (t (CommRingCat.of (kv ⊗[k] k')) _ (probe k kv k'))⟩

end Langlands.Ngo.Local
