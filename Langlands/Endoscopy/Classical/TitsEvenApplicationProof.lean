import Langlands.Endoscopy.Classical.TitsEvenApplication
import Langlands.Endoscopy.Classical.TitsEvenBasedProof
import Langlands.Endoscopy.Classical.TitsEvenGeometryProof
import Langlands.Endoscopy.Classical.TitsEvenFullGeometryProof
import Langlands.Endoscopy.Classical.TitsEvenFullParabolicProof
import Langlands.Endoscopy.Classical.TitsPathProof

/-! # Pinned products for the two even orthogonal groups -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even

open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v

/-- The pinned product law in `SO_{2m+2}` and `O_{2m+2}` follows from the realization and
transport of the standard Levis in both groups, the two based transporter descriptions and
the parabolic decompositions of `O_{2m+2}`. -/
theorem application_of (hg : GeometryStatement.{u, v}) (hfg : FullGeometryStatement.{u, v})
    (hb : BasedStatement.{u, v}) (hfp : FullParabolicStatement.{u}) :
    ApplicationStatement.{u, v} := by
  intro p _ F m d K _ _ _ r hr
  refine ⟨fun s t q => ?_, ⟨fun s => fullParabolic hfp F s, fun s => ⟨rfl, rfl, rfl⟩⟩, ?_⟩
  · obtain ⟨hs, -, ts⟩ := hg F m d K r hr s
    obtain ⟨ht, -, tt⟩ := hg F m d K r hr t
    obtain ⟨hq, -, -⟩ := hg F m d K r hr q
    exact Frame.path hs ht.2.1 hq.2.1 (ts t) (tt q) (ts q)
      (hb F m d K r hr s t).1 (hb F m d K r hr t q).1 (hb F m d K r hr s q).1
  · intro s t q D E H hD hE hH
    obtain ⟨hs, -, ts⟩ := hfg F m d K r hr s D hD
    obtain ⟨ht, -, tt⟩ := hfg F m d K r hr t E hE
    obtain ⟨hq, -, -⟩ := hfg F m d K r hr q H hH
    exact Frame.path hs ht.2.1 hq.2.1 (ts t E hE) (tt q H hH) (ts q H hH)
      ((hb F m d K r hr s t).2 D E hD hE) ((hb F m d K r hr t q).2 E H hE hH)
      ((hb F m d K r hr s q).2 D H hD hH)

/-- The pinned product law for special and full even orthogonal groups, including
the central correction for lifts that transport the full Levis. -/
theorem application : ApplicationStatement.{u, v} :=
  application_of geometry fullGeometry based fullParabolicStatement

end Langlands.Endoscopy.ClassicalTits.Even
