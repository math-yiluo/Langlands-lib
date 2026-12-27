import Langlands.Stabilization.Elliptic.EndoscopicPairCorrespondence
import Langlands.Stabilization.Elliptic.GaloisTransfer.EndoscopicPairCorrespondenceProof

namespace Langlands.Stabilization.Elliptic

/-- The regular pair correspondence restricted to triples with a split extension. -/
theorem endoscopicPairCorrespondence : EndoscopicPairCorrespondenceStatement := by
  intro F _ _ G L M hqs hsc p A z hz
  obtain ⟨hcmp, hfibre⟩ :=
    GaloisTransfer.endoscopicPairCorrespondence M hqs hsc p A.toGalois z hz
  exact ⟨fun B w => hcmp B.toGalois w, hfibre⟩

end Langlands.Stabilization.Elliptic
