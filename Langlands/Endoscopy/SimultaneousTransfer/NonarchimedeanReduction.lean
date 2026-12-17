import Langlands.Endoscopy.SimultaneousTransfer.Reduction
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent
import Langlands.Endoscopy.SimultaneousTransfer.EllipticDetection
import Langlands.Endoscopy.SimultaneousTransfer.CuspidalGluing
import Langlands.Endoscopy.SimultaneousTransfer.FilteredInjectivity
import Langlands.Endoscopy.SimultaneousTransfer.FilteredImage
import Langlands.Endoscopy.SimultaneousTransfer.FilteredCuspidal

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w z

/-- Assemble the unique transfer and its image assertions from the elliptic and Levi inputs
of the nonarchimedean reduction of MW I.4.11(i). -/
theorem nonarchimedeanReduction : NonarchimedeanReductionStatement.{u,v,w,z} := by
  intro D m L hcov hmatch hdet hextend hgrade hlead hdetect hlift hinv Ω _ π hlocal
  have component (e : D.E) :=
    transferDescent D.source (D.stable (D.top e)) (m e) (hmatch e) (hdet e)
  choose t ht using fun e => (component e).exists
  let T : D.source.Q →ₗ[ℂ] D.Elliptic := LinearMap.pi t
  have hT : D.Transfers m T := fun e => ht e
  refine ⟨T, hT, ?_, ?_⟩
  · intro S hS
    apply LinearMap.ext
    intro x
    funext e
    exact LinearMap.congr_fun ((component e).unique (hS e) (hT e)) x
  · obtain ⟨U, hcomp⟩ := hextend T hT
    have hker := ellipticDetection D m hinv T hT
    have hcusp := cuspidalGluing D m π hlocal hdet T hT
    exact ⟨filteredInjectivity D L hcov hgrade hdetect T U hcomp hker,
      filteredImage D L hgrade hlead hlift T U hcomp hcusp,
      filteredCuspidal D L T U hcomp hcusp⟩

end Langlands.Endoscopy.SimultaneousTransfer
