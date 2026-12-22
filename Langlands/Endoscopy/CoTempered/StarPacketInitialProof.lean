import Langlands.Endoscopy.CoTempered.Initial.Ordinary
import Langlands.Endoscopy.Parameter.ArthurBlocksProof

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Parameter

universe u g r i o w t v k a l h f

theorem starPacketInitial : StarPacketInitialStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f} := by
  intro hsh hd hs W inst
  have hi : inst = Classical.typeDecidableEq W := Subsingleton.elim _ _
  subst inst
  intro V _ _ K B J Λ S R ok c P T D hpresent hp H Z h
  exact initialOrdinaryCheck c P T D H arthurBlocks hsh hd hpresent hp Z
    tensorBlocks blockGamma hs blockLambda h

end Langlands.Endoscopy.CoTempered
