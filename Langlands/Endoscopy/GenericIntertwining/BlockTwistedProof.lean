import Langlands.Endoscopy.GenericIntertwining.BlockCoefficientProof
import Langlands.Endoscopy.GenericIntertwining.BlockTwistedReduction

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

universe u v z

/-- Every normalized value at zero preserves the Jacquet functional under twisted matching. -/
theorem twistedWhittaker : TwistedWhittaker.{u,v,z} :=
  ChamberCoefficient.twisted.{u,v,z} chamberCoefficient.{u,v}

end Langlands.Endoscopy.GenericIntertwining.BlockModels
