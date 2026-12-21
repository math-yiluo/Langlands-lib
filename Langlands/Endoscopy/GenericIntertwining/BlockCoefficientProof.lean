import Langlands.Endoscopy.GenericIntertwining.BlockJacquetSliceProof
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.Assembly
import Langlands.Endoscopy.GenericIntertwining.TwoBlockCoefficientProof

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

universe u v

theorem chamberCoefficient : ChamberCoefficient.{u,v} :=
  BlockLine.JacquetSliceStatement.chamberCoefficient.{u,v}
    BlockLine.jacquetSliceStatement.{u,v} jacquetExistence.{u,max u v}
    twoBlockCoefficient.{u,v}

end Langlands.Endoscopy.GenericIntertwining.BlockModels
