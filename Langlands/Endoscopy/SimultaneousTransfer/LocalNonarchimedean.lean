import Langlands.Endoscopy.SimultaneousTransfer.LocalInjectivity
import Langlands.Endoscopy.SimultaneousTransfer.LocalRange
import Langlands.Endoscopy.SimultaneousTransfer.LocalCuspidal

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u w z

/-- The simultaneous local assertion with individual matching, filtration,
inversion and gluing hypotheses. -/
theorem localNonarchimedean : LocalNonarchimedeanStatement.{u,w,z} :=
  LocalFamily.nonarchimedean_of_parts localInjectivity localRange localCuspidal

end Langlands.Endoscopy.SimultaneousTransfer
