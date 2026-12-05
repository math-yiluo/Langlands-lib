import Langlands.Automorphic.Unramified.CyclicBaseChangeUnitarySupportComparisonStatement

universe uK uV uP

namespace Langlands.Automorphic.IsobaricData

/-- The unitary support comparison for cyclic base change with both number fields
in `Type` and both isobaric presentations in the same universe `uP`. -/
abbrev CyclicBaseChangeUnitarySupportComparisonInTypeStatement : Prop :=
  CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, 0, 0, uP, uP}

end Langlands.Automorphic.IsobaricData
