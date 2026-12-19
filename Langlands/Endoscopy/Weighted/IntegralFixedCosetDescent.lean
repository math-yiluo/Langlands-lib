import Langlands.Endoscopy.Weighted.IntegralFixedCosetCompleted

/-! # Descent of fixed hyperspecial cosets from the completed unramified extension -/

namespace Langlands.Endoscopy.Weighted

universe u

/-- The fixed-coset assertion over the completed maximal unramified extension implies the
fixed-coset assertion over `F` (Waldspurger, *L'endoscopie tordue n'est pas si tordue*, end of
the proof of Lemma 5.7(i), using Lemma 4.2(i)). -/
def IntegralFixedCosetDescentStatement : Prop :=
  IntegralFixedCosetCompletedStatement.{u} → IntegralFixedCosetStatement.{u}

end Langlands.Endoscopy.Weighted
