import Langlands.Endoscopy.CoTempered.Initial.Catalog

namespace Langlands.Endoscopy.CoTempered
universe u g r i o w t v k a l h

theorem jacquetTraceRows : JacquetTraceRowsStatement.{u,g,r,i,o,w,t,v,k,a,l,h} := by
  intro V _ _ K B
  refine ⟨?_,?_,?_⟩
  · intro x d E hx hp ho hi
    exact E.indices hx (E.comparison hp ho hi)
  · intro W _ J Λ S R ok c T D
    exact c.ambientOfTrace T D
  · intro W L x q X U Z G
    exact Z.labelsOfTrace G

end Langlands.Endoscopy.CoTempered
