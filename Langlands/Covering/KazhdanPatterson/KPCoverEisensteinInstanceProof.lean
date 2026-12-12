import Langlands.Covering.CentralCoverEisensteinTheorem
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstanceReduction
import Langlands.Covering.KazhdanPatterson.KPCoverSmoothSectionsReduction

namespace Langlands.KazhdanPatterson

universe u

/-- Bernstein–Lapid, Theorem 2.3 (1), (3), (4) and (6), for the compact-finite
Borel sections of the adelic Kazhdan–Patterson cover. -/
theorem kpCoverEisensteinInstance : KPCoverEisensteinInstanceStatement.{u} :=
  kpCoverEisensteinInstanceReduction Langlands.Covering.CentralCover.coverEisensteinTheorem.{u, u}

/-- The smooth torus theorem for the Kazhdan–Patterson covering implies the
smooth Borel section statement in Kazhdan–Patterson coordinates. -/
theorem kpCoverSmoothSections_of_smoothTorus (hSmooth : KPCoverSmoothTorusStatement.{u}) :
    KPCoverSmoothSectionsStatement.{u} :=
  kpCoverSmoothSectionsTorusReduction kpCoverEisensteinInstance hSmooth

end Langlands.KazhdanPatterson
