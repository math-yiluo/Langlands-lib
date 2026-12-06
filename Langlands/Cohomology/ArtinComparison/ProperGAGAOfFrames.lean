import Langlands.Cohomology.ArtinComparison.ProperGAGAFrames
import Langlands.Cohomology.ArtinComparison.ProperFiniteLocallyFreeGAGA

/-! # Proper GAGA for finite locally free algebras from frames and global sections -/

namespace Langlands.Cohomology.ArtinComparison

/-- Proper GAGA for finite locally free analytic algebras follows from two parts of proper GAGA
for locally free sheaves: every finite locally free analytic algebra has an algebraic frame
atlas, and holomorphic sections of algebraic matrix cocycles are algebraic. -/
def ProperFiniteLocallyFreeGAGAOfFramesStatement : Prop :=
  ProperAnalyticAlgebraFrameAtlasStatement → ProperAlgebraicCocycleSectionsStatement →
    ProperFiniteLocallyFreeGAGAStatement

end Langlands.Cohomology.ArtinComparison
