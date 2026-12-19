import Langlands.Endoscopy.Weighted.CentralizerHeightAssembly
import Langlands.Endoscopy.Weighted.CentralizerHeightSide
import Langlands.Endoscopy.Weighted.CentralizerHeightReductionStatement

/-! # Reduction of the actual centralizer heights to the Iwasawa, Levi-model and negation inputs -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

/-- **Actual centralizer heights from the inputs.** The Iwasawa decomposition and integrality
for Levi cocharacters (`LeviCocharacterIwasawaStatement`), the reductive models of torus
centralizers (`TorusCentralizerModelStatement`) and the negation stability of the relative roots
of split tori (`SplitTorusRootNegationStatement`) imply `CentralizerHeightStatement`. -/
theorem centralizerHeightReduction : CentralizerHeightReductionStatement.{u, v, w, w'} := by
  intro hI hII hN F _ _ _ _ G M _ _ X B U m T H _ _ i j P C L UD hK ho E _ _ _ A₀' i' R' Rr' V'
    A₀ i₀ R Rr V g hg hκ horth
  have : Smooth G.X.hom := smooth_of_isReductive_model T.ambient T.redG
  have : ConnectedSpace G.X.left := connectedSpace_of_isReductive_model T.ambient T.redG
  have hlev : T.ambient.integralPoints.comap (rationalPoints.map m) = T.levi.integralPoints := by
    rw [← T.level]
    exact T.levelM
  let tw := V'.heightData hI U T.ambient T.levi T.redG T.redM ⟨T.inclusion⟩ T.level hlev T.twist
  obtain ⟨ce, hceA, hceE, hceθ, hceP, -, hceproj, hceN⟩ :=
    exists_centralizerHeightData hI hII L UD hK ho Rr V
  have hD : IsConnectedReductive P.D := isConnectedReductive_of_isReductive_model C.model C.reductive
  have hneg : ∀ χ ∈ relativeRoots i₀, -χ ∈ relativeRoots i₀ := hN F P.D hD A₀ Rr.split i₀
  have hreg : ∀ ν : cocharacterLattice V'.torus,
      IsRegular R' (Rr'.subtorusSpace V'.f) (Rr'.vector (ν ≫ V'.f)) →
      (Dynamic.centralizer (CommGroupScheme.groupHom (ν ≫ V'.f) ≫ i')).IsRepresentedBy m :=
    fun ν hν => V'.dynamicCentralizer_isRepresentedBy hν
  have hproj : ∀ r, (tw.leviHeight (rationalPoints.map L.rM r) : E) =
      (Rr'.subtorusSpace V'.f).starProjection (ce.leviHeight r : E) := by
    intro r
    simp only [TwistedHeightData.leviHeight, hceproj]
    exact V'.project_localHeight_eq_starProjection V L.rM g hg hκ horth r
  exact ⟨centralizerHeightData L hK g hg hκ hneg hreg tw ce rfl rfl hceE hceN hproj,
    centralizerHeightData_isActual L hK g hg hκ hneg hreg tw ce rfl rfl hceE hceN hproj rfl rfl
      rfl V'.realizesPairing hceA hceθ hceP⟩

end Langlands.Endoscopy.Weighted
