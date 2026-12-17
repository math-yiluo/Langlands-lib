import Langlands.Ngo.PinnedKostant
import Langlands.Ngo.ChevalleyRestrictionProof
import Langlands.Ngo.KostantSectionProof
import Langlands.Ngo.AffineTwistProof
import Langlands.Ngo.EtaleTwistMapProof
import Langlands.Ngo.Endoscopy.GroupTwistProof
import Langlands.Ngo.Endoscopy.FormProof
import Langlands.GroupScheme.Lie.RelativeVectorGlobalProof
import Langlands.Ngo.ToralTwistCoverProof
import Langlands.Ngo.ToralTwistWeylProof
import Langlands.Ngo.ToralTwistTorsorProof
import Langlands.Ngo.ToralTwistInvariantsProof

/-! # The pinned Kostant section and the Weyl cover of its base -/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo

/-- One split characteristic map and section descend to every pinned form,
with the twisted Weyl cover over the same quotient. -/
theorem pinnedKostant : PinnedKostantStatement.{u} := by
  intro k _ D hk
  have hg := (goodCharacteristic_split_iff k D).mpr hk
  obtain ⟨r, hr, _⟩ := chevalleyRestriction k (splitGroup D k) (splitPinning D k) hg
  let χ := characteristicMapOf (splitPinning D k) r
  have hχ : IsCharacteristicMap (splitPinning D k) χ := ⟨r, hr, rfl⟩
  obtain ⟨ε, hε, _⟩ := kostantSection k (splitGroup D k) (splitPinning D k) hg χ hχ
  refine ⟨χ, ε, hχ, hε, ?_⟩
  intro S f ρ
  let a := (basedAutomorphisms D.datum D.base).subtype
  refine ⟨ToralTwist.exists_of_descent f ρ a affineTwist twistMap,
    (PinnedForm.exists_of_descent affineTwist twistMap groupTwist D f ρ).nonempty, ?_⟩
  intro A B
  have hB := pinnedForm D f ρ B
  let : IsAffineHom B.bundle.X.hom := hB.isReductive.isAffineHom
  let : IsAffineHom ((GroupScheme.baseChange f).obj (splitGroup D k)).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (splitGroup D k).X.hom f)
      (splitPinning D k).isConnectedReductive.isAffineHom
  obtain ⟨V⟩ := (relativeVector (splitGroup D k)).1
  obtain ⟨U⟩ := (relativeVector ((GroupScheme.baseChange f).obj (splitGroup D k))).1
  obtain ⟨L⟩ := (relativeVector B.bundle).1
  obtain ⟨hfin, hflat, hsurj, het⟩ := toralTwistCover k D.datum D.base hk f ρ a A
  obtain ⟨W⟩ := toralTwistWeyl f ρ a A
  exact ⟨⟨hB, V, U, L, PinnedForm.kostantPair A B V U L hg hχ hε,
    hfin, hflat, hsurj, het, W, toralTwistTorsor k D.datum D.base hk f ρ a A W,
    fun g => toralTwistInvariants k D.datum D.base hk f ρ a A W g⟩⟩

end Langlands.Ngo
