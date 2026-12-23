import Langlands.Endoscopy.Rigid.CanonicalExtension.Construction
import Langlands.Endoscopy.Rigid.CanonicalExtension.Tower
import Langlands.Endoscopy.Rigid.ArchimedeanGalois
import Langlands.Endoscopy.Rigid.LevelVanishing

/-!
# Existence of the canonical extension from the levelwise computation

`CanonicalExtensionExistenceStatement` follows from `LevelSecondCohomologyStatement`, using the
additivity of the local invariant map (`IsLocalInvariant.map_add`).
-/

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

/-- The levelwise computation of `H²(Γ, u_{E/F,n})` gives an extension of `Γ` by `u` with the
canonical class. -/
theorem canonicalExtensionExistence_of_levelSecond (hL : LevelSecondCohomologyStatement.{u}) :
    CanonicalExtensionExistenceStatement.{u} := by
  intro F K _ _ _ _ inv hinv
  have : CharZero F := charZero_of_isLocalInvariant hinv
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨T⟩ := nonempty_levelTower hinv
  exact exists_isCanonical_of_levelSecond hL hinv hinv.map_add T

end Langlands.Endoscopy.Rigid
