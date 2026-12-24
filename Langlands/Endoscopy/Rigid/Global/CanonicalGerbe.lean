import Langlands.Endoscopy.Rigid.Global.CanonicalClassStatement
import Langlands.Endoscopy.Rigid.Global.AdelicTower
import Langlands.Endoscopy.Rigid.Global.AdmissibleEmbeddings
import Langlands.Endoscopy.Rigid.CanonicalExtensionExistence
import Langlands.Endoscopy.Rigid.GerbeUniquenessProof

/-! # The canonical global gerbe and its localizing maps

Kaletha, *Global rigid inner forms*, §§3.5–3.6. Given the characterization
of the global class, choose its representative extension. A localizing map
can be chosen for any representative and any canonical local extension.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois

universe u

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {S T : Tower F}
  (hc : CanonicalClassStatement.{u}) (hS : S.Admissible ι)

/-- The global class given by the two conditions of Proposition 3.5.2. -/
def canonicalClass : BandH2 ι := (hc F ι S hS).exists.choose

theorem canonicalClass_spec : (canonicalClass hc hS).IsCanonical S :=
  (hc F ι S hS).exists.choose_spec

theorem canonicalClass_eq_iff {ξ : BandH2 ι} (T : Tower F) :
    canonicalClass hc hS = ξ ↔ ξ.IsCanonical T := by
  constructor
  · rintro rfl
    exact (canonicalClass_spec hc hS).changeTower T
  · exact fun h => (hc F ι S hS).unique (canonicalClass_spec hc hS) (h.changeTower S)

theorem canonicalClass_changeTower (hT : T.Admissible ι) :
    canonicalClass hc hS = canonicalClass hc hT :=
  (canonicalClass_eq_iff hc hS T).mpr (canonicalClass_spec hc hT)

/-- A representative profinite extension of the canonical class. -/
def canonicalGerbe : PExtension ι := (canonicalClass hc hS).extension

theorem canonicalGerbe_represents : (canonicalGerbe hc hS).Represents (canonicalClass hc hS) :=
  (canonicalClass hc hS).represents

theorem canonicalGerbe_changeTower (hT : T.Admissible ι) :
    canonicalGerbe hc hS = canonicalGerbe hc hT :=
  congrArg BandH2.extension (canonicalClass_changeTower hc hS hT)

/-- One canonical local extension at each place, with the actual place invariant. -/
def canonicalLocals (F : Type u) [Field F] [NumberField F] : LocalExtensions F :=
  (LocalExtensions.exists_canonical F canonicalExtensionExistence).choose

theorem canonicalLocals_spec (F : Type u) [Field F] [NumberField F] :
    LocalExtensions.IsCanonical (canonicalLocals F) :=
  (LocalExtensions.exists_canonical F canonicalExtensionExistence).choose_spec

variable {ξ : BandH2 ι} {E : PExtension ι}

/-- Localization from any representative, to any canonical local extension. -/
def BandH2.IsCanonical.localizingMap (hξ : ξ.IsCanonical S) (hE : E.Represents ξ)
    (v : Place F) {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}
    (hW : W.IsCanonical (placeInvariant v)) : LocalizingMap v E W :=
  (hξ.adelic.exists_localizingMap canonicalExtensionUniqueness hE v hW).some

/-- Localizing maps for the chosen global and local extensions. -/
def canonicalLocalizingMap (v : Place F) :
    LocalizingMap v (canonicalGerbe hc hS) (canonicalLocals F v) :=
  (canonicalClass_spec hc hS).localizingMap (canonicalGerbe_represents hc hS) v
    (canonicalLocals_spec F v)

include hc in
theorem exists_canonicalGerbe (F : Type u) [Field F] [NumberField F] :
    ∃ (ι : PlaceEmbeddings F (AlgebraicClosure F)) (S : Tower F) (_ : S.Admissible ι)
      (ξ : BandH2 ι) (E : PExtension ι), ξ.IsCanonical S ∧ E.Represents ξ ∧
        ∀ v : Place F, Nonempty (LocalizingMap v E (canonicalLocals F v)) :=
  ⟨admissibleEmbeddings F, admissibleTower F, admissibleTower_spec F, _, _,
    canonicalClass_spec hc (admissibleTower_spec F), canonicalGerbe_represents hc (admissibleTower_spec F),
    fun v => ⟨canonicalLocalizingMap hc (admissibleTower_spec F) v⟩⟩

end Langlands.Endoscopy.Rigid.Global
