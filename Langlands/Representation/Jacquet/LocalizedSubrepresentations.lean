import Langlands.Representation.Induction.ClosedSemidirect
import Langlands.Representation.Category.Subquotients
import Langlands.Representation.Jacquet.LocalizationExactnessProof
import Langlands.Representation.Exponents.CentralCharacterIndependence

/-!
# Normalized localizations of subrepresentations

For a closed semidirect triple `(M, U, P)` with a character `χ` of `U`, the normalized
localization `r_{U,θ}` of a subrepresentation `S` of a smooth representation `A` is realized
as a subrepresentation of `r_{U,θ}(A)`: the image of `r_{U,θ}` applied to the inclusion. It
consists of the classes of the vectors of `S`. This file proves its functoriality, and that
when every compact subset of `U` is contained in a compact subgroup of `U`, equality of the
localized subrepresentations `S ≤ S'` forces the localization of the subquotient `S' / S` to
vanish.
-/

namespace Langlands.ClosedSemidirect.Character

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {T : Triple G} (χ : Character T)

/-- The normalized localization of a subrepresentation `S` of `A`, as the image of the
localized inclusion in the localization of `A`. -/
noncomputable def localizedSubrep (A : SmoothRep.{0, uG, uV} ℂ G)
    (S : Subrepresentation A.representation) :
    Subrepresentation (χ.normalizedLocalizationFunctor.obj A).representation :=
  (SmoothRep.hom (χ.normalizedLocalizationFunctor.map (SmoothRep.subtype A S))).range

/-- The localized subrepresentation consists of the classes of the vectors of `S`. -/
theorem mem_localizedSubrep (A : SmoothRep.{0, uG, uV} ℂ G)
    (S : Subrepresentation A.representation) (x : χ.normalizedLocalizationFunctor.obj A) :
    x ∈ χ.localizedSubrep A S ↔
      ∃ v ∈ S, Jacquet.Localization.mk A.representation T.U χ.theta v = x := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨w, rfl⟩ := Jacquet.Localization.mk_surjective _ T.U χ.theta y
    exact ⟨w.val, w.property, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨Jacquet.Localization.mk (SmoothRep.subrepresentation A S).representation T.U χ.theta
      ⟨v, hv⟩, rfl⟩

theorem mk_mem_localizedSubrep (A : SmoothRep.{0, uG, uV} ℂ G)
    {S : Subrepresentation A.representation} {v : A} (hv : v ∈ S) :
    Jacquet.Localization.mk A.representation T.U χ.theta v ∈ χ.localizedSubrep A S :=
  (χ.mem_localizedSubrep A S _).mpr ⟨v, hv, rfl⟩

theorem localizedSubrep_mono (A : SmoothRep.{0, uG, uV} ℂ G)
    {S S' : Subrepresentation A.representation} (h : S ≤ S') :
    χ.localizedSubrep A S ≤ χ.localizedSubrep A S' := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := (χ.mem_localizedSubrep A S x).mp hx
  exact χ.mk_mem_localizedSubrep A (h hv)

/-- The localization of the whole representation is everything. -/
theorem localizedSubrep_top (A : SmoothRep.{0, uG, uV} ℂ G) :
    χ.localizedSubrep A ⊤ = ⊤ := by
  apply le_antisymm le_top
  intro x _
  obtain ⟨v, rfl⟩ := Jacquet.Localization.mk_surjective A.representation T.U χ.theta x
  exact χ.mk_mem_localizedSubrep A (show v ∈ (⊤ : Subrepresentation A.representation) from
    trivial)

/-- Localizing the image of a subrepresentation gives the image of its localization. -/
theorem localizedSubrep_mapIntertwining {A B : SmoothRep.{0, uG, uV} ℂ G} (f : A ⟶ B)
    (S : Subrepresentation A.representation) :
    χ.localizedSubrep B (Subrepresentation.mapIntertwining (SmoothRep.hom f) S) =
      Subrepresentation.mapIntertwining
        (SmoothRep.hom (χ.normalizedLocalizationFunctor.map f)) (χ.localizedSubrep A S) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨w, ⟨v, hv, rfl⟩, rfl⟩ := (χ.mem_localizedSubrep B _ x).mp hx
    exact ⟨Jacquet.Localization.mk A.representation T.U χ.theta v,
      χ.mk_mem_localizedSubrep A hv, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (χ.mem_localizedSubrep A S y).mp hy
    exact χ.mk_mem_localizedSubrep B ⟨v, hv, rfl⟩

/-- Localizing the range of an intertwiner gives the range of its localization. -/
theorem localizedSubrep_range {A B : SmoothRep.{0, uG, uV} ℂ G} (f : A ⟶ B) :
    χ.localizedSubrep B (SmoothRep.hom f).range =
      (SmoothRep.hom (χ.normalizedLocalizationFunctor.map f)).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨w, ⟨v, rfl⟩, rfl⟩ := (χ.mem_localizedSubrep B _ x).mp hx
    exact ⟨Jacquet.Localization.mk A.representation T.U χ.theta v, rfl⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨v, rfl⟩ := Jacquet.Localization.mk_surjective A.representation T.U χ.theta y
    exact χ.mk_mem_localizedSubrep B ⟨v, rfl⟩

/-- The localization of the kernel lies in the kernel of the localization. -/
theorem localizedSubrep_ker_le {A B : SmoothRep.{0, uG, uV} ℂ G} (f : A ⟶ B) :
    χ.localizedSubrep A (SmoothRep.hom f).ker ≤
      (SmoothRep.hom (χ.normalizedLocalizationFunctor.map f)).ker := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := (χ.mem_localizedSubrep A _ x).mp hx
  change Jacquet.Localization.mk B.representation T.U χ.theta (SmoothRep.hom f v) = 0
  have hv' : SmoothRep.hom f v = 0 := hv
  rw [hv', map_zero]

/-- When every compact subset of `U` is contained in a compact subgroup of `U`, the
localization of an injective intertwiner is injective. -/
theorem normalizedLocalizationFunctor_map_injective
    (hU : Jacquet.Localization.IsLimitOfCompactSubgroups T.U)
    {A B : SmoothRep.{0, uG, uV} ℂ G} (f : A ⟶ B)
    (hf : Function.Injective (SmoothRep.hom f)) :
    Function.Injective (SmoothRep.hom (χ.normalizedLocalizationFunctor.map f)) :=
  Jacquet.Localization.map_injective_of_smooth T.U hU χ.theta χ.locallyConstant T.M
    T.normalizes χ.invariant (SmoothRep.hom f) hf B.isSmooth

/-- A subrepresentation `S` of `A` contained in `S'`, viewed as a subrepresentation of `S'`. -/
def subrepOf (A : SmoothRep.{0, uG, uV} ℂ G) (S S' : Subrepresentation A.representation) :
    Subrepresentation (SmoothRep.subrepresentation A S').representation where
  toSubmodule := S.toSubmodule.comap S'.toSubmodule.subtype
  apply_mem_toSubmodule g _ hv := S.apply_mem_toSubmodule g hv

/-- If `S ≤ S'` have the same localization and every compact subset of `U` is contained in a
compact subgroup of `U`, the localization of the subquotient `S' / S` vanishes. -/
theorem subsingleton_localization_subquotient
    (hU : Jacquet.Localization.IsLimitOfCompactSubgroups T.U)
    (A : SmoothRep.{0, uG, uV} ℂ G) {S S' : Subrepresentation A.representation} (hSS' : S ≤ S')
    (h : χ.localizedSubrep A S' ≤ χ.localizedSubrep A S) :
    Subsingleton (χ.normalizedLocalizationFunctor.obj
      (SmoothRep.subquotient A S' (subrepOf A S S'))) := by
  let A' := SmoothRep.subrepresentation A S'
  let q := SmoothRep.mkQ A' (subrepOf A S S')
  have hinj := χ.normalizedLocalizationFunctor_map_injective hU (SmoothRep.subtype A S')
    (SmoothRep.subtype_injective A S')
  refine ⟨fun x y => ?_⟩
  suffices hz : ∀ z : χ.normalizedLocalizationFunctor.obj
      (SmoothRep.subquotient A S' (subrepOf A S S')), z = 0 by rw [hz x, hz y]
  intro z
  obtain ⟨z', rfl⟩ := Jacquet.Localization.mk_surjective _ T.U χ.theta z
  obtain ⟨y, rfl⟩ := SmoothRep.mkQ_surjective A' (subrepOf A S S') z'
  have hy : Jacquet.Localization.mk A.representation T.U χ.theta y.val ∈
      χ.localizedSubrep A S := h (χ.mk_mem_localizedSubrep A y.property)
  obtain ⟨v, hv, hve⟩ := (χ.mem_localizedSubrep A S _).mp hy
  let v' : A' := ⟨v, hSS' hv⟩
  have hyv : Jacquet.Localization.mk A'.representation T.U χ.theta y =
        Jacquet.Localization.mk A'.representation T.U χ.theta v' := by
    apply hinj
    exact hve.symm
  have hq' : SmoothRep.hom q v' = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hv
  change SmoothRep.hom (χ.normalizedLocalizationFunctor.map q)
    (Jacquet.Localization.mk A'.representation T.U χ.theta y) = 0
  rw [hyv]
  change Jacquet.Localization.mk _ T.U χ.theta (SmoothRep.hom q v') = 0
  rw [hq', map_zero]

end Langlands.ClosedSemidirect.Character
