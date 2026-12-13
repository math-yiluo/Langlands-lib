import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries
import Langlands.Representation.Classification.JuxtaposedJacquetImage
import Langlands.Representation.Classification.SupercuspidalContragredientAux
import Langlands.Representation.Classification.SupercuspidalSupport
import Langlands.Representation.Smooth.FixedVectors.Definitions

/-! # Realizing a principal series subrepresentation in the group universe -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {B : BorelData G} {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {χ : B.UnramifiedCharacter}

/-- An irreducible model for `ρ` inside the principal series induced from `χ`, on a
space in the universe of `G`. -/
def IsPrincipalSeriesModel (B : BorelData G) (χ : B.UnramifiedCharacter)
    (ρ : Representation ℂ G V) (W : SmoothRep.{0,uG,uG} ℂ G) : Prop :=
  W.IsIrreducible ∧ W.IsSubrepresentation (B.principalSeries χ) ∧
    Nonempty (ρ.Equiv W.representation)

/-- An embedding gives a model by taking the actual invariant range. -/
theorem exists_principalSeriesModel (hirr : ρ.IsIrreducible)
    (i : ρ.IntertwiningMap (B.principalSeries χ).representation) (hi : Function.Injective i) :
    ∃ W, B.IsPrincipalSeriesModel χ ρ W := by
  let W := SmoothRep.subrepresentation (B.principalSeries χ) i.range
  let e : ρ.Equiv W.representation := Classification.JuxtaposedShuffle.rangeEquivOfInjective i hi
  exact ⟨W, (isIrreducible_iff_of_equiv e).mp hirr,
    ⟨SmoothRep.subtype _ _, SmoothRep.subtype_injective _ _⟩, ⟨e⟩⟩

namespace IsPrincipalSeriesModel

variable {W : SmoothRep.{0,uG,uG} ℂ G} (h : B.IsPrincipalSeriesModel χ ρ W)

include h

/-- The model is among the subquotients to which Weyl weight formulas apply. -/
theorem isSubquotient : W.IsSubquotient (B.principalSeries χ) := h.2.1.isSubquotient

/-- Recover an actual intertwining embedding on the original representation space. -/
theorem embedding : ∃ i : ρ.IntertwiningMap (B.principalSeries χ).representation,
    Function.Injective i := by
  obtain ⟨e⟩ := h.2.2
  obtain ⟨i, hi⟩ := h.2.1
  exact ⟨(SmoothRep.hom i).comp e.toIntertwiningMap, hi.comp e.injective⟩

/-- For a principal series with one-dimensional fixed space, a model is the spherical
constituent precisely when the original representation admits a nonzero fixed vector. -/
theorem isSphericalConstituent_iff
    (hdim : Module.finrank ℂ (fixedVectors (B.principalSeries χ).representation B.level.subgroup) = 1) :
    B.IsSphericalConstituent χ W ↔ Nontrivial (fixedVectors ρ B.level.subgroup) := by
  obtain ⟨e⟩ := h.2.2
  have he := (fixedVectorsEquiv e B.level.subgroup).finrank_eq
  constructor
  · intro hs
    exact Module.nontrivial_of_finrank_eq_succ (he.trans hs.2.2)
  intro hn
  refine ⟨h.1, h.isSubquotient, ?_⟩
  obtain ⟨i, hi⟩ := h.embedding
  have hinj : Function.Injective (fixedVectorsMap i B.level.subgroup) :=
    fun _ _ hxy => Subtype.ext (hi (congrArg Subtype.val hxy))
  have : Module.Finite ℂ (fixedVectors (B.principalSeries χ).representation B.level.subgroup) :=
    Module.finite_of_finrank_pos (by omega)
  have : Module.Finite ℂ (fixedVectors ρ B.level.subgroup) := Module.Finite.of_injective _ hinj
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hpos : 0 < Module.finrank ℂ (fixedVectors ρ B.level.subgroup) := Module.finrank_pos
  omega

end IsPrincipalSeriesModel

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData
