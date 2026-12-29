import Langlands.Representation.Jacquet.DirectedAverage
import Langlands.Representation.Jacquet.SmoothTwist
import Langlands.Representation.Category.ExactFunctor

/-! # Exactness of smooth coinvariants for a directed compact cover -/

noncomputable section

open CategoryTheory

namespace Langlands.Jacquet

universe uR uG uV uW uX uI

variable {G : Type uG} [Group G] {U : Subgroup G} (M : Subgroup G)
  (hMU : M ≤ Subgroup.normalizer U)

section Ring

variable {R : Type uR} [CommRing R]

/-- Coinvariants preserve surjections for any subgroup over a commutative ring. -/
theorem map_surjective_of_surjective
    {V : Type uV} [AddCommGroup V] [Module R V]
    {W : Type uW} [AddCommGroup W] [Module R W]
    {ρ : Representation R G V} {σ : Representation R G W}
    (q : ρ.IntertwiningMap σ) (hq : Function.Surjective q) :
    Function.Surjective (map U M hMU q) := by
  intro y
  obtain ⟨w, rfl⟩ := mk_surjective σ U y
  obtain ⟨v, rfl⟩ := hq w
  exact ⟨mk ρ U v, rfl⟩

variable [TopologicalSpace G]

/-- Unnormalized coinvariants with the smooth action of a normalizing subgroup. -/
def smoothCoinvariantsFunctor (R : Type uR) [CommRing R] (U M : Subgroup G)
    (hMU : M ≤ Subgroup.normalizer U) :
    SmoothRep.{uR, uG, uV} R G ⥤ SmoothRep.{uR, uG, uV} R M where
  obj A := SmoothRep.of (action A.representation U M hMU)
    (isSmooth_action A.representation U M hMU A.isSmooth)
  map f := SmoothRep.ofHom (map U M hMU (SmoothRep.hom f))
  map_id A := SmoothRep.hom_ext' (map_id A.representation U M hMU)
  map_comp f g := SmoothRep.hom_ext' (map_comp U M hMU (SmoothRep.hom f) (SmoothRep.hom g))

@[simp] theorem smoothCoinvariantsFunctor_map_hom
    {A B : SmoothRep.{uR, uG, uV} R G} (f : A ⟶ B) :
    SmoothRep.hom ((smoothCoinvariantsFunctor R U M hMU).map f) =
      map U M hMU (SmoothRep.hom f) := rfl

end Ring

variable {k : Type uR} [Field k] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type uI} {K : ι → Subgroup G} (h : IsAveragingCover k U K)
  {V : Type uV} [AddCommGroup V] [Module k V]
  {W : Type uW} [AddCommGroup W] [Module k W]
  {X : Type uX} [AddCommGroup X] [Module k X]
  {ρ : Representation k G V} {σ : Representation k G W} {τ : Representation k G X}

include h

/-- Each class killed by the quotient map induced by `f` has a representative
in the kernel of `f`, even when `f` is not surjective. -/
theorem map_eq_zero_iff_exists_mk_of_isAveragingCover (f : ρ.IntertwiningMap σ)
    (hρ : IsSmooth ρ) (hσ : IsSmooth σ) (x : Coinvariants ρ U) :
    map U M hMU f x = 0 ↔ ∃ v, f v = 0 ∧ mk ρ U v = x := by
  constructor
  · obtain ⟨v, rfl⟩ := mk_surjective ρ U x
    rw [map_mk]
    intro hv
    obtain ⟨j, hj⟩ := (mk_eq_zero_iff_exists_normalizedAverage σ hσ K h (f v)).mp hv
    refine ⟨Compact.normalizedAverage ρ hρ (K j) (h.2.1 j) (h.2.2 j) v, ?_,
      mk_normalizedAverage_of_le ρ hρ (h.1.le j) (h.2.1 j) (h.2.2 j) v⟩
    exact (Compact.normalizedAverage_natural ρ hρ σ hσ _ _ _ f v).trans hj
  · rintro ⟨v, hv, rfl⟩
    rw [map_mk, hv, map_zero]

/-- An injection into a smooth representation remains injective on coinvariants. -/
theorem map_injective_of_isAveragingCover (i : ρ.IntertwiningMap σ)
    (hi : Function.Injective i) (hσ : IsSmooth σ) :
    Function.Injective (map U M hMU i) := by
  change Function.Injective (map U M hMU i).toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨v, hv, rfl⟩ := (map_eq_zero_iff_exists_mk_of_isAveragingCover M hMU h i
    (isSmooth_of_injective i hi hσ) hσ x).mp hx
  rw [hi (hv.trans (map_zero i).symm), map_zero]

/-- Middle exactness, without either endpoint condition. -/
theorem map_range_eq_ker_of_isAveragingCover (i : ρ.IntertwiningMap σ)
    (q : σ.IntertwiningMap τ) (hex : LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap)
    (hσ : IsSmooth σ) (hτ : IsSmooth τ) :
    LinearMap.range (map U M hMU i).toLinearMap = LinearMap.ker (map U M hMU q).toLinearMap := by
  ext x
  change _ ↔ map U M hMU q x = 0
  rw [map_eq_zero_iff_exists_mk_of_isAveragingCover M hMU h q hσ hτ]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨v, rfl⟩ := mk_surjective ρ U y
    refine ⟨i v, ?_, rfl⟩
    change i v ∈ LinearMap.ker q.toLinearMap
    rw [← hex]
    exact ⟨v, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    change w ∈ LinearMap.ker q.toLinearMap at hw
    rw [← hex] at hw
    obtain ⟨v, rfl⟩ := hw
    exact ⟨mk ρ U v, rfl⟩

/-- Short exactness on the actual quotient maps, with independent carrier universes. -/
theorem map_shortExact_of_isAveragingCover (i : ρ.IntertwiningMap σ) (q : σ.IntertwiningMap τ)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hex : LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap) (hσ : IsSmooth σ) :
    Function.Injective (map U M hMU i) ∧ Function.Surjective (map U M hMU q) ∧
      LinearMap.range (map U M hMU i).toLinearMap = LinearMap.ker (map U M hMU q).toLinearMap :=
  ⟨map_injective_of_isAveragingCover M hMU h i hi hσ, map_surjective_of_surjective M hMU q hq,
    map_range_eq_ker_of_isAveragingCover M hMU h i q hex hσ (isSmooth_of_surjective q hq hσ)⟩

/-- The smooth coinvariant functor preserves short exact sequences. -/
theorem smoothCoinvariantsFunctor_preservesShortExact :
    SmoothRep.PreservesShortExact (smoothCoinvariantsFunctor.{uR, uG, uV} k U M hMU) := by
  intro A B C i q hex
  exact map_shortExact_of_isAveragingCover M hMU h (SmoothRep.hom i) (SmoothRep.hom q)
    hex.1 hex.2.1 hex.2.2 B.isSmooth

end Langlands.Jacquet
