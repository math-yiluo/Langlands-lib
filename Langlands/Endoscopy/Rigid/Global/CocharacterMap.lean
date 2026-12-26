import Langlands.Endoscopy.Rigid.Global.CocharacterSum

/-! # Functoriality in pairs of cocharacter groups

The maps of linear objects for the comparison diagrams of Kaletha,
*Global rigid inner forms*, §3.7.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.CocharacterData

open Finsupp

universe u v w t t' t''

variable {Γ : Type u} [Group Γ] {Y : Type t} [AddCommGroup Y]
  {Y' : Type t'} [AddCommGroup Y'] {Y'' : Type t''} [AddCommGroup Y'']
  {X : Type w} {V : Type v}

/-- Equivariant coefficient map preserving the inner groups. -/
structure Hom (C : CocharacterData Γ Y) (D : CocharacterData Γ Y') where
  lin : Y →ₗ[ℤ] Y'
  comm : ∀ (σ : Γ) y, lin (C.act σ y) = D.act σ (lin y)
  inner : ∀ y ∈ C.inner, lin y ∈ D.inner

namespace Hom

variable {C : CocharacterData Γ Y} {D : CocharacterData Γ Y'} {E : CocharacterData Γ Y''}
  (g : D.Hom E) (f : C.Hom D)

/-- Identity on a pair of groups. -/
def id (C : CocharacterData Γ Y) : C.Hom C :=
  ⟨LinearMap.id, fun _ _ => rfl, fun _ h => h⟩

/-- Composition of coefficient maps. -/
def comp : C.Hom E :=
  ⟨g.lin.comp f.lin, fun σ y => by simp only [LinearMap.comp_apply, f.comm, g.comm],
    fun y h => g.inner _ (f.inner y h)⟩

/-- Apply the coefficient homomorphism at each position. -/
def divisors (X : Type w) : (X →₀ Y) →ₗ[ℤ] (X →₀ Y') := mapRange.linearMap f.lin

@[simp] theorem divisors_single (x : X) (y : Y) :
    f.divisors X (single x y) = single x (f.lin y) := by
  rw [divisors, mapRange.linearMap_apply, mapRange_single]

theorem degree_divisors (d : X →₀ Y) : degree (f.divisors X d) = f.lin (degree d) := by
  have he : ∑ x ∈ d.support, single x (d x) = d := d.sum_single
  rw [← he, map_sum, map_sum, map_sum, map_sum]
  simp only [divisors_single, degree_single]

theorem map_numerator {A : Set X} {d : X →₀ Y} (hd : d ∈ C.numerator A) :
    f.divisors X d ∈ D.numerator A := by
  refine D.mem_numerator.mpr ⟨by rw [f.degree_divisors, hd.1, map_zero], fun x hx => ?_⟩
  exact f.inner _ (hd.2 x hx)

variable [MulAction Γ X]

theorem divisors_delta (σ : Γ) (x : X) (y : Y) :
    f.divisors X (C.delta σ x y) = D.delta σ x (f.lin y) := by
  rw [delta_apply, delta_apply, map_sub, divisors_single, divisors_single, f.comm]

theorem map_relations (X : Type w) [MulAction Γ X] :
    C.relations X ≤ (D.relations X).comap (f.divisors X) := by
  apply Submodule.span_le.mpr
  rintro d ⟨σ, x, y, hy, hd⟩
  change f.divisors X d ∈ D.relations X
  rcases hd with ⟨z, rfl⟩ | ⟨he, rfl⟩
  · rw [map_sub, f.divisors_delta, f.divisors_delta]
    exact D.pair_mem _ _ _ _ (f.inner y hy)
  · rw [f.divisors_delta]
    exact D.fixed_mem _ _ _ (f.inner y hy) (by rw [← f.comm, he])

/-- Induced map on global plus groups. -/
def mapPlus (A : Set X) : C.plus A →ₗ[ℤ] D.plus A :=
  (((C.relations X).mapQ (D.relations X) (f.divisors X) (f.map_relations X)).comp
    (C.plus A).subtype).codRestrict _ (by
      rintro ⟨_, d, hd, rfl⟩
      exact ⟨_, f.map_numerator hd, rfl⟩)

theorem mapPlus_class (A : Set X) (d : X →₀ Y) (hd : d ∈ C.numerator A) :
    f.mapPlus A (C.divisorClass A d hd) = D.divisorClass A _ (f.map_numerator hd) := rfl

/-- Functoriality of global torsion classes. -/
def mapTor (A : Set X) : C.PlusTor A →ₗ[ℤ] D.PlusTor A := onTorsion (f.mapPlus A)

theorem mapTor_comp (A : Set X) : (g.comp f).mapTor A = (g.mapTor A).comp (f.mapTor A) := by
  apply LinearMap.ext
  rintro ⟨⟨_, d, hd, rfl⟩, ht⟩
  apply Subtype.ext
  apply Subtype.ext
  change (E.relations X).mkQ ((g.comp f).divisors X d) =
    (E.relations X).mkQ (g.divisors X (f.divisors X d))
  rw [divisors, comp, mapRange.linearMap_comp]
  rfl

theorem mapTor_id (A : Set X) : (id C).mapTor A = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨⟨_, d, hd, rfl⟩, ht⟩
  apply Subtype.ext
  apply Subtype.ext
  change (C.relations X).mkQ ((id C).divisors X d) = (C.relations X).mkQ d
  rw [divisors, id, mapRange.linearMap_id, LinearMap.id_apply]

/-- Induced map on the quotient by stabilizer augmentation. -/
def mapLocal (a : X) : C.LocalPlus a →ₗ[ℤ] D.LocalPlus a :=
  (C.augmentationAt a).mapQ (D.augmentationAt a) f.lin (by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, y, hσ, hy, rfl⟩
    change f.lin (C.act σ y - y) ∈ D.augmentationAt a
    rw [map_sub, f.comm]
    exact Submodule.subset_span ⟨σ, _, hσ, f.inner y hy, rfl⟩)

theorem mapLocal_term {a : X} (r : Transporters Γ a) (x : X) (y : Y) :
    f.mapLocal a (C.term r x y) = D.term r x (f.lin y) := by
  classical
  by_cases hx : ∃ σ : Γ, σ • x = a
  · rw [term, term, ite_eq_left hx, ite_eq_left hx, LinearMap.comp_apply,
      LinearMap.comp_apply, ← f.comm]
    rfl
  rw [C.term_of_miss r hx, D.term_of_miss r hx, map_zero]

theorem mapLocal_localize (A : Set X) {a : X} (r : Transporters Γ a) (z : C.plus A) :
    f.mapLocal a (C.localize A r z) = D.localize A r (f.mapPlus A z) := by
  rcases z with ⟨_, d, hd, rfl⟩
  change f.mapLocal a (lsum ℤ (C.term r) d) = lsum ℤ (D.term r) (f.divisors X d)
  have he : ∑ x ∈ d.support, single x (d x) = d := d.sum_single
  rw [← he, map_sum, map_sum, map_sum, map_sum]
  simp only [lsum_single, divisors_single, f.mapLocal_term]

theorem mapLocal_localizeTor (A : Set X) (a : X) (z : C.PlusTor A) :
    onTorsion (f.mapLocal a) (C.localizeTor A a z) = D.localizeTor A a (f.mapTor A z) :=
  Subtype.ext (f.mapLocal_localize A (Transporters.choose Γ a) z.val)

theorem mapTor_shriek {X' : Type*} [MulAction Γ X'] {A : Set X} {A' : Set X'}
    {s : X → X'} (hc : C.RespectsAction s) (hd : D.RespectsAction s)
    (hs : Set.MapsTo s A A') (z : C.PlusTor A) :
    f.mapTor A' (shriekTor hc hs z) = shriekTor hd hs (f.mapTor A z) := by
  rcases z with ⟨⟨_, d, h, rfl⟩, ht⟩
  apply Subtype.ext
  apply Subtype.ext
  change (D.relations X').mkQ (f.divisors X' (lmapDomain Y ℤ s d)) =
    (D.relations X').mkQ (lmapDomain Y' ℤ s (f.divisors X d))
  have he : ∑ x ∈ d.support, single x (d x) = d := d.sum_single
  rw [← he, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  simp only [lmapDomain_apply, mapDomain_single, divisors_single]

/-- Coefficient map on the full augmentation quotient. -/
def mapFull : (Y ⧸ C.fullAugmentation) →ₗ[ℤ] (Y' ⧸ D.fullAugmentation) :=
  C.fullAugmentation.mapQ D.fullAugmentation f.lin (by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, y, hy, rfl⟩
    change f.lin (C.act σ y - y) ∈ D.fullAugmentation
    rw [map_sub, f.comm]
    exact Submodule.subset_span ⟨σ, _, f.inner y hy, rfl⟩)

theorem mapFull_toFull (a : X) (x : C.LocalPlus a) :
    f.mapFull (C.toFull a x) = D.toFull a (f.mapLocal a x) := by
  obtain ⟨y, rfl⟩ := (C.augmentationAt a).mkQ_surjective x
  rfl

variable (P : PlaceSystem Γ V X)

/-- Apply the local maps simultaneously. -/
def mapFamily : P.LocalFamily C →ₗ[ℤ] P.LocalFamily D :=
  DirectSum.lmap fun v => onTorsion (f.mapLocal (P.dot v))

theorem mapFamily_localizations (z : C.PlusTor P.chosen) :
    f.mapFamily P (P.localizations C z) = P.localizations D (f.mapTor P.chosen z) :=
  DirectSum.ext fun v => f.mapLocal_localizeTor P.chosen (P.dot v) z

theorem sumMap_mapFamily (x : P.LocalFamily C) :
    P.sumMap D (f.mapFamily P x) = onTorsion f.mapFull (P.sumMap C x) := by
  classical
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp only [map_zero]
  · intro v y
    rw [mapFamily, DirectSum.lmap_of, PlaceSystem.sumMap, PlaceSystem.sumMap,
      ← DirectSum.lof_eq_of ℤ, ← DirectSum.lof_eq_of ℤ,
      DirectSum.toModule_lof, DirectSum.toModule_lof]
    exact Subtype.ext (f.mapFull_toFull (P.dot v) y.val).symm
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, hx, hy]

end Hom

end Langlands.Endoscopy.Rigid.Global.CocharacterData
