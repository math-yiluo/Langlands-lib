import Langlands.Endoscopy.Rigid.Global.AdmissibleTower
import Langlands.Galois.FrobeniusDensity

/-! # Compatible lifts of places for the global rigid band

Use a fresh prime for each element of each finite Galois quotient. Conjugate
the embedding so that the image of a local Frobenius lift is the prescribed
element. A single family of embeddings then works throughout the tower.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois IsDedekindDomain GaloisRepresentation

universe u

variable {F : Type u} [Field F] [NumberField F]

namespace LiftSelection

/-- The chosen global geometric Frobenius in automorphism notation. -/
abbrev frobenius (v : HeightOneSpectrum (𝓞 F)) : Gal(AlgebraicClosure F/F) :=
  globalGeometricFrobenius v

/-- Realize one prescribed quotient value outside a finite set of places. -/
theorem fresh (i : Index F) (σ : i.level.Quot) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ v ∉ S, ∃ t : Gal(AlgebraicClosure F/F),
      (QuotientGroup.mk (t * frobenius v * t⁻¹) : i.level.Quot) = σ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective σ
  let U : Set Gal(AlgebraicClosure F/F) := {x | g⁻¹ * x ∈ i.level.subgroup}
  have ho : IsOpen U := i.level.subgroup.isOpen.preimage (continuous_const_mul g⁻¹)
  have hg : g ∈ U := by
    change g⁻¹ * g ∈ i.level.subgroup
    rw [inv_mul_cancel]
    exact i.level.subgroup.one_mem
  obtain ⟨_, hx, v, hv, _, t, rfl⟩ := dense_iff_inter_open.mp
    (dense_conjugates_globalGeometricFrobenius_degreeOne S) U ho ⟨g, hg⟩
  exact ⟨v, hv, t, (QuotientGroup.eq.mpr hx).symm⟩

/-- Countable simultaneous choices with a distinct prime for each value. -/
private theorem select (e : ℕ → Σ i : Index F, i.level.Quot) :
    ∃ p : ℕ → HeightOneSpectrum (𝓞 F), Function.Injective p ∧
      ∀ n, ∃ t : Gal(AlgebraicClosure F/F),
        (QuotientGroup.mk (t * frobenius (p n) * t⁻¹) :
          (e n).1.level.Quot) = (e n).2 := by
  classical
  choose q hq using fun n => fresh (e n).1 (e n).2
  let used : ℕ → Finset (HeightOneSpectrum (𝓞 F)) :=
    Nat.rec ∅ (fun n S => insert (q n S) S)
  let p (n : ℕ) := q n (used n)
  have hp (n) : p n ∉ used n := (hq n (used n)).1
  have hmem {m n} (hmn : m < n) : p m ∈ used n := by
    induction hmn with
    | refl => exact Finset.mem_insert_self _ _
    | @step n _ ih => exact Finset.mem_insert_of_mem ih
  refine ⟨p, ?_, fun n => (hq n (used n)).2⟩
  intro m n he
  rcases lt_trichotomy m n with h | h | h
  · exact False.elim (hp n (he ▸ hmem h))
  · exact h
  · exact False.elim (hp m (he.symm ▸ hmem h))

/-- Precomposition by the inverse conjugator changes the decomposition
homomorphism by conjugation in the desired direction. -/
def embeddings (t : HeightOneSpectrum (𝓞 F) → Gal(AlgebraicClosure F/F)) :
    PlaceEmbeddings F (AlgebraicClosure F) where
  finite v := ((PlaceEmbeddings.standard F).finite v).comp ((t v)⁻¹).toAlgHom
  infinite := (PlaceEmbeddings.standard F).infinite

theorem decomp_frobenius (t : HeightOneSpectrum (𝓞 F) → Gal(AlgebraicClosure F/F))
    (v : HeightOneSpectrum (𝓞 F)) :
    decomp (embeddings t) (.inr v) (geometricFrobeniusLift v) =
      t v * frobenius v * (t v)⁻¹ := by
  let g : Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F) :=
    geometricFrobeniusLift v
  have he := decompositionHom_comp ((PlaceEmbeddings.standard F).finite v) ((t v)⁻¹) g
  rw [inv_inv, PlaceEmbeddings.decompositionHom_standard_finite] at he
  exact he

/-- The lifts at different finite levels are obtained by restricting a
single embedding for each place, chosen simultaneously for all levels. -/
theorem exists_covering (F : Type u) [Field F] [NumberField F] :
    ∃ ι : PlaceEmbeddings F (AlgebraicClosure F), CoversQuotients ι := by
  have : Countable (Index F) := Index.countable
  have : Nonempty (Σ i : Index F, i.level.Quot) :=
    ⟨⟨Classical.arbitrary (Index F), 1⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ i : Index F, i.level.Quot)
  obtain ⟨p, hp, ht⟩ := select e
  choose a ha using ht
  let t := Function.extend p a (fun _ => 1)
  have hta : ∀ n, t (p n) = a n := hp.extend_apply a (fun _ => 1)
  refine ⟨embeddings t, fun i σ => ?_⟩
  have aux (x : Σ i : Index F, i.level.Quot) :
      ∃ v, x.2 ∈ (x.1.incl (embeddings t) v).range := by
    obtain ⟨n, rfl⟩ := he x
    refine ⟨.inr (p n), QuotientGroup.mk (geometricFrobeniusLift (p n)), ?_⟩
    change QuotientGroup.mk (decomp (embeddings t) (.inr (p n)) (geometricFrobeniusLift (p n))) = _
    rw [decomp_frobenius, hta]
    exact ha n
  exact aux ⟨i, σ⟩

end LiftSelection

variable (F)

/-- A choice of lifts of the places admitting an exhaustive admissible tower. -/
def admissibleEmbeddings : PlaceEmbeddings F (AlgebraicClosure F) :=
  (LiftSelection.exists_covering F).choose

theorem admissibleEmbeddings_cover : CoversQuotients (admissibleEmbeddings F) :=
  (LiftSelection.exists_covering F).choose_spec

/-- A diagonal system of fields, places and orders as in (3.8)–(3.9). -/
def admissibleTower : Tower F := (admissibleEmbeddings_cover F).tower

theorem admissibleTower_spec : (admissibleTower F).Admissible (admissibleEmbeddings F) :=
  (admissibleEmbeddings_cover F).admissible_tower

end Langlands.Endoscopy.Rigid.Global
