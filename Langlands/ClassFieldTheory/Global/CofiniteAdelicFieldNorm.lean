import Langlands.ClassFieldTheory.Global.CofiniteQuadraticNorm
import Langlands.Global.AdelicFunctoriality.FiniteAdeleTensorEquiv
import Langlands.Global.FiniteAlgebraAdelicCoordinates
import Langlands.Algebra.ReducedNormRegular

/-! # Cofinite representations of principal units by finite-adelic norms -/

noncomputable section

open NumberField IsDedekindDomain Filter
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
  Langlands.Global.AdelicFunctoriality.FiniteAdeleExtension

namespace Langlands.ClassFieldTheory.Global

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.FiniteAlgebraAdelicCoordinates

universe u

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private theorem eventually_principal_unit (a : Kˣ) :
    ∀ᶠ p : Langlands.Global.FinitePlace K in cofinite, Valued.v (algebraMap K (p.adicCompletion K) (a : K)) = 1 := by
  let z := Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom a
  have h := (finite_setOf_ideleCoordinate_not_mem_localUnits z).eventually_cofinite_notMem
  filter_upwards [h] with p hp
  have hp' : ideleCoordinate p z ∈ localUnits p := by simpa using hp
  rw [mem_localUnits_iff, ideleCoordinate_val] at hp'
  exact hp'

/-- A principal unit is a norm almost everywhere from one finite adele of the
extension field. The lift has integral coordinates at every finite place. -/
theorem exists_cofinite_finiteAdeleNorm (a : Kˣ) :
    ∃ z : FiniteAdeles L, (∀ q : Langlands.Global.FinitePlace L, z q ∈ q.adicCompletionIntegers L) ∧
      ∀ᶠ p : Langlands.Global.FinitePlace K in cofinite,
        finiteAdeleNorm (K := K) z p = algebraMap K (p.adicCompletion K) (a : K) := by
  classical
  let good (p : Langlands.Global.FinitePlace K) := (∀ q : FinitePlacesAbove L p,
    q.1.asIdeal.ramificationIdx (𝓞 K) = 1) ∧
      Valued.v (algebraMap K (p.adicCompletion K) (a : K)) = 1
  have hgood : ∀ᶠ p in cofinite, good p := by
    filter_upwards [eventually_ramificationIdx_eq_one K L, eventually_principal_unit a] with p hp ha
    exact ⟨fun q => hp q.1 q.2, ha⟩
  have lift (p : Langlands.Global.FinitePlace K) : ∃ y : ∀ q : FinitePlacesAbove L p, q.1.adicCompletion L,
      (∀ q, y q ∈ q.1.adicCompletionIntegers L) ∧
      (good p → (∏ q : FinitePlacesAbove L p, FiniteExtension.localNorm p q.1 (y q)) =
        algebraMap K (p.adicCompletion K) (a : K)) := by
    by_cases hp : good p
    · let q := placeAbove L p
      let a' := Units.map (algebraMap K (p.adicCompletion K)).toMonoidHom a
      obtain ⟨b, hb, hnorm⟩ :=
        FiniteExtension.exists_localNorm_eq_of_ramificationIdx_eq_one p q.1 (hp.1 q) a' hp.2
      let y : ∀ s : FinitePlacesAbove L p, s.1.adicCompletion L := Function.update 1 q (b : _)
      refine ⟨y, ?_, fun _ => ?_⟩
      · intro s
        by_cases hs : s = q
        · subst s
          simp only [y, Function.update_self, HeightOneSpectrum.mem_adicCompletionIntegers, hb, le_refl]
        · rw [show y s = 1 by simp only [y, Function.update_of_ne hs, Pi.one_apply]]
          exact (s.1.adicCompletionIntegers L).one_mem
      · rw [Finset.prod_eq_single q]
        · simp only [y, Function.update_self]
          exact hnorm
        · intro s _ hs
          rw [show y s = 1 by simp only [y, Function.update_of_ne hs, Pi.one_apply], map_one]
        · intro h
          exact (h (Finset.mem_univ _)).elim
    · exact ⟨1, fun q => (q.1.adicCompletionIntegers L).one_mem, fun h => (hp h).elim⟩
  choose y hyint hynorm using lift
  let coordinate (q : Langlands.Global.FinitePlace L) := y (q.under (𝓞 K)) ⟨q, liesOver_under q⟩
  have hcoord (q : Langlands.Global.FinitePlace L) : coordinate q ∈ q.adicCompletionIntegers L :=
    hyint _ ⟨q, liesOver_under q⟩
  let z : FiniteAdeles L := ⟨coordinate, Eventually.of_forall hcoord⟩
  refine ⟨z, hcoord, hgood.mono fun p hp => ?_⟩
  change (∏ q : FinitePlacesAbove L p, FiniteExtension.localNorm p q.1 (coordinate q.1)) = _
  rw [← hynorm p hp]
  apply Finset.prod_congr rfl
  rintro ⟨q, hq⟩ _
  have hu : q.under (𝓞 K) = p := finitePlacesAbove_under p ⟨q, hq⟩
  subst p
  rfl

/-- A chosen integral finite adele whose norm agrees with a principal unit almost everywhere. -/
noncomputable def cofiniteFiniteAdeleNormLift (a : Kˣ) : FiniteAdeles L :=
  Classical.choose (exists_cofinite_finiteAdeleNorm a)

theorem cofiniteFiniteAdeleNormLift_spec (a : Kˣ) :
    (∀ q : Langlands.Global.FinitePlace L, cofiniteFiniteAdeleNormLift (L := L) a q ∈
      q.adicCompletionIntegers L) ∧
      ∀ᶠ p : Langlands.Global.FinitePlace K in cofinite,
        finiteAdeleNorm (cofiniteFiniteAdeleNormLift (L := L) a) p =
          algebraMap K (p.adicCompletion K) (a : K) :=
  Classical.choose_spec (exists_cofinite_finiteAdeleNorm a)

/-- The determinant norm on the finite-adelic tensor algebra computes the
finite-adele norm under the canonical comparison. -/
theorem norm_finiteAdeleTensorEquiv_apply (x : FiniteAdeles K ⊗[K] L) (p : Langlands.Global.FinitePlace K) :
    (Algebra.norm (FiniteAdeles K) x) p = finiteAdeleNorm (finiteAdeleTensorEquiv K L x) p := by
  let e := AlgEquiv.ofBijective (finiteTensorMap (L := L) p) ((completedTensorComparison K L).1 p)
  change eval p (Algebra.norm (FiniteAdeles K) x) = _
  rw [← Langlands.CentralSimple.norm_baseChange_naturality (Module.finBasis K L) (eval p) x]
  change Algebra.norm (p.adicCompletion K) (evalTensor p x) = _
  rw [← Algebra.norm_eq_of_algEquiv e, norm_pi]
  change (∏ q : FinitePlacesAbove L p, FiniteExtension.localNorm p q.1 (e (evalTensor p x) q)) =
    ∏ q : FinitePlacesAbove L p, FiniteExtension.localNorm p q.1 (finiteAdeleTensorEquiv K L x q.1)
  apply Finset.prod_congr rfl
  intro q _
  congr 1
  induction x using TensorProduct.inductionOn with
  | tmul a l =>
    change finiteTensorMap (L := L) p (evalTensor p (a ⊗ₜ l)) q =
      finiteAdeleTensorEquiv K L (a ⊗ₜ l) q.1
    rw [evalTensor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, finiteTensorMap_tmul,
      finiteAdeleTensorEquiv_tmul_apply]
    obtain ⟨q, hq⟩ := q
    have hu : q.under (𝓞 K) = p := finitePlacesAbove_under p ⟨q, hq⟩
    subst p
    rfl
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]
    rfl

/-- The finite-adelic tensor algebra of a number field extension represents
principal units by its determinant norm outside a finite set of places. -/
theorem exists_cofinite_adelicTensorNorm (a : Kˣ) :
    ∃ x : FiniteAdeles K ⊗[K] L, ∀ᶠ p : Langlands.Global.FinitePlace K in cofinite,
      (Algebra.norm (FiniteAdeles K) x) p = algebraMap K (p.adicCompletion K) (a : K) := by
  let z := cofiniteFiniteAdeleNormLift (L := L) a
  refine ⟨(finiteAdeleTensorEquiv K L).symm z,
    (cofiniteFiniteAdeleNormLift_spec (L := L) a).2.mono fun p hp => ?_⟩
  rw [norm_finiteAdeleTensorEquiv_apply, AlgEquiv.apply_symm_apply, hp]

end Langlands.ClassFieldTheory.Global
