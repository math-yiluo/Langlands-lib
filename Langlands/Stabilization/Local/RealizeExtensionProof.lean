import Langlands.Stabilization.Local.RealizeExtension
import Langlands.Global.Arithmetic.RationalGaloisModel
import Langlands.Global.CompletionPadic
import Mathlib.FieldTheory.Extension

/-! # Realizing a finite local extension by adjoining the roots of a rational polynomial -/

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.CompletionPadic
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension
open Polynomial IntermediateField

namespace Langlands.Stabilization.Local.RealizeExtension

universe u v

/-- If `M = K(y)` with `y` a root of a monic rational polynomial `g`, then `M` embeds
over `K` into every characteristic-zero extension of `K` over which `g` splits. -/
private theorem splits_gives_embedding (K : Type u) [Field K] [CharZero K]
    (M : Type v) [Field M] [CharZero M] [Algebra K M] [FiniteDimensional K M]
    (g : Polynomial ℚ) (y : M) (hg : g.Monic) (hy : aeval y g = 0)
    (htop : K⟮y⟯ = ⊤) (L : Type u) [Field L] [CharZero L] [Algebra K L]
    (hs : (g.map (algebraMap ℚ L)).Splits) : Nonempty (M →ₐ[K] L) := by
  refine IntermediateField.nonempty_algHom_of_adjoin_splits ?_ htop
  rintro z (rfl : z = y)
  refine ⟨Algebra.IsIntegral.isIntegral _, ?_⟩
  have hd : minpoly K z ∣ g.map (algebraMap ℚ K) := by
    apply minpoly.dvd
    rw [← aeval_eq_aeval_map (Subsingleton.elim _ _)]
    exact hy
  have hsplit : ((g.map (algebraMap ℚ K)).map (algebraMap K L)).Splits := by
    rw [Polynomial.map_map, Subsingleton.elim ((algebraMap K L).comp (algebraMap ℚ K))
      (algebraMap ℚ L)]
    exact hs
  exact hsplit.of_dvd ((hg.map _).map _).ne_zero (Polynomial.map_dvd _ hd)

/-- For a finite extension `K` of `ℚ_p` and a finite extension `S` of `K`, there is a
rational polynomial whose splitting over a characteristic-zero extension `L` of `K`
gives a `K`-embedding of `S` into `L`. -/
private theorem local_polynomial (p : ℕ) [Fact p.Prime]
    (K : Type u) [Field K] [CharZero K] [Algebra (Padic p) K] [FiniteDimensional (Padic p) K]
    (S : Type v) [Field S] [Algebra K S] [FiniteDimensional K S] :
    ∃ g : Polynomial ℚ, ∀ (L : Type u) [Field L] [CharZero L] [Algebra K L],
      (g.map (algebraMap ℚ L)).Splits → Nonempty (S →ₐ[K] L) := by
  let : Algebra (Padic p) S :=
    ((algebraMap K S).comp (algebraMap (Padic p) K)).toAlgebra
  have : IsScalarTower (Padic p) K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (Padic p) S := Module.Finite.trans K S
  let M := normalClosure (Padic p) S (AlgebraicClosure S)
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Padic p) M).injective
  have : IsGalois (Padic p) M := ⟨⟩
  let : Algebra K M := ((algebraMap S M).comp (algebraMap K S)).toAlgebra
  have : IsScalarTower K S M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (Padic p) K M :=
    IsScalarTower.of_algebraMap_eq fun x => IsScalarTower.algebraMap_apply (Padic p) S M x
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite (Padic p) K M
  obtain ⟨g, y, hg, -, -, -, hy, htop⟩ :=
    FieldRealization.exists_rational_defining_polynomial p M
  refine ⟨g, ?_⟩
  intro L _ _ _ hs
  have hgen : K⟮y⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top (F := Padic p) htop
  obtain ⟨φ⟩ := splits_gives_embedding K M g y hg hy hgen L hs
  exact ⟨φ.comp (IsScalarTower.toAlgHom K S M)⟩

/-- Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.9,
p. 1249: a finite Galois enlargement of `E` realizing the finite local extension `S`
at every place above `p`. -/
theorem realize : Statement.{u, v} := by
  intro F Ω _ _ _ _ _ v E S _ _ _
  let := (padicField v).algebra
  have := (padicField v).finiteDimensional
  have : CharZero (FiniteCompletion F v) :=
    charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective
  obtain ⟨g, hg⟩ := local_polynomial (residuePrime v) (FiniteCompletion F v) S
  let t := g.map (algebraMap ℚ F)
  let : Finite (t.rootSet Ω) := (t.rootSet_finite Ω).to_subtype
  let A := FiniteGaloisIntermediateField.adjoin F (t.rootSet Ω)
  let E' := E ⊔ A
  let := NumberField.of_module_finite F E'
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  refine ⟨E', le_sup_left, ?_⟩
  have hs : (t.map (algebraMap F E')).Splits := by
    apply IntermediateField.splits_of_splits (L := Ω) (IsAlgClosed.splits _)
    intro x hx
    have hle : A.toIntermediateField ≤ E'.toIntermediateField :=
      (FiniteGaloisIntermediateField.le_iff A E').mp le_sup_right
    exact hle (FiniteGaloisIntermediateField.subset_adjoin F (t.rootSet Ω) hx)
  intro w
  have : CharZero (FiniteCompletion E' w.val) :=
    charZero_of_injective_algebraMap (algebraMap E' (FiniteCompletion E' w.val)).injective
  apply hg
  have h := hs.map (algebraMap E' (FiniteCompletion E' w.val))
  unfold t at h
  rw [Polynomial.map_map, Polynomial.map_map,
    Subsingleton.elim (RingHom.comp _ (algebraMap ℚ F)) (algebraMap ℚ (FiniteCompletion E' w.val))] at h
  exact h

end Langlands.Stabilization.Local.RealizeExtension
