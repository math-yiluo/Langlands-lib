import Mathlib.AlgebraicGeometry.Morphisms.Proper
import WeilConjectures.AlgebraicGeometry.ConstructibleModuleFinitePushforwardEmbedding
import WeilConjectures.AlgebraicGeometry.ConstructibleEtaleModuleSheafComparison
import WeilConjectures.ConstructibleSheaf.KernelCokernel
import WeilConjectures.ConstructibleSheaf.Monoidal
import WeilConjectures.ConstructibleSheaf.NormalOpenLowerStar
import WeilConjectures.AlgebraicGeometry.Sites.CohomologyClopen
import WeilConjectures.SixFunctors.Etale.ForgetModuleCohomology
import WeilConjectures.AlgebraicGeometry.Sites.ConstantModuleSheafForget
import WeilConjectures.AlgebraicGeometry.Sites.Kummer

/-!
# Finiteness of étale cohomology of constructible sheaves by dévissage

Let `k` be a field and suppose that every scheme proper over `k` has finite étale cohomology
groups with coefficients in every constant sheaf with finite value. This module deduces that
every scheme `X` proper over `k` has finite étale cohomology groups with coefficients in the
underlying abelian sheaf of any constructible sheaf of modules over a finite ring. The argument
embeds a constructible sheaf into a finite sum of direct images of constant sheaves with finite
values along finite morphisms (Stacks Project, Étale Cohomology, Lemma 09Z7 (3), available as
`AlgebraicGeometry.Etale.finite_pushforward_embedding_of_isConstructibleEtaleModuleSheaf` in the
weil-conjectures package), and inducts on the cohomological degree along the resulting short
exact sequences.

It also reduces finite constant coefficients to the constant sheaves `ℤ/ℓ`, `ℓ` prime.

All abelian sheaves here are valued in `AddCommGrpCat.{u + 1}` on the small étale site of a
scheme `X : Scheme.{u}`, and `Sheaf.H F q` is Mathlib's sheaf cohomology, as in the
weil-conjectures package.

## Main statements

- `Langlands.Cohomology.finite_H_constantSheaf_of_finite_H_constantZMod`: finiteness for all
  constant sheaves with finite value from finiteness for the constant sheaves `ℤ/ℓ`.
- `Langlands.Cohomology.exists_shortExact_biproduct_lowerStar_constantSheaf`: a constructible
  sheaf `C` sits in a short exact sequence `0 → C → B → Q → 0` with `Q` constructible and `B` a
  finite sum of direct images of finite constant sheaves along finite morphisms.
- `Langlands.Cohomology.finite_H_sheafForget₂_of_isConstructibleSheaf`: finiteness for
  constructible sheaves on proper schemes, from finiteness for finite constant sheaves.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry.Etale

universe u

set_option autoImplicit false

namespace Langlands.Cohomology

/-- In an exact sequence `A → B → C` of abelian groups with `A` and `C` finite, `B` is
finite. -/
theorem finite_of_functionExact {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (f : A →+ B) (g : B →+ C) (h : Function.Exact f g) [Finite A]
    [Finite C] : Finite B := by
  classical
  let s : C → B := fun c ↦ if hc : ∃ b, g b = c then hc.choose else 0
  have hs (b : B) : g (s (g b)) = g b := by
    have hc : ∃ b', g b' = g b := ⟨b, rfl⟩
    simp only [s, hc, ↓reduceDIte]
    exact hc.choose_spec
  have ht (b : B) : ∃ a, f a = b - s (g b) :=
    (h _).1 (by rw [map_sub, hs, sub_self])
  refine Finite.of_injective (fun b ↦ (g b, (ht b).choose)) ?_
  intro b b' hbb
  simp only [Prod.mk.injEq] at hbb
  have key : b - s (g b) = b' - s (g b') := by
    rw [← (ht b).choose_spec, ← (ht b').choose_spec, hbb.2]
  rw [hbb.1] at key
  exact sub_left_injective key

section Etale

variable {X : Scheme.{u}}

/-- Finiteness of étale cohomology is invariant under isomorphism of abelian sheaves. -/
theorem finite_H_of_iso {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (e : F ≅ G)
    (n : ℕ) (h : Finite (Sheaf.H F n)) : Finite (Sheaf.H G n) :=
  Finite.of_surjective (Sheaf.H.map e.hom n) fun x ↦
    ⟨Sheaf.H.map e.inv n x, by
      rw [← Sheaf.H.map_comp_apply, e.inv_hom_id, Sheaf.H.map_id_apply]⟩

variable {Λ : Type (u + 1)} [CommRing Λ]

/-- The cohomology of the underlying abelian sheaf of a finite direct sum of sheaves of
modules is finite if that of every summand is. -/
theorem finite_H_sheafForget₂_biproduct {n : ℕ}
    (G : Fin n → Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (q : ℕ)
    (h : ∀ i, Finite (Sheaf.H ((Etale.sheafForget₂ Λ X).obj (G i)) q)) :
    Finite (Sheaf.H ((Etale.sheafForget₂ Λ X).obj (⨁ G)) q) :=
  @Finite.of_injective _ _ (@Pi.finite _ _ _ h) _ (Abelian.Ext.addEquivBiproduct _
    (isBilimitOfPreserves (Etale.sheafForget₂ Λ X) (biproduct.isBilimit G)) q).injective

/-- The cohomology of the underlying abelian sheaf of the direct image of a constant sheaf of
modules along a finite morphism `g : Y ⟶ X` is that of the constant abelian sheaf on `Y`. -/
theorem finite_H_sheafForget₂_lowerStar_constantSheaf {Y : Scheme.{u}} (g : Y ⟶ X)
    [IsFinite g] (M : ModuleCat.{u + 1} Λ) (n : ℕ)
    (hM : Finite (Sheaf.H ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj M)) n)) :
    Finite (Sheaf.H ((Etale.sheafForget₂ Λ X).obj ((g)_*[ModuleCat.{u + 1} Λ].obj
      ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj M))) n) := by
  have : Finite (Sheaf.H ((Etale.sheafForget₂ Λ Y).obj
      ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj M)) n) :=
    finite_H_of_iso ((Scheme.constantModuleSheafForgetIso Y Λ).app M).symm n hM
  have h := @Finite.of_injective _ _ this _ (Etale.bijective_edgeMap_of_isFinite g
    ((Etale.sheafForget₂ Λ Y).obj
      ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj M)) n).injective
  exact h

/-- **From `ℤ/ℓ` to all finite coefficient groups.** If the étale cohomology groups of a scheme
`X` with coefficients in the constant sheaves `ℤ/ℓ`, `ℓ` prime, are finite, then so are those
with coefficients in the constant sheaf with value any finite abelian group `A`: by induction
on the order of `A`, choosing by Cauchy's theorem a subgroup of prime order `ℓ` of `A` and using
the long exact cohomology sequence of `0 → ℤ/ℓ → A → A/(ℤ/ℓ) → 0`. -/
theorem finite_H_constantSheaf_of_finite_H_constantZMod
    (h : ∀ ℓ : ℕ, ℓ.Prime → ∀ q : ℕ, Finite (Sheaf.H (X.constantZMod ℓ) q)) (q : ℕ) :
    ∀ (A : AddCommGrpCat.{u + 1}), Finite A →
      Finite (Sheaf.H ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) q) := by
  intro A hA
  induction hn : Nat.card A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  by_cases h1 : n = 1
  · subst h1
    have : Subsingleton A := (Nat.card_eq_one_iff_unique.1 hn).1
    have hz : IsZero ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) :=
      Functor.map_isZero _ (AddCommGrpCat.isZero_of_subsingleton A)
    have := Sheaf.subsingleton_H_of_isZero hz q
    exact Finite.of_subsingleton
  · obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd h1
    have : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' (G := A) ℓ (hn ▸ hdvd)
    let Z : AddSubgroup A := AddSubgroup.zmultiples a
    have hZ : Nat.card Z = ℓ := by rw [Nat.card_zmultiples, ha]
    let e : ZMod ℓ ≃+ Z :=
      (ZMod.ringEquivCongr hZ).toAddEquiv.symm.trans (zmodAddCyclicAddEquiv inferInstance)
    let S : ShortComplex AddCommGrpCat.{u + 1} :=
      ShortComplex.mk (AddCommGrpCat.ofHom Z.subtype)
        (AddCommGrpCat.ofHom (QuotientAddGroup.mk' Z)) (by
          ext x
          simp [Z])
    have hS : S.ShortExact := by
      refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
      · rw [ShortComplex.ab_exact_iff_function_exact]
        intro y
        simp [S, QuotientAddGroup.eq_zero_iff]
      · exact (AddCommGrpCat.mono_iff_injective _).2 Subtype.val_injective
      · exact (AddCommGrpCat.epi_iff_surjective _).2 (QuotientAddGroup.mk'_surjective Z)
    have hS' := hS.map_of_exact (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    have h₁ : Finite (Sheaf.H (S.map (constantSheaf X.smallEtaleTopology
        AddCommGrpCat.{u + 1})).X₁ q) :=
      finite_H_of_iso ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).mapIso
        (AddEquiv.ulift.trans e).toAddCommGrpIso) q (h ℓ hℓ q)
    have hcard : Nat.card (A ⧸ Z) < n := by
      have hpos : 0 < Nat.card A := Nat.card_pos
      have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Z
      rw [hZ] at this
      have h2 := hℓ.two_le
      rw [← hn]
      nlinarith
    have h₃ : Finite (Sheaf.H (S.map (constantSheaf X.smallEtaleTopology
        AddCommGrpCat.{u + 1})).X₃ q) :=
      ih _ hcard (AddCommGrpCat.of (A ⧸ Z)) inferInstance rfl
    exact @finite_of_functionExact _ _ _ _ _ _ _ _ (Sheaf.H.exact_map_map hS' q) h₁ h₃

/-- On a scheme `X` proper over a field `k` for which constant sheaves with finite values have
finite étale cohomology on all schemes proper over `k`, a finite direct sum of direct images
of constant sheaves of modules with finite values along finite morphisms has finite
cohomology. -/
theorem finite_H_sheafForget₂_biproduct_lowerStar_constantSheaf {k : Type u} [Field k]
    (hconst : ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)), IsProper g →
      ∀ (A : AddCommGrpCat.{u + 1}), Finite A → ∀ q : ℕ,
        Finite (Sheaf.H ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) q))
    (f : X ⟶ Spec (.of k)) [IsProper f] {n : ℕ} (Y : Fin n → Scheme.{u})
    (g : ∀ i : Fin n, Y i ⟶ X) [∀ i, IsFinite (g i)] (M : Fin n → ModuleCat.{u + 1} Λ)
    [∀ i, Finite (M i)] (q : ℕ) :
    Finite (Sheaf.H ((Etale.sheafForget₂ Λ X).obj (⨁ fun i : Fin n ↦
      (g i)_*[ModuleCat.{u + 1} Λ].obj
        ((constantSheaf (Y i).smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj (M i)))) q) :=
  finite_H_sheafForget₂_biproduct _ q fun i ↦
    finite_H_sheafForget₂_lowerStar_constantSheaf (g i) (M i) q
      (hconst (Y i) (g i ≫ f) inferInstance _ (inferInstanceAs (Finite (M i))) q)

/-- **Dévissage of a constructible sheaf.** On a quasi-compact quasi-separated scheme `X` of
finite type over a field `k`, a constructible sheaf `C` of modules over a finite ring `Λ` sits
in a short exact sequence `0 → C → B → Q → 0` with `Q` constructible and `B` a finite direct sum
of direct images of constant sheaves with finite values along finite morphisms. -/
theorem exists_shortExact_biproduct_lowerStar_constantSheaf {k : Type u} [Field k]
    (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
    (C : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) [Scheme.IsConstructibleSheaf C] :
    ∃ (n : ℕ) (Y : Fin n → Scheme.{u}) (g : ∀ i : Fin n, Y i ⟶ X), (∀ i, IsFinite (g i)) ∧
      ∃ (M : Fin n → ModuleCat.{u + 1} Λ), (∀ i, Finite (M i)) ∧
      ∃ (Q : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
        (ι : C ⟶ ⨁ fun i : Fin n ↦ (g i)_*[ModuleCat.{u + 1} Λ].obj
          ((constantSheaf (Y i).smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj (M i)))
        (π : (⨁ fun i : Fin n ↦ (g i)_*[ModuleCat.{u + 1} Λ].obj
          ((constantSheaf (Y i).smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj (M i))) ⟶ Q)
        (w : ι ≫ π = 0), (ShortComplex.mk ι π w).ShortExact ∧ Scheme.IsConstructibleSheaf Q := by
  obtain ⟨n, Y, g, hg, -, M, hM, φ, hφ⟩ :=
    Etale.finite_pushforward_embedding_of_isConstructibleEtaleModuleSheaf Λ C
      ((Scheme.isConstructibleEtaleModuleSheaf_iff_isConstructibleSheaf C).2 inferInstance)
  have : ∀ i, IsFinite (g i) := hg
  have : ∀ i, Finite (M i) := hM
  have : ∀ i, Scheme.IsConstructibleSheaf ((g i)_*[ModuleCat.{u + 1} Λ].obj
      ((constantSheaf (Y i).smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj (M i))) := fun i ↦
    Etale.isConstructibleSheaf_lowerStar_constantSheaf_of_isFinite f (g i) (M i)
  have := Scheme.IsConstructibleSheaf.biproduct fun i : Fin n ↦
    (g i)_*[ModuleCat.{u + 1} Λ].obj
      ((constantSheaf (Y i).smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj (M i))
  refine ⟨n, Y, g, hg, M, hM, cokernel φ, φ, cokernel.π φ, cokernel.condition φ, ?_,
    Scheme.IsConstructibleSheaf.cokernel φ⟩
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel φ) hφ inferInstance

/-- **Finiteness of étale cohomology of constructible sheaves, by dévissage to constant
sheaves.** Let `k` be a field. Suppose that for every scheme `Y` proper over `k` and every
finite abelian group `A`, the étale cohomology groups of `Y` with coefficients in the constant
sheaf `A` are finite. Then for every scheme `X` proper over `k`, every finite commutative ring
`Λ` and every constructible sheaf `C` of `Λ`-modules on `X`, the étale cohomology groups of
the underlying abelian sheaf of `C` are finite. -/
theorem finite_H_sheafForget₂_of_isConstructibleSheaf {k : Type u} [Field k]
    (hconst : ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)), IsProper g →
      ∀ (A : AddCommGrpCat.{u + 1}), Finite A → ∀ q : ℕ,
        Finite (Sheaf.H ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) q))
    (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProper f] (q : ℕ) (C : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    [Scheme.IsConstructibleSheaf C] :
    Finite (Sheaf.H ((Etale.sheafForget₂ Λ X).obj C) q) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  induction q generalizing C with
  | zero =>
    obtain ⟨n, Y, g, hg, M, hM, Q, ι, π, w, hS, hQ⟩ :=
      exists_shortExact_biproduct_lowerStar_constantSheaf Λ f C
    have hB := finite_H_sheafForget₂_biproduct_lowerStar_constantSheaf hconst f Y g M 0
    have hS' := hS.map_of_exact (Etale.sheafForget₂ Λ X)
    have : Mono ((Etale.sheafForget₂ Λ X).map ι) := hS'.mono_f
    refine @Finite.of_injective _ _ hB (Sheaf.H.map ((Etale.sheafForget₂ Λ X).map ι) 0) ?_
    intro x y hxy
    apply Abelian.Ext.addEquiv₀.injective
    have h := congrArg Abelian.Ext.addEquiv₀ hxy
    rw [Sheaf.H.addEquiv₀_map, Sheaf.H.addEquiv₀_map] at h
    exact (cancel_mono _).1 h
  | succ q ih =>
    obtain ⟨n, Y, g, hg, M, hM, Q, ι, π, w, hS, hQ⟩ :=
      exists_shortExact_biproduct_lowerStar_constantSheaf Λ f C
    have hB := finite_H_sheafForget₂_biproduct_lowerStar_constantSheaf hconst f Y g M (q + 1)
    have hS' := hS.map_of_exact (Etale.sheafForget₂ Λ X)
    have hQq := ih Q
    exact @finite_of_functionExact _ _ _ _ _ _ _ _ (Sheaf.H.exact_δSucc_map hS' q) hQq hB

end Etale

end Langlands.Cohomology
