import Langlands.Covering.KazhdanPatterson.KPBorelJacquetCriterion
import Langlands.Covering.KazhdanPatterson.KPPrincipalBorelJacquetProof
import Langlands.Covering.KazhdanPatterson.KPPrincipalBorelAdjunctionProof

/-!
# Functionals on a genuine principal series that factor through the Jacquet module

Let `V(R)` be a genuine principal series of a Kazhdan–Patterson cover of `GL_r` over a
nonarchimedean local field, and `I : V(R) → V(R')` a nonzero intertwiner to a principal series
whose central character is the `w₀`-twist of that of `R`. This module proves that a linear
functional `Λ` on `V(R)` which is invariant under the unipotent radical of the covered Borel
subgroup, and on which a set `Z` of central torus elements acts through the `w₀`-twisted central
character (with the normalization of the Jacquet module), vanishes on `ker I`, provided the Weyl
twists of the central character of `R` are pairwise distinct on `Z`
(`kpPrincipalSeries_functional_eq_zero_of_mem_ker`).

The functional factors through the normalized Borel Jacquet module `J(V(R))`. By
Kazhdan–Patterson, Proposition I.2.1 (`kpBorelJacquet_splitting`) the image of `ker I` in
`J(V(R))` is the sum of its intersections with the central-character spaces of the Weyl twists.
The functional vanishes on the space of a twist other than the `w₀`-twist, since the two
characters differ on `Z`; and by Lemma I.2.7 (`kpBorelJacquet_le_and_ker_inf_eq_bot`) the image of
`ker I` meets the space of the `w₀`-twist trivially.
-/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open ClosedSemidirect (trivialRadicalCharacter)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A character of the centre of the covered torus whose Weyl twists are pairwise distinct on a
set `Z` is regular. -/
theorem isKPRegular_of_separates
    (ω : Subgroup.center (leviPreimage (BlockShape.singletons r) σ) →* ℂˣ)
    (Z : Set (Subgroup.center (leviPreimage (BlockShape.singletons r) σ)))
    (hZ : ∀ (w w' : Equiv.Perm (Fin r)) (g g' : σ.Extension)
      (hg : projection σ g = permutation r F w) (hg' : projection σ g' = permutation r F w'),
      w ≠ w' → ∃ z ∈ Z, kpWeylTwist σ hg ω z ≠ kpWeylTwist σ hg' ω z) :
    IsKPRegular σ ω := by
  intro w g hg hw heq
  have h1 : projection σ 1 = permutation r F 1 := by rw [map_one, map_one]
  obtain ⟨z, -, hz⟩ := hZ w 1 g 1 hg h1 hw
  rw [kpWeylTwist_one σ h1, heq] at hz
  exact hz rfl

variable (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- **Functionals through the Jacquet module kill the kernel of the long intertwiner.** Let
`I : V(R) → V(R')` be a nonzero intertwiner whose target has central character the `w₀`-twist of
that of `R`, and let the Weyl twists of the central character of `R` be pairwise distinct on a
set `Z` of central elements of the covered torus. Let `Λ` be a linear functional on `V(R)`,
invariant under the unipotent radical of the covered Borel subgroup, such that
`δ^{-1/2}(z) Λ(π(z) x) = ʷ⁰ω(z) Λ(x)` for `z ∈ Z`. Then `Λ` vanishes on `ker I`. -/
theorem kpPrincipalSeries_functional_eq_zero_of_mem_ker
    (R R' : KPPrincipalSeriesCharacter σ D ε)
    (Z : Set (Subgroup.center (leviPreimage (BlockShape.singletons r) σ)))
    (hZ : ∀ (w w' : Equiv.Perm (Fin r)) (g g' : σ.Extension)
      (hg : projection σ g = permutation r F w) (hg' : projection σ g' = permutation r F w'),
      w ≠ w' → ∃ z ∈ Z,
        kpWeylTwist σ hg R.centralCharacter z ≠ kpWeylTwist σ hg' R.centralCharacter z)
    {w₀ : Equiv.Perm (Fin r)} {g₀ : σ.Extension} (hg₀ : projection σ g₀ = permutation r F w₀)
    (hR' : R'.centralCharacter = kpWeylTwist σ hg₀ R.centralCharacter)
    (I : KPPrincipalSeriesIntertwiner hn R R') (hI : I ≠ 0)
    (Λ : (letI := D.topology; (R.principalSeries hn).obj) →ₗ[ℂ] ℂ)
    (hU : letI := D.topology
      ∀ (u : (kpParabolicTriple σ D hn (BlockShape.singletons r)).U) x,
        Λ ((R.principalSeries hn).obj.representation u x) = Λ x)
    (hZΛ : letI := D.topology
      letI : LocallyCompactSpace (GeneralLinear r F) :=
        LocalFieldTopology.generalLinear_locallyCompactSpace F r
      letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
      ∀ z ∈ Z, ∀ x,
        ((kpParabolicTriple σ D hn (BlockShape.singletons r)).inverseHalfModulus
            (z : leviPreimage (BlockShape.singletons r) σ) : ℂ) *
          Λ ((R.principalSeries hn).obj.representation
            ((z : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) x) =
        (kpWeylTwist σ hg₀ R.centralCharacter z : ℂ) * Λ x)
    {x : letI := D.topology; (R.principalSeries hn).obj} (hx : I x = 0) : Λ x = 0 := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let T := kpParabolicTriple σ D hn (BlockShape.singletons r)
  let χ := trivialRadicalCharacter T
  let V := (R.principalSeries hn).obj
  have hreg : IsKPRegular σ R.centralCharacter :=
    isKPRegular_of_separates σ R.centralCharacter Z hZ
  choose g hg using fun w => projection_surjective σ (permutation r F w)
  obtain ⟨hS, _⟩ := kpBorelJacquet_splitting σ D hn ε kpPrincipalBorelJacquet R hreg g hg
  have hR'' : R'.centralCharacter = kpWeylTwist σ (hg w₀) R.centralCharacter :=
    hR'.trans (kpWeylTwist_eq σ hg₀ (hg w₀) R.centralCharacter)
  obtain ⟨v, hv⟩ : ∃ v, I v ≠ 0 := by
    by_contra h
    push Not at h
    exact hI (Representation.IntertwiningMap.ext (LinearMap.ext h))
  have key := (kpBorelJacquet_le_and_ker_inf_eq_bot σ D hn ε kpPrincipalBorelJacquet
    kpPrincipalBorelAdjunction R R' hreg g hg w₀ hR'' I ⊤ (v := v) trivial hv).2
  let f' : V ⟶ (R'.principalSeries hn).obj := SmoothRep.ofHom I
  let Λ' : (χ.normalizedLocalizationFunctor.obj V) →ₗ[ℂ] ℂ :=
    Jacquet.Localization.lift V.representation T.U χ.theta Λ (fun u y => by
      rw [hU u y]
      change Λ y = (1 : ℂ) • Λ y
      rw [one_smul])
  let S := χ.localizedSubrep V (SmoothRep.hom f').ker
  have hSk : S ≤ (SmoothRep.hom (χ.normalizedLocalizationFunctor.map f')).ker :=
    χ.localizedSubrep_ker_le f'
  have hmem : Jacquet.Localization.mk V.representation T.U χ.theta x ∈ S :=
    χ.mk_mem_localizedSubrep V (S := (SmoothRep.hom f').ker) hx
  rw [hS S] at hmem
  have hle : (⨆ w, S ⊓ centralCharacterSpace
      (χ.normalizedLocalizationFunctor.obj V).representation
        (kpWeylTwist σ (hg w) R.centralCharacter) 1).toSubmodule ≤ LinearMap.ker Λ' := by
    rw [Subrepresentation.toSubmodule_iSup]
    refine iSup_le fun w => ?_
    intro ξ hξ
    obtain ⟨hξS, hξC⟩ := hξ
    by_cases hw : w = w₀
    · subst hw
      have h0 : ξ ∈ (SmoothRep.hom (χ.normalizedLocalizationFunctor.map f')).ker ⊓
          centralCharacterSpace (χ.normalizedLocalizationFunctor.obj V).representation
            (kpWeylTwist σ (hg w) R.centralCharacter) 1 := ⟨hSk hξS, hξC⟩
      rw [key] at h0
      have hξ0 : ξ = 0 := h0
      change Λ' ξ = 0
      rw [hξ0, map_zero]
    · obtain ⟨z, hzZ, hz⟩ := hZ w w₀ (g w) g₀ (hg w) hg₀ hw
      obtain ⟨y, rfl⟩ := Jacquet.Localization.mk_surjective V.representation T.U χ.theta ξ
      have hC := (mem_centralCharacterSpace_one _ _ _).mp hξC z
      have h1 := (χ.normalizedLocalizationFunctor_obj_apply V
        (z : leviPreimage (BlockShape.singletons r) σ) y).symm.trans hC
      have hC' := (Λ'.map_smul _ _).symm.trans ((congrArg Λ' h1).trans (Λ'.map_smul _ _))
      change (T.inverseHalfModulus (z : leviPreimage (BlockShape.singletons r) σ) : ℂ) *
          Λ (V.representation ((z : leviPreimage (BlockShape.singletons r) σ) : σ.Extension) y) =
        (kpWeylTwist σ (hg w) R.centralCharacter z : ℂ) * Λ y at hC'
      rw [hZΛ z hzZ y] at hC'
      have hne : (kpWeylTwist σ hg₀ R.centralCharacter z : ℂ) ≠
          (kpWeylTwist σ (hg w) R.centralCharacter z : ℂ) :=
        fun h => hz (Units.ext h).symm
      have hzero : ((kpWeylTwist σ hg₀ R.centralCharacter z : ℂ) -
          (kpWeylTwist σ (hg w) R.centralCharacter z : ℂ)) * Λ y = 0 := by
        rw [sub_mul, hC', sub_self]
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
  have h : Λ' (Jacquet.Localization.mk V.representation T.U χ.theta x) = 0 := hle hmem
  exact h

end Langlands.KazhdanPatterson
