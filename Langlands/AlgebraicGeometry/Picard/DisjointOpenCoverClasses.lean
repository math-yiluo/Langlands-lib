import Langlands.AlgebraicGeometry.Modules.LineBundleFlatDescentCore
import Langlands.AlgebraicGeometry.Picard.LineBundleIsoClassGroup
import Langlands.AlgebraicGeometry.Modules.PullbackTensorProof
import Langlands.AlgebraicGeometry.LocalDomainIntegralComponents

/-! # Line-bundle classes on disjoint open pieces -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Picard.LineBundle

local notation "Pic" => IsoClasses pullbackTensorComparisonIsIso
local notation "pull" => pullbackHom pullbackTensorComparisonIsIso

variable {X : Scheme.{u}} {ι : Type u}

/-- Isomorphism classes of line bundles are detected on a disjoint open cover. -/
theorem isoClass_eq_of_disjoint_openCover (U : ι → X.Opens) (hU : IsOpenCover U)
    (hdisj : Pairwise fun i j ↦ Disjoint (U i : Set X) (U j : Set X))
    (c d : Pic X) (h : ∀ i, pull (U i).ι c = pull (U i).ι d) :
    c = d := by
  induction c using IsoClasses.ind with
  | h L =>
    induction d using IsoClasses.ind with
    | h M =>
      let 𝒰 := X.openCoverOfIsOpenCover U hU
      let e (i : ι) := (forget (U i).toScheme).mapIso
        (isoClass_eq_iff.mp (h i)).some
      obtain ⟨E, -, -⟩ := openCoverIsoGluing_of_homGluing
        OpenCoverHomGluing.openCoverHomGluing X 𝒰 L.obj M.obj e fun i j ↦ by
          by_cases hij : i = j
          · subst hij
            exact LineBundleFlatDescent.square_comm_of_eq _ _ (fst_eq_snd_of_mono_eq _) _ _ (e i)
          · have : IsEmpty ↥(Limits.pullback (𝒰.f i) (𝒰.f j)) := ⟨fun z ↦ by
              let x := (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) z
              have hix : x ∈ U i := (pullback.fst (𝒰.f i) (𝒰.f j) z).2
              have hjx : x ∈ U j := by
                change (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) z ∈ U j
                rw [pullback.condition]
                exact (pullback.snd (𝒰.f i) (𝒰.f j) z).2
              exact Set.disjoint_left.mp (hdisj hij) hix hjx⟩
            exact LineBundleFlatDescent.hom_ext_of_isEmpty _ _
      exact isoClass_eq_of_iso (ObjectProperty.isoMk _ E)

/-- On a finite disjoint open cover, torsion on each piece gives torsion globally.
The product of local exponents is a common positive exponent. -/
theorem exists_pow_eq_one_of_disjoint_openCover [Finite ι]
    (U : ι → X.Opens) (hU : IsOpenCover U)
    (hdisj : Pairwise fun i j ↦ Disjoint (U i : Set X) (U j : Set X))
    (c : Pic X) (h : ∀ i, ∃ n : ℕ, 0 < n ∧ pull (U i).ι c ^ n = 1) :
    ∃ n : ℕ, 0 < n ∧ c ^ n = 1 := by
  classical
  let := Fintype.ofFinite ι
  choose n hn he using h
  refine ⟨∏ i, n i, Finset.prod_pos (fun i _ ↦ hn i),
    isoClass_eq_of_disjoint_openCover U hU hdisj _ _ ?_⟩
  intro i
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  rw [map_one, map_pow, hk, pow_mul, he i, one_pow]

variable [NoetherianSpace X]

/-- The integral components of a Noetherian scheme with domain stalks give
a disjoint open cover. -/
theorem isOpenCover_integralComponentOpen
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) :
    IsOpenCover (integralComponentOpen X hX) := by
  apply top_le_iff.mp
  intro x _
  exact Opens.mem_iSup.mpr
    ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩,
      mem_irreducibleComponent⟩

theorem pairwiseDisjoint_integralComponentOpen
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) :
    Pairwise fun i j ↦ Disjoint (integralComponentOpen X hX i : Set X)
      (integralComponentOpen X hX j : Set X) :=
  fun _ _ h ↦ irreducibleComponents_disjoint_of_stalk_isDomain hX h

end Langlands.AlgebraicGeometry.Picard.LineBundle
