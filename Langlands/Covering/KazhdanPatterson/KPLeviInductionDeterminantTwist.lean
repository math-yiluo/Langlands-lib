import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductTwist
import Langlands.Covering.KazhdanPatterson.ParabolicInductionTwist
import Langlands.Representation.Aubert.General.CharacterTwistEquivalences

/-! # Determinant-power twists and induction between covered standard Levi subgroups -/

noncomputable section

namespace Langlands.Aubert.General

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]

/-- Levi-in-Levi normalized induction has irreducible value on the twist by the restriction of
a smooth ambient character trivial on the radical exactly when it has irreducible value on the
untwisted representation. -/
theorem leviNormalizedInduction_isIrreducible_characterTwist_iff
    {M Q L N : Subgroup G} (hM : IsClosed (M : Set G)) (hLM : L ≤ M)
    (h : IsSemidirectDecomposition (Q.subgroupOf M) (L.subgroupOf M) (N.subgroupOf M))
    (hN : IsClosed (N : Set G)) (χ : Induction.SmoothCharacter ℂ G)
    (hχN : ∀ x ∈ N, χ.toMonoidHom x = 1) (A : SmoothRep.{0, uG, uV} ℂ L) :
    ((leviNormalizedInductionFunctor hM hLM h hN).obj
        (A.twist (subgroupSmoothCharacter χ L).toMonoidHom
          (subgroupSmoothCharacter χ L).isOpen_ker)).IsIrreducible ↔
      ((leviNormalizedInductionFunctor hM hLM h hN).obj A).IsIrreducible := by
  let := hM.locallyCompactSpace
  let e := subgroupOfContinuousEquiv hLM
  let χM := subgroupSmoothCharacter χ M
  have hχU : N.subgroupOf M ≤ χM.toMonoidHom.ker := fun u hu =>
    MonoidHom.mem_ker.mpr (hχN u.val hu)
  let hNM : IsClosed ((N.subgroupOf M : Subgroup M) : Set M) :=
    hN.preimage continuous_subtype_val
  let B := SmoothRep.pullback e A
  have hrep : (SmoothRep.pullback e (A.twist (subgroupSmoothCharacter χ L).toMonoidHom
        (subgroupSmoothCharacter χ L).isOpen_ker)).representation =
      (B.twist (subgroupSmoothCharacter χM (L.subgroupOf M)).toMonoidHom
        (subgroupSmoothCharacter χM (L.subgroupOf M)).isOpen_ker).representation := by
    ext x v
    rfl
  let J := (normalizedInductionFunctor h hNM).mapIso
    (SmoothRep.mkIso (equivOfRepresentationEq hrep))
  have key := normalizedInduction_isIrreducible_characterTwist_iff h hNM χM hχU B
  exact ⟨fun hA => key.mp (SmoothRep.isIrreducible_of_iso J hA),
    fun hA => SmoothRep.isIrreducible_of_iso J.symm (key.mpr hA)⟩

end Langlands.Aubert.General

namespace Langlands.KazhdanPatterson

open Aubert.General (subgroupSmoothCharacter)
open GeneralLinear (BlockShape determinant)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- A homomorphism on the cover that is trivial on the determinant-power preimage is trivial on
every lifted standard unipotent radical, whose elements have determinant one downstairs. -/
theorem eq_one_of_mem_kpStandardUnipotent {Γ : Type*} [Group Γ] (χ : σ.Extension →* Γ)
    (hχ : ∀ x ∈ determinantPowerPreimage σ n, χ x = 1) (I : Finset (Fin (r - 1)))
    {x : σ.Extension} (hx : x ∈ kpStandardUnipotent σ D hn I) : χ x = 1 := by
  apply hχ
  change determinant (projection σ x) ∈ (powMonoidHom (α := Fˣ) n).range
  rw [det_projection_eq_one_of_mem_kpRadical σ D hn (kpRootShape r I) hx]
  exact Subgroup.one_mem _

/-- Normalized induction from `M̃_I` to `M̃_K` has irreducible value on the twist by the
restriction of a smooth ambient character trivial on the lifted radical `Ũ_I` exactly when it has
irreducible value on the untwisted representation. -/
theorem kpLeviInduction_isIrreducible_characterTwist_iff {I K : Finset (Fin (r - 1))}
    (hIK : I ⊆ K) (χ : letI := D.topology; Induction.SmoothCharacter ℂ σ.Extension)
    (hχU : letI := D.topology; ∀ x ∈ kpStandardUnipotent σ D hn I, χ.toMonoidHom x = 1)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) :
    letI := D.topology
    ((kpLeviInduction.{u, u} σ D hn hIK).obj
        (A.twist (subgroupSmoothCharacter χ (kpStandardLevi σ I)).toMonoidHom
          (subgroupSmoothCharacter χ (kpStandardLevi σ I)).isOpen_ker)).IsIrreducible ↔
      ((kpLeviInduction.{u, u} σ D hn hIK).obj A).IsIrreducible := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact Aubert.General.leviNormalizedInduction_isIrreducible_characterTwist_iff
    (kpStandardLevi_isClosed σ D hn K) (kpStandardLevi_mono σ hIK)
    (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK)
    (kpStandardUnipotent_isClosed σ D hn I) χ hχU A

/-- Read on `M̃_I` through `kpShapeLeviEquiv`, the genuine determinant-power twist of `τ` by a
smooth ambient character `χ` is the twist of the transported representation by the restriction
of `χ` to `M̃_I`. The two representations have the same carrier and the same action. -/
def kpShapeLeviDeterminantPowerTwistIso
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {I : Finset (Fin (r - 1))} {B : BlockShape r} (hB : kpRootShape r I = B)
    (χ : letI := D.topology; Induction.SmoothCharacter ℂ σ.Extension)
    (hχ : letI := D.topology; ∀ x ∈ determinantPowerPreimage σ n, χ.toMonoidHom x = 1)
    (τ : letI := D.topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B σ) ε) :
    letI := D.topology
    SmoothRep.pullback (kpShapeLeviEquiv σ D I hB)
        ((coveredLeviDeterminantPowerTwist B n σ D ε χ hχ).obj τ).obj ≅
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I hB) τ.obj).twist
        (subgroupSmoothCharacter χ (kpStandardLevi σ I)).toMonoidHom
        (subgroupSmoothCharacter χ (kpStandardLevi σ I)).isOpen_ker :=
  letI : TopologicalSpace σ.Extension := D.topology
  SmoothRep.mkIso (equivOfRepresentationEq (by
    subst hB
    ext x v
    rfl))

/-- Normalized induction from the covered standard Levi `M̃_I` to `M̃_K` has irreducible value
on the twist of a genuine Levi representation by a smooth ambient character trivial on the
determinant-power preimage exactly when it has irreducible value on the representation itself. -/
theorem kpLeviInduction_isIrreducible_determinantPowerTwist_iff
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K) {B : BlockShape r} (hB : kpRootShape r I = B)
    (χ : letI := D.topology; Induction.SmoothCharacter ℂ σ.Extension)
    (hχ : letI := D.topology; ∀ x ∈ determinantPowerPreimage σ n, χ.toMonoidHom x = 1)
    (τ : letI := D.topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B σ) ε) :
    letI := D.topology
    ((kpLeviInduction.{u, u} σ D hn hIK).obj (SmoothRep.pullback (kpShapeLeviEquiv σ D I hB)
        ((coveredLeviDeterminantPowerTwist B n σ D ε χ hχ).obj τ).obj)).IsIrreducible ↔
      ((kpLeviInduction.{u, u} σ D hn hIK).obj
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I hB) τ.obj)).IsIrreducible := by
  let : TopologicalSpace σ.Extension := D.topology
  let J := (kpLeviInduction.{u, u} σ D hn hIK).mapIso
    (kpShapeLeviDeterminantPowerTwistIso σ D ε hB χ hχ τ)
  have key := kpLeviInduction_isIrreducible_characterTwist_iff σ D hn hIK χ
    (fun x hx => eq_one_of_mem_kpStandardUnipotent σ D hn χ.toMonoidHom hχ I hx)
    (SmoothRep.pullback (kpShapeLeviEquiv σ D I hB) τ.obj)
  exact ⟨fun hA => key.mp (SmoothRep.isIrreducible_of_iso J hA),
    fun hA => SmoothRep.isIrreducible_of_iso J.symm (key.mpr hA)⟩

end Langlands.KazhdanPatterson
