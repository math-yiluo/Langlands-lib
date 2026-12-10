import Langlands.Covering.CentralCoverTorusIntertwiningSingularities
import Langlands.Covering.KazhdanPatterson.KPCoverBorelRootComparison
import Mathlib.Topology.GDelta.Basic

/-! # Transport of scalar exceptional sets to radical root hyperplanes -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.Covering.CentralCover
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson

private local instance kpLinearScheme_locallyOfFiniteType (K : Type u) [Field K] (r : ℕ) :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

/-- In rational Borel coordinates, the complement of scalar exceptional sets in
the scaled positive diagonal differences is a root hyperplane family complement
for the given presentation. -/
def KPCoverBorelSingularDomainStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (r : ℕ)
    {P M : GroupScheme (Spec (CommRingCat.of K))} {A : CommGroupScheme (Spec (CommRingCat.of K))}
    {p : P ⟶ kpLinearScheme K r} {l : M ⟶ P} {a : A.toGrp ⟶ M}
    (presentation : ParabolicRootPresentation p l a)
    [Mono presentation.data.i.hom.hom.left] [Fintype (relativeWeylGroup presentation.data.i)]
    [Mono (CommGroupScheme.groupHom presentation.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus presentation.data.T.toGrp),
    let F := family K r
    let B := kpBorelIndex K r
    ∀ (s : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ (kpLinearScheme K r).X)
      (eP : F.P B ≅ P) (κ : F.M B ≅ M),
      eP.hom ≫ p ≫ ((kpLinearScheme K r).innerIso s).hom = F.p B →
      κ.hom ≫ l = F.l B ≫ eP.hom →
      ∀ (m : ℂ), m ≠ 0 →
        ∀ (Z₀ : {q : Fin r × Fin r // q.1 < q.2} → Set ℂ),
          (∀ q, IsNowhereDense (Z₀ q)) →
          ∃ (roots : Finset (characterLattice A)) (Z : characterLattice A → Set ℂ),
            (roots : Set (characterLattice A)) ⊆ presentation.unipotentRoots ∧
            (∀ β ∈ roots, presentation.rootFunctional hA hT β ≠ 0 ∧ IsNowhereDense (Z β)) ∧
            (fun ν => parameterRestrict eP.inv (kpBorelParameter K r ν)) ⁻¹'
              rootHyperplaneFamilyComplement presentation hA hT roots Z =
              {ν | ∀ q : {q : Fin r × Fin r // q.1 < q.2},
                m * (ν q.1.1 - ν q.1.2) ∉ closure (Z₀ q)}

theorem kpCoverBorelSingularDomain : KPCoverBorelSingularDomainStatement.{u} := by
  intro K _ _ r P M A p l a presentation _ _ _ hA hT
  dsimp only
  intro s eP κ heP hκ m hm Z₀ hZ₀
  classical
  let Q := {q : Fin r × Fin r // q.1 < q.2}
  choose β hβ d hd hform using fun q : Q =>
    kpCoverBorelRootComparison K r presentation hA hT s eP κ heP hκ q.1.1 q.1.2 q.2
  have hdne (q : Q) : (d q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd q).ne'
  let scale (q : Q) : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ((d q : ℂ) / m) (div_ne_zero (hdne q) hm)
  let excluded (q : Q) := scale q '' closure (Z₀ q)
  let Z (b : characterLattice A) := ⋃ q : {q : Q // β q = b}, excluded q.1
  let roots := Finset.univ.image β
  have hclosed (b : characterLattice A) : IsClosed (Z b) :=
    isClosed_iUnion_of_finite fun q => (scale q.1).isClosedMap _ isClosed_closure
  have hnd (b : characterLattice A) : IsNowhereDense (Z b) :=
    IsNowhereDense.iUnion fun q => (scale q.1).isInducing.isNowhereDense_image (hZ₀ q.1).closure
  have hscale (q : Q) (ν : Fin r → ℂ) :
      scale q (m * (ν q.1.1 - ν q.1.2)) =
        presentation.rootFunctional hA hT (β q)
          (parameterRestrict eP.inv (kpBorelParameter K r ν)) := by
    change (d q : ℂ) / m * (m * _) = _
    rw [hform q ν, ← mul_assoc, div_mul_cancel₀ _ hm]
  refine ⟨roots, Z, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hb
    exact hβ q
  · intro b hb
    refine ⟨?_, hnd b⟩
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hb
    intro hz
    let ν : Fin r → ℂ := Pi.single q.1.1 1
    have hv := hform q ν
    rw [hz, LinearMap.zero_apply] at hv
    exact hdne q (by simpa [ν, Pi.single_apply, ne_of_lt q.2, (ne_of_lt q.2).symm] using hv.symm)
  · ext ν
    change (∀ b ∈ roots, presentation.rootFunctional hA hT b
      (parameterRestrict eP.inv (kpBorelParameter K r ν)) ∉ closure (Z b)) ↔
      ∀ q : Q, m * (ν q.1.1 - ν q.1.2) ∉ closure (Z₀ q)
    constructor
    · intro h q hq
      have hroot : β q ∈ roots := Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
      have hexc : presentation.rootFunctional hA hT (β q)
          (parameterRestrict eP.inv (kpBorelParameter K r ν)) ∈ excluded q :=
        ⟨_, hq, hscale q ν⟩
      exact h (β q) hroot (subset_closure (Set.mem_iUnion.mpr ⟨⟨q, rfl⟩, hexc⟩))
    · intro h b _ hb
      rw [(hclosed b).closure_eq] at hb
      obtain ⟨⟨q, rfl⟩, hexc⟩ := Set.mem_iUnion.mp hb
      rw [← hscale q ν] at hexc
      exact h q ((scale q).injective.mem_set_image.mp hexc)

end Langlands.KazhdanPatterson
