import Langlands.Representation.Aubert.General.ParabolicSupportFiltration
import Langlands.Representation.Aubert.General.CorrectedOrbitVanishing
import Langlands.Representation.Aubert.General.StandardLeviJacquetFiniteLength

/-!
# Vanishing grades of the parabolic support filtration

For semidirect decompositions `P = M ⋉ U` and `Q = L ⋉ V` of closed subgroups of a
nonarchimedean, locally compact, Hausdorff, σ-compact group with `P \ G` compact, a grade of
the support filtration of `r_Q ∘ i_P` attached to an orbit representative `w` vanishes when a
subgroup `N ≤ M` that is a limit of compact subgroups is carried into `V` by conjugation with
`w` and the inducing representation has zero `N`-coinvariants.
-/

noncomputable section

open CategoryTheory

namespace Langlands.Aubert.General

universe u uV

section OrbitPiece

variable {A : Type u} [Group A] [TopologicalSpace A] [LocallyCompactSpace A]
  [NonarchimedeanGroup A] [T2Space A]
  {P Q L V : Subgroup A}
  (dQ : IsSemidirectDecomposition Q L V) (hV : IsClosed (V : Set A))

/-- The normalized `V`-coinvariants of an orbit piece vanish when the coinvariants of the
covariance representation along `{p ∈ P : w p w⁻¹ ∈ V}` vanish and the Levi projection of
`Q` preserves `Q ∩ w P w⁻¹`. -/
theorem subsingleton_parabolicCoinvariants_orbitPiece (hq : Continuous dQ.projection)
    (hP : IsClosed (P : Set A)) (hQ : IsClosed (Q : Set A))
    (hVc : Jacquet.Localization.IsLimitOfCompactSubgroups (V.subgroupOf Q)) (w : A)
    (hproj : ∀ q : Q, w⁻¹ * (q : A) * w ∈ P → w⁻¹ * ((dQ.projection q : L) : A) * w ∈ P)
    (τ : SmoothRep.{0, u, uV} ℂ P)
    (hτ : ∀ v : τ, v ∈ Representation.Coinvariants.ker
      (τ.representation.comp (CorrectedFiltration.conjPreimage P V w).subtype)) :
    Subsingleton ((parabolicCoinvariantsFunctor dQ hV).obj
      ((Geometric.orbitPiece.{0, u, uV} P Q w).obj τ)) := by
  have h0 : ∀ x : Jacquet.Localization.Coinvariants
      ((Geometric.orbitPiece.{0, u, uV} P Q w).obj τ).ρ (V.subgroupOf Q) 1, x = 0 := by
    intro x
    obtain ⟨φ, rfl⟩ := Jacquet.Localization.mk_surjective
      ((Geometric.orbitPiece.{0, u, uV} P Q w).obj τ).ρ (V.subgroupOf Q) 1 x
    exact (Jacquet.Localization.mk_eq_zero _ _ _ _).mpr
      (CorrectedFiltration.orbitCompactInduced_mem_relations dQ hq hP hQ hV w hproj hVc
        τ.representation τ.isSmooth hτ φ)
  exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩

end OrbitPiece

section Inducing

variable {A : Type u} [Group A] [TopologicalSpace A] [LocallyCompactSpace A]
  [NonarchimedeanGroup A]
  {P M U V : Subgroup A}
  (dP : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set A))

/-- If a subgroup `N ≤ M` that is a limit of compact subgroups is carried into `V` by
conjugation with `w`, and a smooth representation `σ` of `M` has zero `N`-coinvariants, then
the inducing covariance `δ_P^{1/2} σ` of `P` has zero coinvariants along
`{p ∈ P : w p w⁻¹ ∈ V}`. -/
theorem inducing_mem_coinvariants_ker (w : A) (N : Subgroup A) (hNM : N ≤ M)
    (hNc : Jacquet.Localization.IsLimitOfCompactSubgroups N)
    (hNV : ∀ x ∈ N, w * x * w⁻¹ ∈ V) (σ : SmoothRep.{0, u, uV} ℂ M)
    (hσ : ∀ v : σ, v ∈ Representation.Coinvariants.ker
      (σ.representation.comp (N.subgroupOf M).subtype)) (v : σ) :
    v ∈ Representation.Coinvariants.ker
      ((inducingRepresentation dP hU σ).comp (CorrectedFiltration.conjPreimage P V w).subtype) := by
  let ι : N →* CorrectedFiltration.conjPreimage P V w :=
    { toFun := fun x => ⟨⟨x, dP.levi_le (hNM x.2)⟩, hNV x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let a : N →* N.subgroupOf M :=
    { toFun := fun x => ⟨⟨x, hNM x.2⟩, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hcomp : (inducingRepresentation dP hU σ).comp
      ((CorrectedFiltration.conjPreimage P V w).subtype.comp ι) =
      (σ.representation.comp (N.subgroupOf M).subtype).comp a := by
    apply MonoidHom.ext
    intro x
    apply LinearMap.ext
    intro u
    have hδ := closedHalfCharacter_eq_one_of_isLimitOfCompactSubgroups dP hU
      (fun y hy => dP.levi_le (hNM hy)) hNc x
    have hpr : dP.projection ⟨(x : A), dP.levi_le (hNM x.2)⟩ = ⟨x, hNM x.2⟩ :=
      dP.projection_levi ⟨x, hNM x.2⟩
    change ((HaarModulus.closedHalfCharacter U hU P dP.le_normalizer
        ⟨(x : A), dP.levi_le (hNM x.2)⟩ : ℂˣ) : ℂ) •
        σ.representation (dP.projection ⟨(x : A), dP.levi_le (hNM x.2)⟩) u =
      σ.representation ⟨x, hNM x.2⟩ u
    rw [hδ, hpr, Units.val_one, one_smul]
  have h1 : Representation.Coinvariants.ker
      (σ.representation.comp (N.subgroupOf M).subtype) ≤
      Representation.Coinvariants.ker
        ((σ.representation.comp (N.subgroupOf M).subtype).comp a) :=
    Induction.coinvariants_ker_comp_le_of_range₂ σ.representation
      (N.subgroupOf M).subtype (N.subgroupOf M).subtype a
      (fun y => ⟨⟨y.val.val, y.property⟩, rfl⟩)
  have h2 : Representation.Coinvariants.ker
      ((inducingRepresentation dP hU σ).comp
        ((CorrectedFiltration.conjPreimage P V w).subtype.comp ι)) ≤
      Representation.Coinvariants.ker
        ((inducingRepresentation dP hU σ).comp (CorrectedFiltration.conjPreimage P V w).subtype) :=
    Induction.coinvariants_ker_comp_le_of_range (inducingRepresentation dP hU σ)
      ((CorrectedFiltration.conjPreimage P V w).subtype.comp ι)
      (CorrectedFiltration.conjPreimage P V w).subtype (fun y => ⟨ι y, rfl⟩)
  have h3 : Representation.Coinvariants.ker
      ((σ.representation.comp (N.subgroupOf M).subtype).comp a) =
      Representation.Coinvariants.ker
        ((inducingRepresentation dP hU σ).comp
          ((CorrectedFiltration.conjPreimage P V w).subtype.comp ι)) :=
    congrArg Representation.Coinvariants.ker hcomp.symm
  exact h2 (h3.le (h1 (hσ v)))

end Inducing

section Grade

variable {A : Type u} [Group A] [TopologicalSpace A] [LocallyCompactSpace A]
  [NonarchimedeanGroup A] [T2Space A] [SigmaCompactSpace A]
  {P M U Q L V : Subgroup A}
  (dP : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set A))
  (hp : Continuous dP.projection) [CompactSpace (Induction.LeftQuotient P)]
  (dQ : IsSemidirectDecomposition Q L V) (hV : IsClosed (V : Set A))
  (hq : Continuous dQ.projection)
  (hP : IsClosed (P : Set A)) (hQ : IsClosed (Q : Set A))
  (hVc : Jacquet.Localization.IsLimitOfCompactSubgroups (V.subgroupOf Q))

include hp hP hQ hVc hq in
/-- **Vanishing grades.** The grade of the support filtration of `r_Q ∘ i_P` at an orbit
with representative `w` vanishes on `σ` when the Levi projection of `Q` preserves
`Q ∩ w P w⁻¹`, and some subgroup `N ≤ M`, a limit of compact subgroups with `w N w⁻¹ ≤ V`,
has zero coinvariants in `σ`. -/
theorem subsingleton_jacquetSupportFiltration_graded {m : ℕ}
    (s : Geometric.OrderedDoubleCosets P Q m) (i : Fin m)
    (hproj : ∀ q : Q, (s.representative i)⁻¹ * (q : A) * s.representative i ∈ P →
      (s.representative i)⁻¹ * ((dQ.projection q : L) : A) * s.representative i ∈ P)
    (N : Subgroup A) (hNM : N ≤ M) (hNc : Jacquet.Localization.IsLimitOfCompactSubgroups N)
    (hNV : ∀ x ∈ N, s.representative i * x * (s.representative i)⁻¹ ∈ V)
    (σ : SmoothRep.{0, u, uV} ℂ M)
    (hσ : ∀ v : σ, v ∈ Representation.Coinvariants.ker
      (σ.representation.comp (N.subgroupOf M).subtype)) :
    Subsingleton (((jacquetSupportFiltration.{u, uV} dP hU dQ hV s).graded i).obj σ) := by
  let e := (jacquetSupportOrbitIso.{u, uV} dP hU hp dQ hV hP hQ hVc s i).app σ
  have h := subsingleton_parabolicCoinvariants_orbitPiece dQ hV hq hP hQ hVc
    (s.representative i) hproj ((smoothParabolicInducingFunctor.{u, uV} dP hU hp).obj σ)
    (inducing_mem_coinvariants_ker dP hU (s.representative i) N hNM hNc hNV σ hσ)
  refine ⟨fun x y => ?_⟩
  have hinj : Function.Injective e.hom.hom := by
    intro a b hab
    have := congrArg e.inv.hom hab
    simpa only [Rep.inv_hom_apply] using this
  exact hinj (h.elim _ _)

end Grade

end Langlands.Aubert.General
