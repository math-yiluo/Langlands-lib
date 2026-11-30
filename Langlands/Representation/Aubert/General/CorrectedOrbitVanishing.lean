import Langlands.Representation.Induction.SplitKernelCoinvariantVanishing
import Langlands.Representation.Aubert.General.CorrectedGradedReduction
import Langlands.Representation.Aubert.General.CorrectedOrbitJacquet

/-!
# Vanishing of a corrected graded piece from vanishing coefficients

For the corrected support filtration `step` of `r_I(E_J)`, `J = S \ s`, this
module proves that the step does not change at a grade whose new support is the
single cell `P_J m⁻¹ P_I` when the `U_J`-coinvariants `E_{U_J}` have trivial
coinvariants under `{p ∈ P_J : m p m⁻¹ ∈ U_I}`:

* `orbitCompactInduced_mem_relations`: the orbit piece
  `c-Ind_{P_I ∩ m P_J m⁻¹}^{P_I}(A ∘ Ad(m⁻¹))` has zero `U_I`-coinvariants;
* `inducingCoefficient_mem_ker`: `E_{U_K} = 0`, `U_K ≤ P_J`, `U_J ≤ U_K` and
  `m (M_J ∩ U_K) m⁻¹ ⊆ U_I` give the coefficient hypothesis;
* `step_succ_eq_of_orbitPiece_mem_relations`: zero `U_I`-coinvariants of the
  orbit piece keep the step unchanged.
-/

noncomputable section

open CategoryTheory

namespace Langlands.Aubert.General.CorrectedFiltration

universe uI uG uV

section Bridge

variable {G : Type uG} [Group G] {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Relations with the trivial character are the coinvariant relations of the
restriction. -/
theorem relations_one_eq_coinvariants_ker (ρ : Representation ℂ G V) (N : Subgroup G) :
    Jacquet.Localization.relations ρ N 1 =
      Representation.Coinvariants.ker (ρ.comp N.subtype) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, v⟩, rfl⟩
    exact Representation.Coinvariants.mem_ker_of_eq (ρ := ρ.comp N.subtype) u v _
      (by simp)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, v⟩, rfl⟩
    have h := Jacquet.Localization.sub_mem_relations ρ N 1 u v
    simpa using h

/-- The elements `p ∈ Q₁` with `m p m⁻¹ ∈ N₂`. -/
def conjPreimage (Q₁ N₂ : Subgroup G) (m : G) : Subgroup Q₁ :=
  N₂.comap ((MulAut.conj m).toMonoidHom.comp Q₁.subtype)

theorem mem_conjPreimage {Q₁ N₂ : Subgroup G} {m : G} (p : Q₁) :
    p ∈ conjPreimage Q₁ N₂ m ↔ m * (p : G) * m⁻¹ ∈ N₂ :=
  Iff.rfl

end Bridge

section OrbitVanishing

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] [T2Space G]
variable {Q₁ Q₂ M₂ N₂ : Subgroup G} (hQ : IsSemidirectDecomposition Q₂ M₂ N₂)

/-- **Orbit vanishing.** Let `Q₂ = M₂ ⋉ N₂` with continuous Levi projection and
`N₂` a limit of compact subgroups, and assume that the projection preserves
`Q₂ ∩ m Q₁ m⁻¹`. If a smooth representation `A` of `Q₁` has zero coinvariants
under `{p ∈ Q₁ : m p m⁻¹ ∈ N₂}`, then the orbit piece
`c-Ind_{Q₂ ∩ m Q₁ m⁻¹}^{Q₂}(A ∘ Ad(m⁻¹))` has zero `N₂`-coinvariants. -/
theorem orbitCompactInduced_mem_relations (hr : Continuous hQ.projection)
    (hQ₁ : IsClosed (Q₁ : Set G)) (hQ₂ : IsClosed (Q₂ : Set G)) (hN₂ : IsClosed (N₂ : Set G))
    (m : G) (hproj : ∀ q : Q₂, m⁻¹ * (q : G) * m ∈ Q₁ →
      m⁻¹ * ((hQ.projection q : M₂) : G) * m ∈ Q₁)
    (hNc : Jacquet.Localization.IsLimitOfCompactSubgroups (N₂.subgroupOf Q₂))
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ Q₁ V)
    (hτ : IsSmooth τ)
    (hτ0 : ∀ v : V, v ∈ Representation.Coinvariants.ker (τ.comp (conjPreimage Q₁ N₂ m).subtype))
    (φ : Induction.CompactFunctions (Geometric.orbitStabilizer Q₁ Q₂ m)
      (τ.comp (Geometric.stabilizerToInducing Q₁ Q₂ m))) :
    φ ∈ Jacquet.Localization.relations
      (Induction.compactInduced (Geometric.orbitStabilizer Q₁ Q₂ m)
        (τ.comp (Geometric.stabilizerToInducing Q₁ Q₂ m))) (N₂.subgroupOf Q₂) 1 := by
  have : LocallyCompactSpace Q₂ := hQ₂.locallyCompactSpace
  let r : Q₂ →* M₂ := hQ.projection
  let s : M₂ →* Q₂ := Subgroup.inclusion hQ.levi_le
  have hrs : ∀ l, r (s l) = l := fun l => hQ.projection_levi l
  have hs : Continuous s := continuous_levi_inclusion hQ
  have hmemker : ∀ p : Q₂, p ∈ r.ker ↔ (p : G) ∈ N₂ := fun p => mem_projection_ker hQ p
  have hker : r.ker = N₂.subgroupOf Q₂ := by
    ext p
    exact hmemker p
  have hNcl : IsClosed (r.ker : Set Q₂) := isClosed_projection_ker hQ hN₂
  have hlim : Jacquet.Localization.IsLimitOfCompactSubgroups r.ker := hker ▸ hNc
  let H := Geometric.orbitStabilizer Q₁ Q₂ m
  have hH : IsClosed (H : Set Q₂) := isClosed_orbitStabilizer Q₁ Q₂ hQ₁ m
  have hHs : ∀ h ∈ H, s (r h) ∈ H := by
    intro h hh
    rw [mem_orbitStabilizer] at hh ⊢
    exact hproj h hh
  have hσ : IsSmooth (τ.comp (Geometric.stabilizerToInducing Q₁ Q₂ m)) :=
    isSmooth_comp _ (continuous_stabilizerToInducing Q₁ Q₂ m) hτ
  have hσN : ∀ v : V, v ∈ Representation.Coinvariants.ker
      ((τ.comp (Geometric.stabilizerToInducing Q₁ Q₂ m)).comp
        (r.ker.subtype.subgroupComap H)) := by
    intro v
    refine Induction.coinvariants_ker_comp_le_of_range₂ τ (conjPreimage Q₁ N₂ m).subtype
      (Geometric.stabilizerToInducing Q₁ Q₂ m) (r.ker.subtype.subgroupComap H) ?_ (hτ0 v)
    intro y
    have hy : m * ((y : Q₁) : G) * m⁻¹ ∈ N₂ := y.2
    let u : Q₂ := ⟨m * ((y : Q₁) : G) * m⁻¹, hQ.unipotent_le hy⟩
    have huk : u ∈ r.ker := (hmemker u).mpr hy
    have huH : (⟨u, huk⟩ : r.ker) ∈ H.comap r.ker.subtype := by
      change u ∈ H
      rw [mem_orbitStabilizer]
      have he : m⁻¹ * (u : G) * m = ((y : Q₁) : G) := by
        change m⁻¹ * (m * ((y : Q₁) : G) * m⁻¹) * m = _
        group
      rw [he]
      exact (y : Q₁).2
    refine ⟨⟨⟨u, huk⟩, huH⟩, ?_⟩
    apply Subtype.ext
    rw [Geometric.stabilizerToInducing_apply]
    change m⁻¹ * (m * ((y : Q₁) : G) * m⁻¹) * m = ((y : Q₁) : G)
    group
  have key := Induction.compactInduced_mem_kernel_coinvariants_ker r s hrs hr hs hNcl
    H hH hHs (τ.comp (Geometric.stabilizerToInducing Q₁ Q₂ m)) hσ hlim hσN φ
  rw [relations_one_eq_coinvariants_ker]
  refine Induction.coinvariants_ker_comp_le_of_range _ r.ker.subtype (N₂.subgroupOf Q₂).subtype
    (fun y => ⟨⟨y, (hmemker y).mp y.2⟩, rfl⟩) key

end OrbitVanishing

section Coefficient

variable {G : Type uG} [Group G] {PJ MJ UJ : Subgroup G}
  (hJ : IsSemidirectDecomposition PJ MJ UJ)

/-- **Coefficient vanishing.** If every vector of `E` is a `U_K`-relation,
`U_K ≤ P_J`, `U_J ≤ U_K` and conjugation by `m` carries `M_J ∩ U_K` into
`U_I`, then the coinvariants `E_{U_J}` have zero coinvariants under
`{p ∈ P_J : m p m⁻¹ ∈ U_I}`. -/
theorem inducingCoefficient_mem_ker {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) {UK UI : Subgroup G} (m : G) (hUKJ : UK ≤ PJ)
    (hUJK : UJ ≤ UK) (hMU : ∀ x ∈ MJ, x ∈ UK → m * x * m⁻¹ ∈ UI)
    (hE : ∀ v : V, v ∈ Jacquet.Localization.relations ρ UK 1)
    (v : Jacquet.Localization.Coinvariants ρ UJ 1) :
    v ∈ Representation.Coinvariants.ker
      ((Jacquet.Localization.action ρ UJ 1 PJ hJ.le_normalizer
        (Jacquet.Localization.isInvariant_one UJ PJ hJ.le_normalizer)).comp
        (conjPreimage PJ UI m).subtype) := by
  obtain ⟨e, rfl⟩ := Jacquet.Localization.mk_surjective ρ UJ 1 v
  suffices hle : Jacquet.Localization.relations ρ UK 1 ≤
      (Representation.Coinvariants.ker
        ((Jacquet.Localization.action ρ UJ 1 PJ hJ.le_normalizer
          (Jacquet.Localization.isInvariant_one UJ PJ hJ.le_normalizer)).comp
          (conjPreimage PJ UI m).subtype)).comap (Jacquet.Localization.mk ρ UJ 1) from
    hle (hE e)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have hxP : (x : G) ∈ PJ := hUKJ x.2
  let l : MJ := hJ.projection ⟨x, hxP⟩
  have hu : ((l : G))⁻¹ * (x : G) ∈ UJ := hJ.projection_inv_mul_mem ⟨x, hxP⟩
  have hlK : (l : G) ∈ UK := by
    have he : (l : G) = (x : G) * ((l : G)⁻¹ * (x : G))⁻¹ := by group
    rw [he]
    exact UK.mul_mem x.2 (UK.inv_mem (hUJK hu))
  have hlc : (⟨l, hJ.levi_le l.2⟩ : PJ) ∈ conjPreimage PJ UI m := hMU l l.2 hlK
  have hrel : Jacquet.Localization.mk ρ UJ 1 (ρ (((l : G))⁻¹ * (x : G)) y) =
      Jacquet.Localization.mk ρ UJ 1 y := by
    rw [Jacquet.Localization.mk_eq_iff]
    have h := Jacquet.Localization.sub_mem_relations ρ UJ 1 ⟨_, hu⟩ y
    simpa using h
  have hx : ρ (x : G) y = ρ (l : G) (ρ (((l : G))⁻¹ * (x : G)) y) := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  refine Representation.Coinvariants.mem_ker_of_eq
    (ρ := (Jacquet.Localization.action ρ UJ 1 PJ hJ.le_normalizer
      (Jacquet.Localization.isInvariant_one UJ PJ hJ.le_normalizer)).comp
      (conjPreimage PJ UI m).subtype) ⟨_, hlc⟩ (Jacquet.Localization.mk ρ UJ 1 y) _ ?_
  change Jacquet.Localization.action ρ UJ 1 PJ hJ.le_normalizer
      (Jacquet.Localization.isInvariant_one UJ PJ hJ.le_normalizer) ⟨l, hJ.levi_le l.2⟩
      (Jacquet.Localization.mk ρ UJ 1 y) - Jacquet.Localization.mk ρ UJ 1 y =
    Jacquet.Localization.mk ρ UJ 1 (ρ (x : G) y - (((1 : UK →* ℂˣ) x : ℂˣ) : ℂ) • y)
  rw [← hrel, Jacquet.Localization.action_mk, hrel, map_sub, hx]
  simp

end Coefficient

section Step

variable {ι : Type uI} [LinearOrder ι] [Fintype ι]
variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [SigmaCompactSpace G] [T2Space G]
variable (P M U : Finset ι → Subgroup G)
  (h : ∀ J, IsSemidirectDecomposition (P J) (M J) (U J))
  (hclosed : ∀ J, IsClosed (U J : Set G))
  (hδ : ∀ J, IsUnimodularModulus (U J) (hclosed J))
  (T : Subgroup G) [Fintype (Group.RelativeWeyl.Weyl T)]
  [DecidableEq (Group.RelativeWeyl.Weyl T)]
  {Mx : CoxeterMatrix ι} (cs : CoxeterSystem Mx (Group.RelativeWeyl.Weyl T))
  [∀ J, CompactSpace (Induction.LeftQuotient (P J))]
  (hPc : ∀ J, IsClosed (P J : Set G))

include hδ hPc in
/-- **Step criterion.** At a grade whose new support is the single cell
`P_J m⁻¹ P_I`, zero `U_I`-coinvariants of the orbit piece
`c-Ind_{P_I ∩ m P_J m⁻¹}^{P_I}(E_{U_J} ∘ Ad(m⁻¹))` keep the step unchanged. -/
theorem step_succ_eq_of_orbitPiece_mem_relations {I s : Finset ι} {i : ℕ} {m : G}
    (H : SurvivingSupportHypotheses P T cs I s i m) (E : SmoothRep.{0, uG, max uG uV} ℂ G)
    (hvan : ∀ φ : (Geometric.orbitPiece.{0, uG, max uG uV} (P (Finset.univ \ s)) (P I) m).obj
        (inducingObject P M U h E (Finset.univ \ s)),
      φ ∈ Jacquet.Localization.relations
        ((Geometric.orbitPiece.{0, uG, max uG uV} (P (Finset.univ \ s)) (P I) m).obj
          (inducingObject P M U h E (Finset.univ \ s))).ρ ((U I).subgroupOf (P I)) 1) :
    step P M U h hclosed T cs E I s (i + 1) = step P M U h hclosed T cs E I s i := by
  refine le_antisymm ?_ (step_monotone E I s (Nat.le_succ i))
  intro x hx
  obtain ⟨f, hf, rfl⟩ := (mem_jacquetImage x).1 hx
  have hrel := hvan (stepRestriction P M U h hclosed hδ T cs hPc H E ⟨f, hf⟩)
  rw [← Jacquet.Localization.relations_map_of_surjective ((U I).subgroupOf (P I)) 1
    (stepRestriction P M U h hclosed hδ T cs hPc H E)
    (stepRestriction_surjective P M U h hclosed hδ T cs hPc H E)] at hrel
  obtain ⟨v, hv, he⟩ := hrel
  have hk : stepRestriction P M U h hclosed hδ T cs hPc H E (⟨f, hf⟩ - v) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact he.symm
  have hlow := (stepRestriction_eq_zero_iff P M U h hclosed hδ T cs hPc H E _).mp hk
  have hv' := relations_subrepresentation_le _
    (stepSubrepresentation P M U h hclosed T cs E I s (i + 1)) v hv
  refine ⟨f - v, hlow, (Jacquet.Localization.mk_eq_iff _ _ _ _ _).2 ?_⟩
  rw [sub_sub_cancel_left]
  exact Submodule.neg_mem _ hv'

end Step

end Langlands.Aubert.General.CorrectedFiltration
