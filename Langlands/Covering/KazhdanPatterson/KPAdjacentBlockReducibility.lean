import Langlands.Covering.KazhdanPatterson.KPUniformSocleClosure
import Langlands.Representation.Clifford.HomTranslateEigenvalue

/-!
# Reducibility of an adjacent relative induction from a block intertwiner

Let `X` be a cuspidal representation of the uniform covered Levi `M̃_I`, and let `M̃_J` be the
covered Levi of an adjacent merge. Suppose `M̃_J = M̃_I · ι(L)` for a homomorphism
`ι : L →* M̃_J`, that `ι` carries a subgroup `U₂` of `L` into the relative radical, and that an
element `z` of the centre of `M̃_I` is the image of `z₂ ∈ L`. If a representation of `L` on which
`z₂` acts on the `U₂`-coinvariants by a single scalar maps nontrivially into the relative
induction `i_I^J X` restricted along `ι`, and `z` separates `X` from its transposed word, then
`i_I^J X` is reducible: otherwise `z` would act by one scalar on the whole relative Jacquet module,
whose two graded pieces are `X` and the transposed word.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u uG uV

section Helpers

variable {k : Type*} [Field k] {G : Type*} [Monoid G]

/-- An element acting by a scalar on a filtered representation acts by the same scalar on each
graded piece. -/
theorem ObjectRepFiltration.gradedRepresentation_apply_eq_smul {A : Rep k G} {n : ℕ}
    (s : ObjectRepFiltration A n) (z : G) (c : k) (h : ∀ v, A.ρ z v = c • v) (i : Fin n)
    (x : s.gradedRepresentation i) : (s.gradedRepresentation i).ρ z x = c • x := by
  obtain ⟨w, rfl⟩ := s.gradedProjection_surjective i x
  rw [← Rep.hom_comm_apply, ← map_smul]
  congr 1
  exact Subtype.ext (h w.val)

end Helpers

section Proper

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- A smooth representation with a nonzero carrier that is not irreducible has an invariant
subspace other than `0` and the whole space. -/
theorem exists_proper_subrepresentation_of_not_isIrreducible {A : SmoothRep.{0, uG, uV} ℂ G}
    [Nontrivial A] (h : ¬ A.IsIrreducible) :
    ∃ S : Subrepresentation A.representation, S ≠ ⊥ ∧ S ≠ ⊤ := by
  by_contra hS
  push Not at hS
  apply h
  have hne : (⊥ : Subrepresentation A.representation) ≠ ⊤ := by
    obtain ⟨x, hx⟩ := exists_ne (0 : A)
    intro h'
    have hx' : x ∈ (⊤ : Subrepresentation A.representation).toSubmodule := Submodule.mem_top
    rw [← h'] at hx'
    exact hx ((Submodule.mem_bot ℂ).mp hx')
  exact { toNontrivial := ⟨⟨⊥, ⊤, hne⟩⟩
          eq_bot_or_eq_top := fun S => (em (S = ⊥)).imp_right (hS S) }

end Proper

section Jacquet

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] (U M : Subgroup G) (hU : IsClosed (U : Set G))
  (hMU : M ≤ Subgroup.normalizer (U : Set G))

/-- If an element of the Levi acts by a scalar modulo the coinvariant relations, it acts by a
scalar on the normalized Jacquet module. -/
theorem normalizedJacquetFunctor_exists_smul_of_relations
    (A : SmoothRep.{0, uG, uV} ℂ G) (m : M) (c : ℂ)
    (h : ∀ v, A.representation m v - c • v ∈ Jacquet.Localization.relations A.representation U 1) :
    ∃ c' : ℂ, ∀ x, ((normalizedJacquetFunctor U M hU hMU).obj A).representation m x = c' • x := by
  refine ⟨(HaarModulus.closedInverseHalfCharacter U hU M hMU m : ℂ) * c, fun x => ?_⟩
  obtain ⟨v, rfl⟩ := Jacquet.Localization.mk_surjective A.representation U 1 x
  have hk : Jacquet.Localization.mk A.representation U 1 (A.representation m v) =
      c • Jacquet.Localization.mk A.representation U 1 v := by
    rw [← sub_eq_zero, ← map_smul, ← map_sub, Jacquet.Localization.mk_eq_zero]
    exact h v
  rw [normalizedJacquetFunctor_obj_apply]
  exact (congrArg (fun y => ((HaarModulus.closedInverseHalfCharacter U hU M hMU m : ℂˣ) : ℂ) • y)
    hk).trans (smul_smul _ _ _)

/-- If an element of the Levi acts by a scalar on the normalized Jacquet module, it acts by a
scalar modulo the coinvariant relations: the scalar is corrected by the inverse half-modulus. -/
theorem normalizedJacquetFunctor_sub_smul_mem_relations
    (A : SmoothRep.{0, uG, uV} ℂ G) (m : M) (c : ℂ)
    (h : ∀ x, ((normalizedJacquetFunctor U M hU hMU).obj A).representation m x = c • x) (v : A) :
    A.representation m v -
        ((((HaarModulus.closedInverseHalfCharacter U hU M hMU m)⁻¹ : ℂˣ) : ℂ) * c) • v ∈
      Jacquet.Localization.relations A.representation U 1 := by
  rw [← Jacquet.Localization.mk_eq_zero, map_sub, map_smul, sub_eq_zero]
  have h1 := h (Jacquet.Localization.mk A.representation U 1 v)
  rw [normalizedJacquetFunctor_obj_apply] at h1
  generalize HaarModulus.closedInverseHalfCharacter U hU M hMU m = χ at h1 ⊢
  have h2 : Jacquet.Localization.mk A.representation U 1 (A.representation m v) =
      ((χ⁻¹ : ℂˣ) : ℂ) • ((χ : ℂ) •
        Jacquet.Localization.mk A.representation U 1 (A.representation m v)) := by
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  rw [h2, mul_smul]
  exact congrArg (fun y => ((χ⁻¹ : ℂˣ) : ℂ) • y) h1

/-- The subrepresentation form of `normalizedJacquetFunctor_sub_smul_mem_relations`: if `m`
acts by a scalar on the normalized Jacquet module of the smooth subrepresentation on `S`, then
`g = m` acts by a scalar modulo the coinvariant relations of `S`. -/
theorem normalizedJacquetFunctor_subrepresentation_exists_sub_smul_mem_relations
    (A : SmoothRep.{0, uG, uV} ℂ G) (S : Subrepresentation A.representation) (m : M) (g : G)
    (hg : (m : G) = g) (c : ℂ)
    (h : ∀ x, ((normalizedJacquetFunctor U M hU hMU).obj (A.subrepresentation S)).representation
      m x = c • x) :
    ∃ c' : ℂ, ∀ w : S.toSubmodule,
      S.toRepresentation g w - c' • w ∈ Jacquet.Localization.relations S.toRepresentation U 1 := by
  subst hg
  exact ⟨_, normalizedJacquetFunctor_sub_smul_mem_relations U M hU hMU (A.subrepresentation S) m
    c h⟩

end Jacquet

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

variable {k : ℕ} (hk : k + 1 < m)

local notation "J" => BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.adjacentMerge B k hk)
local notation "hIJ" => kpUniform_roots_subset_adjacentMerge hd hk

set_option maxHeartbeats 2000000 in
/-- The relative induction of a cuspidal representation `X` of the uniform covered Levi to an
adjacent merge is reducible, given a homomorphism `ι : L →* M̃_J` with `M̃_J = M̃_I · ι(L)`, a
subgroup `U₂` of `L` mapped into the relative radical, an element `z₂` of `L` whose image `z` is
central in `M̃_I` and acts on `X` and on its transposed word by distinct scalars, and a nonzero
intertwiner from a representation of `L`, on whose `U₂`-coinvariants `z₂` acts by a scalar, to the
restriction of the relative induction along `ι`. -/
theorem kpAdjacentInduction_not_isIrreducible_of_blockIntertwiner
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hCus : IsKPStandardCuspidal σ D hn I X) (v₀ : X) (hv₀ : v₀ ≠ 0)
    (z : kpStandardLevi σ I) (hz : ∀ g, z * g = g * z) (a b : ℂ) (hab : a ≠ b)
    (ha : letI := D.topology; ∀ v, X.representation z v = a • v)
    (hb : letI := D.topology; letI := D.isTopologicalGroup;
      ∀ v, (kpAdjacentSwappedWord hd σ D k hk X).representation z v = b • v)
    {L : Type*} [Group L] (ι : L →* kpStandardLevi σ J)
    (hfactor : ∀ g : kpStandardLevi σ J,
      ∃ (x : (kpStandardLevi σ I).subgroupOf (kpStandardLevi σ J)) (l : L), g = x.val * ι l)
    (U₂ : Subgroup L)
    (hU : U₂ ≤ ((kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ J)).comap ι)
    (z₂ : L) (hz₂ : ((ι z₂ : kpStandardLevi σ J) : σ.Extension) = z)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (σ₂ : Representation ℂ L W)
    (f : σ₂.IntertwiningMap
      (letI := D.topology; ((kpLeviInduction σ D hn hIJ).obj X).representation.comp ι))
    (hf : f ≠ 0) (c : ℂ)
    (hc : ∀ w, σ₂ z₂ w - c • w ∈ Jacquet.Localization.relations σ₂ U₂ 1) :
    letI := D.topology
    ¬ ((kpLeviInduction σ D hn hIJ).obj X).IsIrreducible := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m * d) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear (m * d) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (m * d)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace (kpStandardLevi σ J) :=
    (kpStandardLevi_isClosed σ D hn J).locallyCompactSpace
  intro hirr
  let V := (kpLeviInduction σ D hn hIJ).obj X
  let Mi := (kpStandardLevi σ I).subgroupOf (kpStandardLevi σ J)
  let U := (kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ J)
  have hdec := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIJ
  have hzM : ∀ x : Mi, ι z₂ * x = x * ι z₂ := by
    intro x
    apply Subtype.ext
    change ((ι z₂ : kpStandardLevi σ J) : σ.Extension) * ((x : kpStandardLevi σ J) : σ.Extension) =
      ((x : kpStandardLevi σ J) : σ.Extension) * ((ι z₂ : kpStandardLevi σ J) : σ.Extension)
    rw [hz₂]
    exact congrArg Subtype.val (hz ⟨_, x.property⟩)
  have hrel := FiniteIndexRestriction.sub_smul_mem_relations_of_hom (ρ := V.representation) hirr ι
    Mi hfactor U hdec.levi_le_normalizer U₂ hU z₂ hzM f hf c hc
  -- the action of `z` on the relative Jacquet module is a scalar
  let e := subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIJ)
  have hzJ : ((e.symm z : Mi) : kpStandardLevi σ J) = ι z₂ :=
    Subtype.ext hz₂.symm
  obtain ⟨c', hc'⟩ := normalizedJacquetFunctor_exists_smul_of_relations U Mi
    ((kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val)
    hdec.levi_le_normalizer V (e.symm z) c (fun v => by rw [hzJ]; exact hrel v)
  let R := (kpLeviJacquet σ D hn hIJ).obj V
  have hR : ∀ x : R, R.representation z x = c' • x := fun x => hc' x
  -- the two graded pieces of the relative Jacquet module
  let w := kpUniformPermutationLift hd σ ((B).adjacentSwap k hk)
  have hwJ : w ∈ kpStandardLevi σ J :=
    (kpUniformPermutationLift_mem_adjacentMerge_iff hd σ hk _).mpr (Or.inr rfl)
  have hne1 : (B).adjacentSwap k hk ≠ 1 := by
    intro h
    have he := congrArg (fun q : Equiv.Perm (Fin m) => (q : Fin m → Fin m) ⟨k, by omega⟩) h
    change Equiv.swap (⟨k, by omega⟩ : Fin m) ⟨k + 1, hk⟩ ⟨k, by omega⟩ = ⟨k, by omega⟩ at he
    rw [Equiv.swap_apply_left] at he
    have hv : k + 1 = k := congrArg Fin.val he
    omega
  have hwI : w ∉ kpStandardLevi σ I := by
    unfold kpStandardLevi
    rw [kpRootShape_leviRootSubsetEquiv]
    exact fun hw => hne1 ((kpUniformPermutationLift_mem_iff hd σ ((B).adjacentSwap k hk)).mp hw)
  have hw : KPWeylAssociate σ I I w := ⟨(B).blockPermutation ((B).adjacentSwap k hk),
    projection_kpUniformPermutationLift hd σ _⟩
  obtain ⟨s, e2, ⟨φ0⟩, ⟨φ1⟩⟩ := kpLeviSelfJacquet_two_factor_filtration σ D hn
    kpLeviCuspidalGeometricLemma I J hIJ X hCus w hwJ hwI hw
    (kpUniformAdjacentSwap_normalizes hd σ k hk) (kpUniform_adjacentMerge_two_cosets hd σ hk)
  have hgr := ObjectRepFiltration.gradedRepresentation_apply_eq_smul s z c' hR
  have hXa : X.representation z v₀ = c' • v₀ :=
    CentralEigenspaceSplitting.apply_eq_smul_of_equiv φ0.symm z c' (hgr (e2 0)) v₀
  have hXb : (kpAdjacentSwappedWord hd σ D k hk X).representation z v₀ = c' • v₀ :=
    CentralEigenspaceSplitting.apply_eq_smul_of_equiv φ1.symm z c' (hgr (e2 1)) v₀
  rw [ha] at hXa
  have hXb' := (hb v₀).symm.trans hXb
  have h1 : a = c' := smul_left_injective ℂ hv₀ hXa
  have h2 : b = c' := smul_left_injective ℂ (by exact hv₀) hXb'
  exact hab (h1.trans h2.symm)

end Langlands.KazhdanPatterson
