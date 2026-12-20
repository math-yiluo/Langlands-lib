import Langlands.Endoscopy.Tempered.ResidualSplittingStatement
import Langlands.BaseChange.OpenSubgroupCliffordCharacter

/-!
# A finite splitting after restriction to an open normal subgroup of finite index

Proof of `Langlands.Endoscopy.Tempered.ResidualSplittingStatement` (AGIKMS, arXiv:2410.13504v3,
Remark 1.6.2 and Remark D.2.2).

* Admissibility of the restriction to an open subgroup: open subgroups of the subgroup are open
  in the group and have the same fixed vectors (`isAdmissible_comp_subtype_of_isOpen`).
* Clifford: the restriction of an irreducible representation to a normal subgroup `N` of finite
  index is a finitely generated semisimple `ℂ[N]`-module
  (`FiniteIndexRestriction.finite_asModule`, `FiniteIndexRestriction.isSemisimpleModule_asModule`).
  It is therefore the internal direct sum of an independent family of simple submodules, which
  is finite since the module is Noetherian (`exists_iSupIndep_atoms`).
* An independent finite family of subrepresentations with supremum `⊤` gives a `Splitting`: the
  projection onto a member is the projection along the sum of the other members, which is a
  complementary invariant subspace (`splittingOfIndependent`).
-/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open scoped MonoidAlgebra

universe g v

namespace ResidualSplitting

section Admissible

variable {G : Type g} [Group G] [TopologicalSpace G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The restriction of an admissible representation to an open subgroup is admissible: an open
subgroup of the subgroup is open in the group, and has the same fixed vectors. -/
theorem isAdmissible_comp_subtype_of_isOpen (N : Subgroup G) (hN : IsOpen (N : Set G))
    {π : Representation ℂ G V} (hπ : IsAdmissible π) : IsAdmissible (π.comp N.subtype) := by
  constructor
  · intro v
    obtain ⟨K, hK⟩ := hπ.1 v
    exact ⟨K.comap N.subtype continuous_subtype_val, fun k => hK ⟨(k.1 : G), k.2⟩⟩
  · intro K
    let KG : OpenSubgroup G :=
      { toSubgroup := K.toSubgroup.map N.subtype
        isOpen' := by
          have h := hN.isOpenEmbedding_subtypeVal.isOpenMap _ K.isOpen
          have he : ((K.toSubgroup.map N.subtype : Subgroup G) : Set G) =
              Subtype.val '' (K : Set N) := by
            ext x
            simp
          change IsOpen ((K.toSubgroup.map N.subtype : Subgroup G) : Set G)
          rw [he]
          exact h }
    have : Module.Finite ℂ (fixedVectors π KG.toSubgroup) := hπ.2 KG
    let f : fixedVectors (π.comp N.subtype) K.toSubgroup →ₗ[ℂ] fixedVectors π KG.toSubgroup :=
      LinearMap.codRestrict _ (fixedVectors (π.comp N.subtype) K.toSubgroup).subtype
        (fun x => by
          rintro ⟨k, ⟨k', hk', rfl⟩⟩
          exact x.2 ⟨k', hk'⟩)
    refine Module.Finite.of_injective f fun x y hxy => ?_
    have h : ((f x : fixedVectors π KG.toSubgroup) : V) = f y := congrArg Subtype.val hxy
    exact Subtype.ext h

end Admissible

section Independent

variable {N : Type g} [Group N] {X : Type v} [AddCommGroup X] [Module ℂ X]
  {ρ : Representation ℂ N X} {ι : Type*} (W : ι → Subrepresentation ρ)

/-- The supremum of the members of the family other than the `i`-th one. -/
def others (i : ι) : Subrepresentation ρ := ⨆ (j) (_ : j ≠ i), W j

theorem le_others {i j : ι} (h : j ≠ i) : W j ≤ others W i :=
  le_iSup₂ (f := fun j (_ : j ≠ i) => W j) j h

theorem mem_others {i j : ι} (h : j ≠ i) {x : X} (hx : x ∈ (W j).toSubmodule) :
    x ∈ (others W i).toSubmodule :=
  le_others W h hx

variable {W}

/-- For an independent family with supremum `⊤`, each member and the sum of the others are
complementary subspaces. -/
theorem isCompl_others (hind : iSupIndep W) (htop : ⨆ i, W i = ⊤) (i : ι) :
    IsCompl (W i).toSubmodule (others W i).toSubmodule := by
  constructor
  · rw [disjoint_iff]
    exact congrArg Subrepresentation.toSubmodule (hind i).eq_bot
  · rw [codisjoint_iff]
    have h : W i ⊔ others W i = ⊤ := by rw [others, ← iSup_split_single, htop]
    exact congrArg Subrepresentation.toSubmodule h

/-- The projection onto the `i`-th member along the sum of the others. -/
def projOnto (hind : iSupIndep W) (htop : ⨆ i, W i = ⊤) (i : ι) :
    X →ₗ[ℂ] (W i).toSubmodule :=
  Submodule.projectionOnto _ _ (isCompl_others hind htop i)

/-- The projection commutes with the group action, since both summands are invariant. -/
theorem projOnto_apply_rho (hind : iSupIndep W) (htop : ⨆ i, W i = ⊤) (i : ι) (g : N)
    (x : X) : projOnto hind htop i (ρ g x) = (W i).toRepresentation g (projOnto hind htop i x) := by
  set h := isCompl_others hind htop i
  set y := (W i).toSubmodule.projection _ h x
  have hq : x - y ∈ (others W i).toSubmodule := Submodule.sub_projection_mem h x
  have hp : ρ g y ∈ (W i).toSubmodule :=
    (W i).apply_mem_toSubmodule g (Submodule.projection_apply_mem h x)
  have hq' : ρ g (x - y) ∈ (others W i).toSubmodule := (others W i).apply_mem_toSubmodule g hq
  have hx : ρ g x = ρ g y + ρ g (x - y) := by rw [← map_add, add_sub_cancel]
  apply Subtype.ext
  rw [projOnto, hx, map_add, Submodule.projectionOnto_apply_of_mem_left h hp,
    Submodule.projectionOnto_apply_of_mem_right h hq', add_zero]
  rfl

end Independent

section Splitting

variable {N : Type g} [Group N] [TopologicalSpace N] {X : Type v} [AddCommGroup X]
  [Module ℂ X] {ρ : Representation ℂ N X} {n : ℕ} {W : Fin n → Subrepresentation ρ}

/-- A finite independent family of admissible irreducible subrepresentations with supremum `⊤`
gives a `Splitting`: the inclusions are the inclusions of the subspaces and the projections are
the projections along the sums of the other members. -/
def splittingOfIndependent (hind : iSupIndep W) (htop : ⨆ i, W i = ⊤)
    (hadm : ∀ i, IsAdmissible (W i).toRepresentation)
    (hirr : ∀ i, (W i).toRepresentation.IsIrreducible) : Splitting.{g, v, v, 0} ρ where
  I := Fin n
  V i := (W i).toSubmodule
  rep i := (W i).toRepresentation
  adm := hadm
  irr := hirr
  inc i := ⟨(W i).toSubmodule.subtype, fun _ => rfl⟩
  proj i := ⟨projOnto hind htop i, fun g => LinearMap.ext fun x => projOnto_apply_rho hind htop i g x⟩
  retract i y := Submodule.projectionOnto_apply_left (isCompl_others hind htop i) y
  orthogonal a b hab y := Submodule.projectionOnto_apply_of_mem_right (isCompl_others hind htop a)
    (mem_others W (Ne.symm hab) y.2)
  total y := by
    let T : X →ₗ[ℂ] X := ∑ a, (W a).toSubmodule.subtype ∘ₗ projOnto hind htop a
    have hT : ∀ b, ∀ x ∈ (W b).toSubmodule, T x = x := by
      intro b x hx
      rw [LinearMap.sum_apply, Finset.sum_eq_single b]
      · rw [LinearMap.comp_apply, projOnto, Submodule.projectionOnto_apply_of_mem_left _ hx]
        rfl
      · intro a _ hab
        rw [LinearMap.comp_apply, projOnto,
          Submodule.projectionOnto_apply_of_mem_right _ (mem_others W hab.symm hx), map_zero]
      · intro hb
        exact absurd (Finset.mem_univ b) hb
    have hle : (⊤ : Submodule ℂ X) ≤ LinearMap.eqLocus T LinearMap.id := by
      have htop' : (⨆ i, (W i).toSubmodule) = ⊤ := by
        rw [← Langlands.Subrepresentation.toSubmodule_iSup, htop]
        rfl
      rw [← htop']
      exact iSup_le fun b x hx => LinearMap.mem_eqLocus.mpr (hT b x hx)
    have hy := LinearMap.mem_eqLocus.mp (hle (Submodule.mem_top (x := y)))
    rw [LinearMap.sum_apply] at hy
    exact hy

end Splitting

section Clifford

variable {G : Type g} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Clifford: the restriction of an irreducible representation to a normal subgroup of finite
index is the direct sum of finitely many irreducible subrepresentations. -/
theorem exists_iSupIndep_atoms (π : Representation ℂ G V) (N : Subgroup G) [N.Normal]
    [N.FiniteIndex] (hirr : π.IsIrreducible) :
    ∃ (n : ℕ) (W : Fin n → Subrepresentation (π.comp N.subtype)),
      iSupIndep W ∧ (⨆ i, W i) = ⊤ ∧ ∀ i, IsAtom (W i) := by
  classical
  have := FiniteIndexRestriction.finite_asModule π N hirr
  have := FiniteIndexRestriction.isSemisimpleModule_asModule π N hirr
  obtain ⟨s, hind, hsup, hsimple⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top ℂ[N]
      (Representation.asModule (π.comp N.subtype))
  have : Finite s := (WellFoundedGT.finite_of_sSupIndep hind).to_subtype
  let c := Finite.equivFin s
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := π.comp N.subtype)
  refine ⟨Nat.card s, fun i => e.symm (c.symm i).1, ?_, ?_, fun i => ?_⟩
  · exact (((sSupIndep_iff s).mp hind).comp c.symm.injective).map_orderIso e.symm
  · change (⨆ i, e.symm ((c.symm i).1)) = ⊤
    rw [← e.symm.map_iSup, c.symm.iSup_comp (g := fun x : s => x.1), ← sSup_eq_iSup', hsup,
      e.symm.map_top]
  · exact (e.symm.isAtom_iff _).mpr (isSimpleModule_iff_isAtom.mp (hsimple _ (c.symm i).2))

end Clifford

end ResidualSplitting

open ResidualSplitting in
/-- **Splitting on an open normal subgroup of finite index.** The restriction of an irreducible
admissible representation to an open normal subgroup of finite index is admissible and is a
finite direct sum of irreducible admissible representations. -/
theorem residualSplitting : ResidualSplittingStatement.{g, v} := by
  intro G _ _ _ H _ _ V _ _ π hπ hirr
  refine ⟨isAdmissible_comp_subtype_of_isOpen H.toSubgroup H.isOpen hπ, ?_⟩
  obtain ⟨n, W, hind, htop, hatom⟩ := exists_iSupIndep_atoms π H.toSubgroup hirr
  exact ⟨splittingOfIndependent hind htop
    (fun i => BaseChange.isAdmissible_subrepresentation_restrict H.toSubgroup H.isOpen π hπ (W i))
    (fun i => FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom (W i) (hatom i))⟩

end Langlands.Endoscopy.Tempered
