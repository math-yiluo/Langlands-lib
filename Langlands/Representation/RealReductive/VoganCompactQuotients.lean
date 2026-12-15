import Langlands.Representation.RealReductive.VoganCompactDifferential

/-! # Irreducibility and finiteness of compact quotients -/

noncomputable section
namespace Langlands.RealReductive.VoganCompactType
universe u v w z i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (μ : VoganCompactType.{u,v,w} R)

/-- Equivalence relation on compact types given by isomorphism of both actions. -/
def compactSetoid (R : RealReductiveGroup A G) : Setoid (VoganCompactType.{u,v,w} R) where
  r := IsEquivalent
  iseqv := by
    refine ⟨fun μ => ⟨LinearEquiv.refl ℂ _,fun _ _ => rfl,fun _ _ => rfl⟩,?_,?_⟩
    · rintro μ τ ⟨e,hk,hl⟩
      refine ⟨e.symm,?_,?_⟩
      · intro k x
        apply e.injective
        rw [LinearEquiv.coe_coe,e.apply_symm_apply,← e.coe_coe,hk]
        simp
      · intro Y x
        apply e.injective
        rw [LinearEquiv.coe_coe,e.apply_symm_apply,← e.coe_coe,hl]
        simp
    · rintro μ τ σ ⟨e,hk,hl⟩ ⟨f,hk',hl'⟩
      exact ⟨e.trans f, fun k x => (congrArg f (hk k x)).trans (hk' k _),
        fun Y x => (congrArg f (hl Y x)).trans (hl' Y _)⟩

private theorem span_compactTmul (R : RealReductiveGroup A G) :
    Submodule.span ℂ (Set.range (R.compactTmul 1)) = ⊤ := by
  apply Submodule.map_injective_of_injective R.kAlgebra.toSubmodule.injective_subtype
  rw [Submodule.map_subtype_top, Submodule.map_span]
  conv_rhs => rw [R.kAlgebra_toSubmodule_eq_span]
  congr 1
  ext Y
  constructor
  · rintro ⟨_,⟨X,rfl⟩,rfl⟩
    exact ⟨X,X.property,rfl⟩
  · rintro ⟨X,hX,rfl⟩
    exact ⟨_,Set.mem_range_self (f := R.compactTmul 1) ⟨X,hX⟩,rfl⟩

/-- A group-stable subspace of a compact type is already stable under the Lie algebra. -/
theorem group_irreducible (W : Submodule ℂ μ.module.Space)
    (hw : ∀ k x, x ∈ W → μ.module.groupAction k x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine μ.irreducible.2 W hw fun Y x hx => ?_
  have hy : Y ∈ Submodule.span ℂ (Set.range (R.compactTmul 1)) := by
    rw [span_compactTmul]; trivial
  induction hy using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨X,rfl⟩ := hY
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
    intro l hl
    have hd := μ.hasDerivAt_compactCoefficient X x l 0
    have he (t : ℝ) := (W.mem_dualAnnihilator l).mp hl _
      (hw (R.maximalCompactOneParameter X.property t) x hx)
    simp only [he,(R.isPairTangent_maximalCompactOneParameter X.property).1,
      map_one,Module.End.one_apply] at hd
    exact hd.unique (hasDerivAt_const _ _)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,LinearMap.add_apply]; exact W.add_mem ha hb
  | smul c a _ ha => rw [map_smul,LinearMap.smul_apply]; exact W.smul_mem c ha

variable {μ} {τ : VoganCompactType.{u,v,w} R}

theorem equivalent_of_group_equiv (e : μ.module.Space ≃ₗ[ℂ] τ.module.Space)
    (he : ∀ k x, e (μ.module.groupAction k x) = τ.module.groupAction k (e x)) :
    μ.IsEquivalent τ := by
  refine ⟨e,he,fun Y x => ?_⟩
  change e (μ.module.lieAction Y x) = τ.module.lieAction Y (e x)
  have hy : Y ∈ Submodule.span ℂ (Set.range (R.compactTmul 1)) := by
    rw [span_compactTmul]; trivial
  induction hy using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨X,rfl⟩ := hY
    rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    rw [map_sub,sub_eq_zero]
    have hd := μ.hasDerivAt_compactCoefficient X x (l.comp e.toLinearMap) 0
    have hd' := τ.hasDerivAt_compactCoefficient X (e x) l 0
    simp only [(R.isPairTangent_maximalCompactOneParameter X.property).1,map_one,
      Module.End.one_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,he] at hd hd'
    exact hd.unique hd'
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | smul c a _ ha => simp only [map_smul,LinearMap.smul_apply,ha]

variable {V : Type z} [AddCommGroup V] [Module ℂ V] (r : R.maximalCompact → Module.End ℂ V)

private theorem surjective_of_intertwines (p : V →ₗ[ℂ] μ.module.Space)
    (hp : ∀ k x, p (r k x) = μ.module.groupAction k (p x)) (hn : p ≠ 0) :
    Function.Surjective p := by
  apply LinearMap.range_eq_top.mp
  refine (μ.group_irreducible _ ?_).resolve_left (mt LinearMap.range_eq_bot.mp hn)
  rintro k _ ⟨x,rfl⟩
  exact ⟨r k x,hp k x⟩

private theorem equivalent_of_ker_le (p : V →ₗ[ℂ] μ.module.Space) (q : V →ₗ[ℂ] τ.module.Space)
    (hp : ∀ k x, p (r k x) = μ.module.groupAction k (p x)) (hn : p ≠ 0)
    (hq : ∀ k x, q (r k x) = τ.module.groupAction k (q x)) (hm : q ≠ 0)
    (hle : LinearMap.ker p ≤ LinearMap.ker q) : μ.IsEquivalent τ := by
  have hs := surjective_of_intertwines r p hp hn
  obtain ⟨s,hsp⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let f := q.comp s
  have he (x : V) : f (p x) = q x := by
    change q (s (p x)) = q x
    rw [← sub_eq_zero,← map_sub]
    apply hle
    rw [LinearMap.mem_ker,map_sub,← LinearMap.comp_apply,hsp,LinearMap.id_apply,sub_self]
  have hf (k : R.maximalCompact) (x : μ.module.Space) :
      f (μ.module.groupAction k x) = τ.module.groupAction k (f x) := by
    obtain ⟨y,rfl⟩ := hs x
    rw [← hp,he,he,hq]
  have hne : f ≠ 0 := by
    intro h
    exact hm (LinearMap.ext fun x => by rw [← he,h]; rfl)
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    refine (μ.group_irreducible _ ?_).resolve_right (mt LinearMap.ker_eq_top.mp hne)
    intro k x hx
    rw [LinearMap.mem_ker,hf,LinearMap.mem_ker.mp hx,map_zero]
  exact equivalent_of_group_equiv (LinearEquiv.ofBijective f
    ⟨hi,surjective_of_intertwines μ.module.groupAction f hf hne⟩) hf

/-- Pairwise inequivalent compact quotients of a fixed finite-dimensional action
are finite in number. Only the intertwining relations on the source are needed. -/
theorem finite_quotients [FiniteDimensional ℂ V] {ι : Type i}
    (a : ι → VoganCompactType.{u,v,w} R) (hd : ∀ i j, (a i).IsEquivalent (a j) → i = j)
    (p : ∀ i, V →ₗ[ℂ] (a i).module.Space) (hn : ∀ i, p i ≠ 0)
    (hp : ∀ i k x, p i (r k x) = (a i).module.groupAction k (p i x)) : Finite ι := by
  classical
  let S (U : Submodule ℂ V) := {i | (p i).domRestrict U ≠ 0}
  have hfin (U : Submodule ℂ V) (hu : ∀ k x, x ∈ U → r k x ∈ U) : (S U).Finite := by
    induction U using WellFoundedLT.induction with
    | ind U ih =>
      rcases (S U).eq_empty_or_nonempty with he|⟨i,hi⟩
      · rw [he]; exact Set.finite_empty
      let W := U ⊓ LinearMap.ker (p i)
      have hlt : W < U := by
        refine lt_of_le_not_ge inf_le_left fun h => hi (LinearMap.ext fun x => ?_)
        exact (h x.property).2
      have hw (k) (x) (hx : x ∈ W) : r k x ∈ W := by
        refine ⟨hu k x hx.1,?_⟩
        change p i (r k x) = 0
        rw [hp,LinearMap.mem_ker.mp hx.2,map_zero]
      refine ((ih W hlt hw).insert i).subset ?_
      intro j hj
      by_cases hj' : j ∈ S W
      · exact Set.mem_insert_of_mem _ hj'
      have hz : (p j).domRestrict W = 0 := not_ne_iff.mp hj'
      let r' (k) := (r k).restrict (hu k)
      have he : (a i).IsEquivalent (a j) := by
        apply equivalent_of_ker_le r' ((p i).domRestrict U) ((p j).domRestrict U)
          (fun k x => hp i k x) hi (fun k x => hp j k x) hj
        intro x hx
        exact DFunLike.congr_fun hz (⟨x, x.property, hx⟩ : W)
      exact Set.mem_insert_iff.mpr (Or.inl (hd i j he).symm)
  have he : S ⊤ = Set.univ := by
    refine Set.eq_univ_of_forall fun i h => hn i (LinearMap.ext fun x => ?_)
    exact DFunLike.congr_fun h (⟨x,trivial⟩ : (⊤ : Submodule ℂ V))
  exact Set.finite_univ_iff.mp (he ▸ hfin ⊤ (by intros; trivial))

end Langlands.RealReductive.VoganCompactType
