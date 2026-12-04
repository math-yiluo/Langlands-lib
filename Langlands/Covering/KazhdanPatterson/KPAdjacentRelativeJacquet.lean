import Langlands.Covering.KazhdanPatterson.KPUniformWeylCosets
import Langlands.Covering.KazhdanPatterson.KPUniformRankOneJacquet
import Langlands.Covering.KazhdanPatterson.KPUniformJacquetDetection
import Langlands.Representation.Classification.JuxtaposedJacquetImage

/-! # The relative Jacquet calculation inside an adjacent covered merge -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

variable (k : ℕ) (hk : k + 1 < m)

local notation "J" => BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.adjacentMerge B k hk)
local notation "hIJ" => kpUniform_roots_subset_adjacentMerge hd hk
local notation "swapLift" => kpUniformPermutationLift hd σ (BlockShape.adjacentSwap B k hk)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The nonidentity Weyl representative for the adjacent merge normalizes the uniform Levi. -/
theorem kpUniformAdjacentSwap_normalizes (x : σ.Extension) :
    x ∈ kpStandardLevi σ I ↔ swapLift⁻¹ * x * swapLift ∈ kpStandardLevi σ I := by
  unfold kpStandardLevi
  rw [kpRootShape_leviRootSubsetEquiv]
  exact kpUniformPermutationLift_normalizes hd σ ((B).adjacentSwap k hk) x

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem kpUniformAdjacentSwap_ne_one : (B).adjacentSwap k hk ≠ 1 := by
  intro h
  let a : Fin m := ⟨k, by omega⟩
  let b : Fin m := ⟨k + 1, hk⟩
  have he := congrFun (congrArg (fun q : Equiv.Perm (Fin m) => (q : Fin m → Fin m)) h) a
  change Equiv.swap a b a = a at he
  rw [Equiv.swap_apply_left] at he
  have hv : k + 1 = k := congrArg Fin.val he
  omega

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem kpUniformAdjacentSwap_not_mem : swapLift ∉ kpStandardLevi σ I := by
  unfold kpStandardLevi
  rw [kpRootShape_leviRootSubsetEquiv]
  exact fun hw => kpUniformAdjacentSwap_ne_one hd k hk
    ((kpUniformPermutationLift_mem_iff hd σ ((B).adjacentSwap k hk)).mp hw)

variable (hgeo : KPLeviCuspidalGeometricLemmaStatement.{u})
  (hstages : KPLeviParabolicStagesStatement.{u})

local notation "R" => kpLeviJacquet σ D hn hIJ
local notation "hW" => kpUniformAdjacentSwap_normalizes hd σ k hk

/-- The inducing representation conjugated by the adjacent block swap. -/
def kpAdjacentSwappedWord (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) :
    letI := D.topology
    SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  exact (conjugationFunctor swapLift hW).obj X

private abbrev adjacentInduction (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) :
    letI := D.topology
    SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J) :=
  (kpLeviInduction σ D hn hIJ).obj X

variable (A : letI := D.topology; SmoothRep.{0, u, u} ℂ
  (kpStandardLevi σ (BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd))))

local notation "V" => adjacentInduction hd σ D hn k hk A
local notation "A'" => kpAdjacentSwappedWord hd σ D k hk A

include hgeo hstages

set_option maxHeartbeats 1500000 in
/-- Every proper nonzero invariant subspace of the relative induction and its quotient are
simple. Their Jacquet modules correspond to the identity and swapped words, respectively. -/
theorem kpAdjacentRelativeJacquet_of_proper_subrepresentation
    (hA : letI := D.topology; A.IsIrreducible)
    (hCus : IsKPStandardCuspidal σ D hn I A)
    (hne : letI := D.topology; letI := D.isTopologicalGroup;
      IsEmpty (Representation.Equiv A.representation (A').representation))
    (S : letI := D.topology; Subrepresentation (V).representation)
    (hS0 : S ≠ ⊥) (hS1 : S ≠ ⊤) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ((V).subrepresentation S).IsIrreducible ∧ ((V).quotient S).IsIrreducible ∧
      Nonempty (((R).obj ((V).subrepresentation S)).representation.Equiv A.representation) ∧
      Nonempty (((R).obj ((V).quotient S)).representation.Equiv (A').representation) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have hwJ : swapLift ∈ kpStandardLevi σ J :=
    (kpUniformPermutationLift_mem_adjacentMerge_iff hd σ hk _).mpr (Or.inr rfl)
  have hw : KPWeylAssociate σ I I swapLift := ⟨(B).blockPermutation ((B).adjacentSwap k hk),
    projection_kpUniformPermutationLift hd σ _⟩
  have hsize : ∀ i : Fin (kpRootShape (m * d) I).length, (kpRootShape (m * d) I).size i = d := by
    rw [kpRootShape_leviRootSubsetEquiv]
    exact fun _ => rfl
  obtain ⟨s, e, he₀, he₁⟩ := kpLeviSelfJacquet_two_factor_filtration σ D hn hgeo I J hIJ A hCus
    swapLift hwJ (kpUniformAdjacentSwap_not_mem hd σ k hk) hw hW
    (kpUniform_adjacentMerge_two_cosets hd σ hk)
  exact kpUniformRankOneJacquet_of_filtration σ D hn hgeo hstages I J hIJ hd hsize A A' hA
    ((isIrreducible_conjugationFunctor_obj_iff swapLift hW A).mpr hA) hCus hne s ⟨e, he₀, he₁⟩ S hS0 hS1

set_option maxHeartbeats 1500000 in
/-- An irreducible inducing module is the only relative Jacquet word of any proper nonzero
submodule. A submodule whose Jacquet module contains the other word fills the entire induction. -/
theorem kpAdjacentRelativeJacquet_subrepresentation_eq_top
    (hA : letI := D.topology; A.IsIrreducible)
    (hCus : IsKPStandardCuspidal σ D hn I A)
    (hne : letI := D.topology; letI := D.isTopologicalGroup;
      IsEmpty (Representation.Equiv A.representation (A').representation))
    (S : letI := D.topology; Subrepresentation (V).representation)
    (hOcc : letI := D.topology; letI := D.isTopologicalGroup;
      SmoothRep.IsSubrepresentation A' ((R).obj ((V).subrepresentation S))) : S = ⊤ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let A₁ := A'
  have hA₁ : A₁.IsIrreducible := (isIrreducible_conjugationFunctor_obj_iff swapLift hW A).mpr hA
  have hnA₁ : Nontrivial A₁ := Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hA₁
  obtain ⟨j, hj⟩ := hOcc
  have hS0 : S ≠ ⊥ := by
    intro hbot
    subst S
    let : Subsingleton ((V).subrepresentation ⊥) := ⟨fun x y => Subtype.ext
      ((show x.val = 0 from x.property).trans (show y.val = 0 from y.property).symm)⟩
    let : Subsingleton ((R).obj ((V).subrepresentation ⊥)) :=
      ExactFunctorIrreducibility.obj_subsingleton R (kpLeviJacquet_isExact σ D hn hIJ)
      ((V).subrepresentation ⊥)
    exact (not_nontrivial_iff_subsingleton.mpr (hj.subsingleton)) hnA₁
  by_contra hS1
  obtain ⟨_, _, ⟨e⟩, _⟩ := kpAdjacentRelativeJacquet_of_proper_subrepresentation hd σ D hn
    k hk hgeo hstages A hA hCus hne S hS0 hS1
  let f := e.toIntertwiningMap.comp (SmoothRep.hom j)
  have hf : Function.Injective f := e.toLinearEquiv.injective.comp hj
  have hf₀ : f ≠ 0 := by
    obtain ⟨x, y, hxy⟩ := hnA₁
    intro h
    apply hxy (hf ?_)
    rw [h]
    rfl
  let : A₁.representation.IsIrreducible := hA₁
  let : A.representation.IsIrreducible := hA
  exact hne.false (f.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf₀)).symm

set_option maxHeartbeats 1500000 in
/-- The irreducible subrepresentation and quotient of a reducible adjacent
induction have the inducing and transposed Jacquet words, respectively. -/
theorem kpAdjacentRelativeJacquet_of_constituents
    (hA : letI := D.topology; A.IsIrreducible)
    (hCus : IsKPStandardCuspidal σ D hn I A)
    (hne : letI := D.topology; letI := D.isTopologicalGroup;
      IsEmpty (Representation.Equiv A.representation (A').representation))
    (hV : letI := D.topology; ¬ (V).IsIrreducible)
    (Z L : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (hZ : letI := D.topology; Z.IsIrreducible)
    (hL : letI := D.topology; L.IsIrreducible)
    (j : letI := D.topology; Z.representation.IntertwiningMap (V).representation)
    (hj : Function.Injective j)
    (q : letI := D.topology; (V).representation.IntertwiningMap L.representation)
    (hq : Function.Surjective q) :
    letI := D.topology
    letI := D.isTopologicalGroup
    Nonempty (((R).obj Z).representation.Equiv A.representation) ∧
      Nonempty (((R).obj L).representation.Equiv (A').representation) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let eZ := Classification.JuxtaposedShuffle.rangeEquivOfInjective j hj
  let eL : ((V).quotient q.ker).representation.Equiv L.representation :=
    Representation.Equiv.mk (q.toLinearMap.quotKerEquivOfSurjective hq) fun g => by
      apply Submodule.linearMap_qext
      ext v
      exact q.isIntertwining _ _ g v
  have hr0 : j.range ≠ ⊥ := by
    intro hb
    obtain ⟨v, b, hvw⟩ := repLength_pos_iff.mp
      (show 0 < repLength Z.representation by rw [repLength_eq_one_iff.mpr hZ]; exact zero_lt_one)
    have hzero (x : Z) : j x = 0 := by
      have hm : j x ∈ j.range := ⟨x, rfl⟩
      rwa [hb] at hm
    exact hvw (hj ((hzero v).trans (hzero b).symm))
  have hr1 : j.range ≠ ⊤ := by
    intro ht
    apply hV
    have hsurj : Function.Surjective j := by
      intro v
      have hm : v ∈ j.range := by rw [ht]; trivial
      exact hm
    exact CuspidalSupport.JacquetLength.isIrreducible_of_equiv (j.ofBijective ⟨hj, hsurj⟩) hZ
  have hk0 : q.ker ≠ ⊥ := by
    intro hb
    apply hV
    have hinj : Function.Injective q := (injective_iff_map_eq_zero q).mpr fun v hv => by
      have hm : v ∈ q.ker := hv
      rwa [hb] at hm
    exact CuspidalSupport.JacquetLength.isIrreducible_of_equiv (q.ofBijective ⟨hinj, hq⟩).symm hL
  have hk1 : q.ker ≠ ⊤ := by
    intro ht
    obtain ⟨v, b, hvw⟩ := repLength_pos_iff.mp
      (show 0 < repLength L.representation by rw [repLength_eq_one_iff.mpr hL]; exact zero_lt_one)
    obtain ⟨v, rfl⟩ := hq v
    obtain ⟨b, rfl⟩ := hq b
    have hzero (x : V) : q x = 0 := by
      change x ∈ q.ker
      rw [ht]
      trivial
    exact hvw ((hzero v).trans (hzero b).symm)
  obtain ⟨_, _, ⟨fZ⟩, _⟩ := kpAdjacentRelativeJacquet_of_proper_subrepresentation hd σ D hn
    k hk hgeo hstages A hA hCus hne j.range hr0 hr1
  obtain ⟨_, _, _, ⟨fL⟩⟩ := kpAdjacentRelativeJacquet_of_proper_subrepresentation hd σ D hn
    k hk hgeo hstages A hA hCus hne q.ker hk0 hk1
  let eZ' : Z ≅ (V).subrepresentation j.range := SmoothRep.mkIso eZ
  let eL' : (V).quotient q.ker ≅ L := SmoothRep.mkIso eL
  exact ⟨⟨(SmoothRep.equivOfIso ((R).mapIso eZ')).trans fZ⟩,
    ⟨(SmoothRep.equivOfIso ((R).mapIso eL'.symm)).trans fL⟩⟩

end Langlands.KazhdanPatterson
