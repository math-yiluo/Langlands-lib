import Langlands.Covering.KazhdanPatterson.KPUniformWords
import Langlands.Covering.KazhdanPatterson.KPUniformAdjacentCoarseFiltration
import Langlands.Covering.KazhdanPatterson.KPLeviInductionCounit
import Langlands.Covering.KazhdanPatterson.KPLeviJacquetEigenspace
import Langlands.Covering.KazhdanPatterson.KPUniformRankOneJacquet
import Langlands.Representation.CuspidalSupport.AdjacentFactorComparison
import Langlands.Representation.Derivative.LevelCalculus

/-! # Closure of the Jacquet words of a subrepresentation under correcting adjacent descents -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General CentralEigenspaceSplitting
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open SegmentFullJacquet (adjacentSwap)
open Polynomial

attribute [local instance] trivialCoefficientAction

universe u

section Helpers

variable {k : Type*} [Field k] {G : Type*} [Group G] {V V' W : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {ρ' : Representation k G V'} {τ : Representation k G W}

/-- An intertwiner maps each eigenspace of a central element into the same eigenspace. -/
def eigenSubrepMap (φ : ρ.IntertwiningMap ρ') (z : G) (hz : ∀ g, z * g = g * z) (a : k) :
    (eigenSubrep ρ z hz a).toRepresentation.IntertwiningMap
      (eigenSubrep ρ' z hz a).toRepresentation where
  toLinearMap := φ.toLinearMap.restrict fun v hv => by
    refine Module.End.mem_eigenspace_iff.mpr ?_
    change ρ' z (φ v) = a • φ v
    rw [← φ.isIntertwining, (Module.End.mem_eigenspace_iff.mp hv), map_smul]
  isIntertwining' g := by
    ext v
    change φ (ρ g v.val) = ρ' g (φ v.val)
    exact φ.isIntertwining _ _ g v.val

theorem eigenSubrepMap_injective (φ : ρ.IntertwiningMap ρ') (hφ : Function.Injective φ) (z : G)
    (hz : ∀ g, z * g = g * z) (a : k) : Function.Injective (eigenSubrepMap φ z hz a) :=
  by
    intro v w h
    apply Subtype.ext
    apply hφ
    exact congrArg Subtype.val h

/-- An intertwiner from a representation on which `z` acts by `a` lands in the `a`-eigenspace. -/
def eigenSubrepCodRestrict (ψ : τ.IntertwiningMap ρ) (z : G) (hz : ∀ g, z * g = g * z) (a : k)
    (ha : ∀ w, τ z w = a • w) : τ.IntertwiningMap (eigenSubrep ρ z hz a).toRepresentation where
  toLinearMap := ψ.toLinearMap.codRestrict _ fun w => by
    refine Module.End.mem_eigenspace_iff.mpr ?_
    change ρ z (ψ w) = a • ψ w
    rw [← ψ.isIntertwining, ha, map_smul]
  isIntertwining' g := by
    ext w
    change ψ (τ g w) = ρ g (ψ w)
    exact ψ.isIntertwining _ _ g w

theorem eigenSubrepCodRestrict_injective (ψ : τ.IntertwiningMap ρ) (z : G)
    (hz : ∀ g, z * g = g * z) (a : k) (ha : ∀ w, τ z w = a • w) (hψ : Function.Injective ψ) :
    Function.Injective (eigenSubrepCodRestrict ψ z hz a ha) :=
  by
    intro v w h
    apply hψ
    exact congrArg Subtype.val h

/-- A nonzero eigenvector in a representation filtered by pieces with scalars `c i` has one of
these scalars as eigenvalue. -/
theorem exists_scalar_eq_of_eigenvector {A : Rep.{_} k G} {n : ℕ} (s : ObjectRepFiltration A n)
    (z : G) (c : Fin n → k) (hgr : ∀ i v, (s.gradedRepresentation i).ρ z v = c i • v)
    (w : A) (hw : w ≠ 0) (a : k) (hwa : A.ρ z w = a • w) : ∃ i, c i = a := by
  have hnodal := aeval_nodal_eq_zero s z c hgr
  have h := LinearMap.congr_fun hnodal w
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul hwa, LinearMap.zero_apply] at h
  have hev := (smul_eq_zero.mp h).resolve_right hw
  rw [Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at hev
  obtain ⟨i, -, hi⟩ := hev
  exact ⟨i, (sub_eq_zero.mp hi).symm⟩

end Helpers

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

variable {k : ℕ} (hk : k + 1 < m)

local notation "J" => BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.adjacentMerge B k hk)
local notation "hIJ" => kpUniform_roots_subset_adjacentMerge hd hk

set_option maxHeartbeats 1500000 in
/-- A cuspidal representation of the uniform covered Levi embeds in the relative Jacquet module
of its induction to an adjacent merge, provided a central element separates it from its
transposed word. -/
theorem kpAdjacentInduction_isSubrepresentation_jacquet
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hCus : IsKPStandardCuspidal σ D hn I X)
    (z : kpStandardLevi σ I) (hz : ∀ g, z * g = g * z) (a b : ℂ) (hab : a ≠ b)
    (ha : letI := D.topology; ∀ v, X.representation z v = a • v)
    (hb : letI := D.topology; letI := D.isTopologicalGroup;
      ∀ v, (kpAdjacentSwappedWord hd σ D k hk X).representation z v = b • v) :
    letI := D.topology
    SmoothRep.IsSubrepresentation X
      ((kpLeviJacquet σ D hn hIJ).obj ((kpLeviInduction σ D hn hIJ).obj X)) := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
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
  have hother : ∀ x : Fin 2, x ≠ e2 0 → x = e2 1 := by
    intro x hx
    obtain ⟨y, rfl⟩ := e2.surjective x
    fin_cases y
    · exact absurd rfl hx
    · rfl
  let c : Fin 2 → ℂ := fun i => if i = e2 0 then a else b
  have hc : Function.Injective c := by
    intro i i' h
    by_cases hi : i = e2 0 <;> by_cases hi' : i' = e2 0
    · rw [hi, hi']
    · rw [show c i = a by simp [c, hi], show c i' = b by simp [c, hi']] at h
      exact absurd h hab
    · rw [show c i = b by simp [c, hi], show c i' = a by simp [c, hi']] at h
      exact absurd h.symm hab
    · rw [hother i hi, hother i' hi']
  have hgr : ∀ i v, (s.gradedRepresentation i).ρ z v = c i • v := by
    intro i v
    by_cases hi : i = e2 0
    · subst hi
      rw [show c (e2 0) = a by simp [c]]
      exact apply_eq_smul_of_equiv φ0 z a ha v
    · have hi1 := hother i hi
      rw [show c i = b by simp [c, hi]]
      subst hi1
      exact apply_eq_smul_of_equiv φ1 z b hb v
  let ψ := eigenEquivGraded s z hz c hc hgr (e2 0)
  refine ⟨SmoothRep.ofHom ((subrepInclusion _).comp
    (ψ.symm.toIntertwiningMap.comp φ0.symm.toIntertwiningMap)), ?_⟩
  exact Subtype.val_injective.comp (ψ.symm.toLinearEquiv.injective.comp
    φ0.symm.toLinearEquiv.injective)

set_option maxHeartbeats 4000000 in
/-- Closure under correcting an adjacent descent. Let `Y` embed in the induction of a cuspidal
representation `A` of the uniform covered Levi. If the word `e * s_k`, with `e(k) < e(k+1)`,
occurs in the uniform Jacquet module of `Y`, so does the word `e`. A central element of the
uniform Levi separating all words and an element `y` of it, central in the adjacent merge and
separating words up to the transposition `s_k`, make the eigenspaces available. -/
theorem kpUniformWord_occurs_of_adjacent_descent
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : letI := D.topology; A.IsIrreducible) (hCus : IsKPStandardCuspidal σ D hn I A)
    (z : kpStandardLevi σ I) (hz : ∀ g, z * g = g * z)
    (f : Equiv.Perm (Fin m) → ℂ) (hf : Function.Injective f)
    (hfz : letI := D.topology; ∀ e v, (kpUniformWord hd σ D A e).representation z v = f e • v)
    (y : kpStandardLevi σ I)
    (hy : ∀ g : kpStandardLevi σ J, Subgroup.inclusion (kpStandardLevi_mono σ hIJ) y * g =
      g * Subgroup.inclusion (kpStandardLevi_mono σ hIJ) y)
    (gk : Equiv.Perm (Fin m) → ℂ)
    (hgy : letI := D.topology; ∀ e v, (kpUniformWord hd σ D A e).representation y v = gk e • v)
    (hgswap : ∀ e, gk (e * adjacentSwap k hk) = gk e)
    (hgsep : ∀ e e', gk e = gk e' → e' = e ∨ e' = e * adjacentSwap k hk)
    (Y : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (j : letI := D.topology; Y ⟶ (kpLeviInduction σ D hn (Finset.subset_univ I)).obj A)
    (hj : letI := D.topology; Function.Injective (SmoothRep.hom j))
    (e : Equiv.Perm (Fin m)) (hinc : e ⟨k, by omega⟩ < e ⟨k + 1, hk⟩)
    (hocc : letI := D.topology; SmoothRep.IsSubrepresentation
      (kpUniformWord hd σ D A (e * adjacentSwap k hk))
      ((kpLeviJacquet σ D hn (Finset.subset_univ I)).obj Y)) :
    letI := D.topology
    SmoothRep.IsSubrepresentation (kpUniformWord hd σ D A e)
      ((kpLeviJacquet σ D hn (Finset.subset_univ I)).obj Y) := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have hes : e * adjacentSwap k hk ≠ e := by
    intro h
    have h' := congrArg (fun p : Equiv.Perm (Fin m) => p ⟨k, by omega⟩) h
    simp only [adjacentSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h'
    have := congrArg Fin.val (e.injective h')
    simp at this
  let P := (kpLeviInduction σ D hn (Finset.subset_univ I)).obj A
  let RJ := kpLeviJacquet σ D hn (Finset.subset_univ J)
  let RIJ := kpLeviJacquet σ D hn hIJ
  let yJ : kpStandardLevi σ J := Subgroup.inclusion (kpStandardLevi_mono σ hIJ) y
  have hyI : ∀ g : kpStandardLevi σ I, y * g = g * y := fun g => Subtype.ext
    (congrArg (fun x : kpStandardLevi σ J => (x : σ.Extension))
      (hy (Subgroup.inclusion (kpStandardLevi_mono σ hIJ) g)))
  -- the coarse filtration of the Jacquet module of the induction
  obtain ⟨l, t, ε, hεinj, hεinc, hgr⟩ := kpUniformAdjacentMergeFiltration hd σ D hn hk A hCus
  let c : Fin l → ℂ := fun i => gk (ε i)
  have hc : Function.Injective c := by
    intro i i' hii'
    rcases hgsep (ε i) (ε i') hii' with h | h
    · exact hεinj h.symm
    · exfalso
      have h1 := hεinc i'
      rw [h] at h1
      simp only [adjacentSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right] at h1
      exact lt_asymm h1 (hεinc i)
  have htgr : ∀ i v, (t.gradedRepresentation i).ρ yJ v = c i • v := by
    intro i v
    obtain ⟨φ⟩ := hgr i
    exact apply_eq_smul_of_equiv (SmoothRep.equivOfIso φ) yJ (c i)
      (kpLeviInduction_smul_of_commute σ D hn hIJ _ y hy (c i) (hgy (ε i))) v
  -- transitivity of Jacquet restriction
  obtain ⟨st⟩ := (kpLeviParabolicStages F (m * d) n σ D hn).1 I J Finset.univ hIJ
    (Finset.subset_univ J)
  let eY : (RIJ.obj (RJ.obj Y)).representation.Equiv
      ((kpLeviJacquet σ D hn (Finset.subset_univ I)).obj Y).representation :=
    SmoothRep.equivOfIso (st.app Y)
  -- the swapped word lies in the `y`-eigenspace
  obtain ⟨φq, hφq⟩ := hocc
  let a := gk e
  have hqa : ∀ v, (kpUniformWord hd σ D A (e * adjacentSwap k hk)).representation y v = a • v :=
    fun v => (hgy _ v).trans (by rw [hgswap])
  let EY := eigenSubrep (RIJ.obj (RJ.obj Y)).representation y hyI a
  let κq := eigenSubrepCodRestrict (eY.symm.toIntertwiningMap.comp (SmoothRep.hom φq)) y hyI a hqa
  have hκq : Function.Injective κq := eigenSubrepCodRestrict_injective _ y hyI a hqa
    (eY.symm.toLinearEquiv.injective.comp hφq)
  let XY := (RJ.obj Y).subrepresentation (eigenSubrep (RJ.obj Y).representation yJ hy a)
  let eI := SmoothRep.equivOfIso (kpLeviJacquet_eigenspaceIso σ D hn hIJ (RJ.obj Y) y hy a)
  let χq := eI.symm.toIntertwiningMap.comp κq
  have hχq : Function.Injective χq := eI.symm.toLinearEquiv.injective.comp hκq
  -- the eigenspace of the coarse Jacquet module of `Y` is nonzero
  have hWq : Nontrivial (kpUniformWord hd σ D A (e * adjacentSwap k hk)) :=
    Classification.SegmentHeadSupport.nontrivial_of_isIrreducible
      (kpUniformWord_isIrreducible hd σ D A hA _)
  have hRXY : Nontrivial (RIJ.obj XY) := hχq.nontrivial
  have hXY : Nontrivial XY := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have := ExactFunctorIrreducibility.obj_subsingleton RIJ (kpLeviJacquet_isExact σ D hn hIJ) XY
    exact (not_nontrivial_iff_subsingleton.mpr this) hRXY
  have hXY' : Nontrivial (eigenSubrep (RJ.obj Y).representation yJ hy a).toSubmodule := hXY
  obtain ⟨u, hu⟩ := exists_ne (0 : (eigenSubrep (RJ.obj Y).representation yJ hy a).toSubmodule)
  let ιJ := SmoothRep.hom (RJ.map j)
  have hιJ : Function.Injective ιJ := Derivative.LevelCalculus.map_injective_of_exact
    (kpLeviJacquet_isExact σ D hn (Finset.subset_univ J)) j hj
  have hu0 : (u : (RJ.obj Y)) ≠ 0 := fun h => hu (Subtype.ext h)
  have hu' : ιJ u ≠ 0 := fun h => hu0 (hιJ (h.trans (map_zero ιJ).symm))
  have hua : (RJ.obj P).representation yJ (ιJ u) = a • ιJ u := by
    rw [← ιJ.isIntertwining, Module.End.mem_eigenspace_iff.mp u.property, map_smul]
  obtain ⟨i₀, hi₀⟩ := exists_scalar_eq_of_eigenvector t yJ c htgr _ hu' a hua
  have hεi₀ : ε i₀ = e := by
    rcases hgsep e (ε i₀) hi₀.symm with h | h
    · exact h
    · exfalso
      have h1 := hεinc i₀
      rw [h] at h1
      simp only [adjacentSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right] at h1
      exact lt_asymm h1 hinc
  -- the eigenspace embeds in the relative induction of the word `e`
  obtain ⟨φ₀⟩ := hgr i₀
  have key : ∃ κ : (eigenSubrep (RJ.obj Y).representation yJ hy (c i₀)).toRepresentation.IntertwiningMap
      ((kpLeviInduction σ D hn hIJ).obj (kpUniformWord hd σ D A (ε i₀))).representation,
      Function.Injective κ :=
    ⟨(SmoothRep.equivOfIso φ₀).toIntertwiningMap.comp
      ((eigenEquivGraded t yJ hy c hc htgr i₀).toIntertwiningMap.comp
        (eigenSubrepMap ιJ yJ hy (c i₀))),
      (SmoothRep.equivOfIso φ₀).toLinearEquiv.injective.comp
        ((eigenEquivGraded t yJ hy c hc htgr i₀).toLinearEquiv.injective.comp
          (eigenSubrepMap_injective ιJ hιJ yJ hy (c i₀)))⟩
  rw [hi₀, hεi₀] at key
  obtain ⟨κ, hκ⟩ := key
  let V := (kpLeviInduction σ D hn hIJ).obj (kpUniformWord hd σ D A e)
  -- the swapped word occurs in the relative Jacquet module of the image
  have hWe := kpUniformWord_isIrreducible hd σ D A hA e
  have hCe := kpUniformWord_isKPStandardCuspidal hd σ D hn A hCus e
  let sw := SmoothRep.equivOfIso (kpAdjacentSwappedWordIso hd σ D A k hk e)
  have hswz : ∀ v, (kpAdjacentSwappedWord hd σ D k hk (kpUniformWord hd σ D A e)).representation z v =
      f (e * adjacentSwap k hk) • v :=
    apply_eq_smul_of_equiv sw z _ (hfz _)
  have hne : IsEmpty (Representation.Equiv (kpUniformWord hd σ D A e).representation
      (kpAdjacentSwappedWord hd σ D k hk (kpUniformWord hd σ D A e)).representation) := by
    constructor
    intro φ
    have h1 := apply_eq_smul_of_equiv φ z _ hswz
    obtain ⟨v, hv⟩ := exists_ne_zero_of_isIrreducible hWe
    have h2 := (hfz e v).symm.trans (h1 v)
    exact hes (hf (smul_left_injective ℂ hv h2)).symm
  let eR := CuspidalSupport.injectionRangeEquiv V XY κ hκ
  let eRJ := SmoothRep.equivOfIso (RIJ.mapIso (SmoothRep.mkIso eR))
  have hOcc : SmoothRep.IsSubrepresentation
      (kpAdjacentSwappedWord hd σ D k hk (kpUniformWord hd σ D A e))
      (RIJ.obj (V.subrepresentation κ.range)) :=
    ⟨SmoothRep.ofHom (eRJ.toIntertwiningMap.comp (χq.comp sw.toIntertwiningMap)),
      eRJ.toLinearEquiv.injective.comp (hχq.comp sw.toLinearEquiv.injective)⟩
  have hS := kpAdjacentRelativeJacquet_subrepresentation_eq_top hd σ D hn k hk
    kpLeviCuspidalGeometricLemma kpLeviParabolicStages (kpUniformWord hd σ D A e) hWe hCe hne
    κ.range hOcc
  have hκs : Function.Surjective κ := by
    intro v
    have hv : v ∈ κ.range := by
      rw [hS]
      exact mem_top v
    exact (Representation.IntertwiningMap.mem_range _ _ κ v).mp hv
  let eXV : XY.representation.Equiv V.representation := κ.ofBijective ⟨hκ, hκs⟩
  -- the word `e` occurs in the relative Jacquet module of the induction
  obtain ⟨ψe, hψe⟩ := kpAdjacentInduction_isSubrepresentation_jacquet hd σ D hn hk
    (kpUniformWord hd σ D A e) hCe z hz (f e) (f (e * adjacentSwap k hk))
    (fun h => hes (hf h).symm) (hfz e) hswz
  let eV := SmoothRep.equivOfIso (RIJ.mapIso (SmoothRep.mkIso eXV).symm)
  refine ⟨SmoothRep.ofHom (eY.toIntertwiningMap.comp ((subrepInclusion EY).comp
    (eI.toIntertwiningMap.comp (eV.toIntertwiningMap.comp (SmoothRep.hom ψe))))), ?_⟩
  exact eY.toLinearEquiv.injective.comp (Subtype.val_injective.comp
    (eI.toLinearEquiv.injective.comp (eV.toLinearEquiv.injective.comp hψe)))

end Langlands.KazhdanPatterson
