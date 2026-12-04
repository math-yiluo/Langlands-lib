import Langlands.Covering.KazhdanPatterson.KPUniformSocleClosure
import Langlands.Representation.Classification.ArtinianSocleEmbedding
import Langlands.Representation.Filtration.CentralEigenspaceQuotient
import Langlands.Representation.Derivative.GeneralLinearDerivativeFiniteLengthProof
import Langlands.Representation.CompactCoefficient.CentralCharacterQuotient
import Langlands.Representation.Classification.SegmentHeadSupportGeneric

/-! # The strong socle of a uniform cuspidal induction has no adjacent transposition word -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General CentralEigenspaceSplitting
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open SegmentFullJacquet (adjacentSwap)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem uniform_size : ∀ i : Fin (kpRootShape (m * d) I).length,
    (kpRootShape (m * d) I).size i = d := by
  rw [kpRootShape_leviRootSubsetEquiv]
  exact fun _ => rfl

set_option maxHeartbeats 1500000 in
/-- The induction of a cuspidal representation from the uniform covered Levi has finite length. -/
theorem kpUniformInduction_hasFiniteLength
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : letI := D.topology; A.IsIrreducible) (hCus : IsKPStandardCuspidal σ D hn I A) :
    letI := D.topology
    ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj A).HasFiniteLength := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let P := (kpLeviInduction σ D hn (Finset.subset_univ I)).obj A
  obtain ⟨l, s, ρ, hs⟩ :=
    kpUniformSelfJacquetFullFiltration hd σ D hn kpLeviCuspidalGeometricLemma A hCus
  have hsimple : s.HasSimpleFactors := by
    intro i
    obtain ⟨φ⟩ := hs i
    exact (isIrreducible_iff_of_equiv (SmoothRep.equivOfIso φ)).mpr
      (kpUniformWord_isIrreducible hd σ D A hA (ρ i))
  have hb : repLength ((kpLeviJacquet σ D hn (Finset.subset_univ I)).obj P).representation ≤
      (l : ℕ∞) := (repLength_eq_of_hasSimpleFactors s hsimple).le
  have hX : SmoothRep.IsSubquotient P ((kpLeviJacquet σ D hn
      (Finset.Subset.rfl : (Finset.univ : Finset (Fin (m * d - 1))) ⊆ Finset.univ)).obj
      ((kpLeviInduction σ D hn ((Finset.subset_univ I).trans Finset.Subset.rfl)).obj A)) :=
    (Classification.SegmentHeadSupport.isSubquotient_refl P).of_iso_right
      (kpLeviJacquet_identityIso σ D hn Finset.univ P).symm
  have h := kpUniformJacquet_repLength_le σ D hn kpLeviCuspidalGeometricLemma
    kpLeviParabolicStages I Finset.univ Finset.univ (Finset.subset_univ I) Finset.Subset.rfl hd
    (uniform_size hd) A hCus P hX l hb
  exact (Derivative.hasFiniteLength_iff_repLength_ne_top P).mpr
    (ne_top_of_le_ne_top (ENat.natCast_ne_top l) h)

variable {k : ℕ} (hk : k + 1 < m)

local notation "J" => BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.adjacentMerge B k hk)
local notation "hIJ" => kpUniform_roots_subset_adjacentMerge hd hk

set_option maxHeartbeats 1500000 in
/-- The relative Jacquet module of the induction of an irreducible cuspidal representation to an
adjacent merge has length two. -/
theorem kpAdjacentInduction_jacquet_repLength
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hX : letI := D.topology; X.IsIrreducible) (hCus : IsKPStandardCuspidal σ D hn I X) :
    letI := D.topology
    repLength ((kpLeviJacquet σ D hn hIJ).obj ((kpLeviInduction σ D hn hIJ).obj X)).representation
      = 2 := by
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
  have hsimple : s.HasSimpleFactors := by
    intro i
    by_cases hi : i = e2 0
    · subst hi
      exact (isIrreducible_iff_of_equiv φ0).mpr hX
    · rw [hother i hi]
      exact (isIrreducible_iff_of_equiv φ1).mpr
        ((isIrreducible_conjugationFunctor_obj_iff _ _ X).mpr hX)
  exact repLength_eq_of_hasSimpleFactors s hsimple

set_option maxHeartbeats 4000000 in
/-- Exclusion of the adjacent transposition word. Let `Z` be the strong socle of the induction of
an irreducible cuspidal representation `A` of the uniform covered Levi, and suppose the relative
induction of `A` to the `k`th adjacent merge is reducible. Then the word of the transposition
`s_k` does not occur in the uniform Jacquet module of `Z`. The socle embeds in the induction of
the proper subrepresentation of the relative induction; the first-adjunction counit identifies
the relevant coarse eigenspace with the relative induction, so the Jacquet module of the socle
on that eigenspace lies in the Jacquet module of the proper subrepresentation, which is `A`. -/
theorem kpUniformSocle_not_occurs_adjacentSwap
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : letI := D.topology; A.IsIrreducible) (hCus : IsKPStandardCuspidal σ D hn I A)
    (z : kpStandardLevi σ I)
    (f : Equiv.Perm (Fin m) → ℂ) (hf : Function.Injective f)
    (hfz : letI := D.topology; ∀ e v, (kpUniformWord hd σ D A e).representation z v = f e • v)
    (y : kpStandardLevi σ I)
    (hy : ∀ g : kpStandardLevi σ J, Subgroup.inclusion (kpStandardLevi_mono σ hIJ) y * g =
      g * Subgroup.inclusion (kpStandardLevi_mono σ hIJ) y)
    (gk : Equiv.Perm (Fin m) → ℂ)
    (hgy : letI := D.topology; ∀ e v, (kpUniformWord hd σ D A e).representation y v = gk e • v)
    (hgswap : ∀ e, gk (e * adjacentSwap k hk) = gk e)
    (hgsep : ∀ e e', gk e = gk e' → e' = e ∨ e' = e * adjacentSwap k hk)
    (hred : letI := D.topology; ¬ ((kpLeviInduction σ D hn hIJ).obj A).IsIrreducible)
    (Z : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (hZ : letI := D.topology; Classification.IsIrreducibleSocle
      ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj A).representation Z.representation) :
    letI := D.topology
    ¬ SmoothRep.IsSubrepresentation (kpUniformWord hd σ D A (adjacentSwap k hk))
      ((kpLeviJacquet σ D hn (Finset.subset_univ I)).obj Z) := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  rintro ⟨φs, hφs⟩
  let sk := adjacentSwap k hk
  have hsk1 : sk ≠ 1 := by
    intro h
    have he := congrArg (fun q : Equiv.Perm (Fin m) => q ⟨k, by omega⟩) h
    simp only [sk, adjacentSwap, Equiv.swap_apply_left, Equiv.Perm.one_apply] at he
    have := congrArg Fin.val he
    simp at this
  let P := (kpLeviInduction σ D hn (Finset.subset_univ I)).obj A
  let Vk := (kpLeviInduction σ D hn hIJ).obj A
  let RJ := kpLeviJacquet σ D hn (Finset.subset_univ J)
  let RIJ := kpLeviJacquet σ D hn hIJ
  let IndJU := kpLeviInduction σ D hn (Finset.subset_univ J)
  let adj := kpLeviFirstAdjunction σ D hn (Finset.subset_univ J)
  let yJ : kpStandardLevi σ J := Subgroup.inclusion (kpStandardLevi_mono σ hIJ) y
  have hyI : ∀ g : kpStandardLevi σ I, y * g = g * y := fun g => Subtype.ext
    (congrArg (fun x : kpStandardLevi σ J => (x : σ.Extension))
      (hy (Subgroup.inclusion (kpStandardLevi_mono σ hIJ) g)))
  -- scalars on `A`
  let eA1 := SmoothRep.equivOfIso (kpUniformWordOneIso hd σ D A)
  have hzA : ∀ v, A.representation z v = f 1 • v :=
    apply_eq_smul_of_equiv eA1.symm z (f 1) (hfz 1)
  have hyA : ∀ v, A.representation y v = gk 1 • v :=
    apply_eq_smul_of_equiv eA1.symm y (gk 1) (hgy 1)
  have hyV : ∀ v, Vk.representation yJ v = gk 1 • v :=
    kpLeviInduction_smul_of_commute σ D hn hIJ A y hy (gk 1) hyA
  -- the transposed word of `A`
  have hne : IsEmpty (Representation.Equiv A.representation
      (kpAdjacentSwappedWord hd σ D k hk A).representation) := by
    constructor
    intro φ
    let c1 : kpAdjacentSwappedWord hd σ D k hk (kpUniformWord hd σ D A 1) ≅
        kpAdjacentSwappedWord hd σ D k hk A :=
      (conjugationFunctor (kpUniformPermutationLift hd σ ((B).adjacentSwap k hk))
        (kpUniformAdjacentSwap_normalizes hd σ k hk)).mapIso (kpUniformWordOneIso hd σ D A)
    let c2 := SmoothRep.equivOfIso ((kpAdjacentSwappedWordIso hd σ D A k hk 1).symm ≪≫ c1)
    have h1 : ∀ v, (kpAdjacentSwappedWord hd σ D k hk A).representation z v =
        f (1 * adjacentSwap k hk) • v :=
      apply_eq_smul_of_equiv c2.symm z _ (hfz _)
    have h2 := apply_eq_smul_of_equiv φ z _ h1
    obtain ⟨v, hv⟩ := exists_ne_zero_of_isIrreducible hA
    have h3 := (hzA v).symm.trans (h2 v)
    have h4 := hf (smul_left_injective ℂ hv h3)
    rw [one_mul] at h4
    exact hsk1 h4.symm
  -- nontriviality
  have hAnt : Nontrivial A := Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hA
  have hVnt : Nontrivial Vk := by
    have hR : Nontrivial (RIJ.obj Vk) := @Function.Surjective.nontrivial _ _ hAnt _
      (kpLeviFirstAdjunction_counit_surjective σ D hn hIJ A)
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have := ExactFunctorIrreducibility.obj_subsingleton RIJ (kpLeviJacquet_isExact σ D hn hIJ) Vk
    exact (not_nontrivial_iff_subsingleton.mpr this) hR
  -- a proper nonzero subrepresentation of the relative induction
  obtain ⟨S₀, hS0, hS1⟩ : ∃ S₀ : Subrepresentation Vk.representation, S₀ ≠ ⊥ ∧ S₀ ≠ ⊤ := by
    by_contra h
    push Not at h
    apply hred
    have hbt : (⊥ : Subrepresentation Vk.representation) ≠ ⊤ := by
      intro hbt
      obtain ⟨v, hv⟩ := exists_ne (0 : Vk)
      have hmem : v ∈ (⊥ : Subrepresentation Vk.representation) := by
        rw [hbt]
        exact mem_top v
      exact hv (mem_bot_iff.mp hmem)
    exact { toNontrivial := ⟨⟨⊥, ⊤, hbt⟩⟩
            eq_bot_or_eq_top := fun S => (em (S = ⊥)).imp_right (h S) }
  let S₀' := Vk.subrepresentation S₀
  let ι₀ : S₀' ⟶ Vk := SmoothRep.subtype Vk S₀
  have hι₀ : Function.Injective (SmoothRep.hom ι₀) := SmoothRep.subtype_injective Vk S₀
  have hS₀nt : Nontrivial S₀' := by
    have hS : S₀.toSubmodule ≠ ⊥ := fun h => hS0 (Subrepresentation.toSubmodule_injective h)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    have hnt : Nontrivial S₀.toSubmodule := ⟨⟨⟨v, hv⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
    exact hnt
  -- the relative Jacquet module of the proper subrepresentation is `A`
  obtain ⟨-, -, ⟨eS⟩, -⟩ := kpAdjacentRelativeJacquet_of_proper_subrepresentation hd σ D hn k hk
    kpLeviCuspidalGeometricLemma kpLeviParabolicStages A hA hCus hne S₀ hS0 hS1
  -- induction in stages and finite length
  obtain ⟨stI⟩ := (kpLeviParabolicStages F (m * d) n σ D hn).2 I J Finset.univ hIJ
    (Finset.subset_univ J)
  let sI : IndJU.obj Vk ≅ P := stI.app A
  have hIndJ := kpLeviInduction_mapsShortExactIntertwiners σ D hn (Finset.subset_univ J)
    ((kpLeviParabolicGeometry F (m * d) n σ D hn).2.2.1 J Finset.univ (Finset.subset_univ J))
  let i₁ : IndJU.obj S₀' ⟶ P := IndJU.map ι₀ ≫ sI.hom
  have hi₁ : Function.Injective (SmoothRep.hom i₁) := by
    rw [SmoothRep.hom_comp]
    exact (SmoothRep.hom_hom_injective sI).comp
      (Derivative.LevelCalculus.map_injective_of_exact hIndJ ι₀ hι₀)
  have hPfin := kpUniformInduction_hasFiniteLength hd σ D hn A hA hCus
  have hS₀fin : (IndJU.obj S₀').HasFiniteLength :=
    CentralCharacterQuotient.hasFiniteLength_of_injective hPfin i₁ hi₁
  have hIndnt : Nontrivial (IndJU.obj S₀') := by
    have hR : Nontrivial (RJ.obj (IndJU.obj S₀')) := @Function.Surjective.nontrivial _ _ hS₀nt _
      (kpLeviFirstAdjunction_counit_surjective σ D hn (Finset.subset_univ J) S₀')
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have := ExactFunctorIrreducibility.obj_subsingleton RJ
      (kpLeviJacquet_isExact σ D hn (Finset.subset_univ J)) (IndJU.obj S₀')
    exact (not_nontrivial_iff_subsingleton.mpr this) hR
  -- the socle embeds in the induction of the proper subrepresentation
  obtain ⟨jZ, hjZ⟩ := hZ.finiteLengthSubobjectEmbedding hS₀fin (SmoothRep.hom i₁) hi₁
  let jZ' : Z ⟶ IndJU.obj S₀' := SmoothRep.ofHom jZ
  let jP : Z ⟶ P := jZ' ≫ i₁
  have hjP : Function.Injective (SmoothRep.hom jP) := by
    rw [SmoothRep.hom_comp]
    exact hi₁.comp hjZ
  -- the coarse filtration and the counit on the identity eigenspace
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
  let εV := adj.counit.app Vk
  let q := SmoothRep.hom (RJ.map sI.inv ≫ εV)
  have hq : Function.Surjective q := by
    intro v
    obtain ⟨w, hw⟩ := kpLeviFirstAdjunction_counit_surjective σ D hn (Finset.subset_univ J) Vk v
    obtain ⟨x, hx⟩ := SmoothRep.hom_hom_surjective (RJ.mapIso sI.symm) w
    refine ⟨x, ?_⟩
    rw [← hw, ← hx]
    rfl
  have hid : Representation.IntertwiningMap.id Vk.representation ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : Vk)
    exact hv (LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap h) v)
  obtain ⟨i₁', hci, -⟩ := exists_eigenSubrep_not_le_ker t yJ hy c hc htgr q hq
    (Representation.IntertwiningMap.id Vk.representation) hid (gk 1) hyV
  have hε1 : ε i₁' = 1 := by
    rcases hgsep 1 (ε i₁') hci.symm with h | h
    · exact h
    · exfalso
      have h1 := hεinc i₁'
      rw [h] at h1
      simp only [adjacentSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Equiv.Perm.one_apply] at h1
      exact absurd (Fin.lt_def.mp h1) (by simp)
  have hlen : repLength (t.gradedRepresentation i₁').ρ = repLength Vk.representation := by
    obtain ⟨φ₁⟩ := hgr i₁'
    rw [hε1] at φ₁
    exact repLength_congr (SmoothRep.equivOfIso
      (φ₁ ≪≫ (kpLeviInduction σ D hn hIJ).mapIso (kpUniformWordOneIso hd σ D A)))
  have hVfin : repLength Vk.representation ≠ ⊤ := by
    have hX : SmoothRep.IsSubquotient Vk ((kpLeviJacquet σ D hn
        (Finset.Subset.rfl : J ⊆ J)).obj
        ((kpLeviInduction σ D hn ((hIJ).trans Finset.Subset.rfl)).obj A)) :=
      (Classification.SegmentHeadSupport.isSubquotient_refl Vk).of_iso_right
        (kpLeviJacquet_identityIso σ D hn J Vk).symm
    have h := kpUniformJacquet_repLength_le σ D hn kpLeviCuspidalGeometricLemma
      kpLeviParabolicStages I J J hIJ Finset.Subset.rfl hd (uniform_size hd) A hCus Vk hX 2
      (kpAdjacentInduction_jacquet_repLength hd σ D hn hk A hA hCus).le
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top 2) h
  have hτ : ∀ v, Vk.representation yJ v = c i₁' • v := fun v => (hyV v).trans (by rw [hci])
  let e₀ := equivOfSurjectiveCompEigenSubrepInclusion t yJ hy c hc htgr i₁' q hq hτ hlen hVfin
  have he₀ : Function.Injective (q.comp (subrepInclusion (eigenSubrep
      (RJ.obj P).representation yJ hy (c i₁')))) := e₀.toLinearEquiv.injective
  -- the counit maps the identity eigenspace of the socle into the proper subrepresentation
  let ε₀ := adj.counit.app S₀'
  have hnat : ε₀ ≫ ι₀ = RJ.map (IndJU.map ι₀) ≫ εV := (adj.counit.naturality ι₀).symm
  have h1 : jP ≫ sI.inv = jZ' ≫ IndJU.map ι₀ := by
    simp only [jP, i₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have heq : RJ.map jZ' ≫ ε₀ ≫ ι₀ = RJ.map jP ≫ RJ.map sI.inv ≫ εV :=
    calc RJ.map jZ' ≫ ε₀ ≫ ι₀ = RJ.map jZ' ≫ RJ.map (IndJU.map ι₀) ≫ εV := by rw [hnat]
      _ = RJ.map (jZ' ≫ IndJU.map ι₀) ≫ εV := by rw [Functor.map_comp, Category.assoc]
      _ = RJ.map (jP ≫ sI.inv) ≫ εV := by rw [h1]
      _ = RJ.map jP ≫ RJ.map sI.inv ≫ εV := by rw [Functor.map_comp, Category.assoc]
  let XZ := eigenSubrep (RJ.obj Z).representation yJ hy (gk 1)
  let θ : XZ.toRepresentation.IntertwiningMap S₀'.representation :=
    (SmoothRep.hom ε₀).comp ((SmoothRep.hom (RJ.map jZ')).comp (subrepInclusion XZ))
  have hιJP : Function.Injective (SmoothRep.hom (RJ.map jP)) :=
    Derivative.LevelCalculus.map_injective_of_exact
      (kpLeviJacquet_isExact σ D hn (Finset.subset_univ J)) jP hjP
  have hθ : Function.Injective θ := by
    intro x x₂ hx
    have hmem : ∀ w : XZ.toSubmodule, SmoothRep.hom (RJ.map jP) w.val ∈
        (eigenSubrep (RJ.obj P).representation yJ hy (c i₁')).toSubmodule := by
      intro w
      refine Module.End.mem_eigenspace_iff.mpr ?_
      rw [← (SmoothRep.hom (RJ.map jP)).isIntertwining,
        Module.End.mem_eigenspace_iff.mp w.property, map_smul, hci]
    have hcomp : ∀ w : XZ.toSubmodule, SmoothRep.hom ι₀ (θ w) =
        q (SmoothRep.hom (RJ.map jP) w.val) := fun w =>
      congrArg (fun φ => SmoothRep.hom φ w.val) heq
    have h2 := (hcomp x).symm.trans ((congrArg (SmoothRep.hom ι₀) hx).trans (hcomp x₂))
    have h3 : (⟨_, hmem x⟩ : (eigenSubrep (RJ.obj P).representation yJ hy (c i₁')).toSubmodule) =
        ⟨_, hmem x₂⟩ := he₀ h2
    exact Subtype.ext (hιJP (congrArg Subtype.val h3))
  -- the transposition word maps injectively to `A`
  obtain ⟨st⟩ := (kpLeviParabolicStages F (m * d) n σ D hn).1 I J Finset.univ hIJ
    (Finset.subset_univ J)
  let eZ : (RIJ.obj (RJ.obj Z)).representation.Equiv
      ((kpLeviJacquet σ D hn (Finset.subset_univ I)).obj Z).representation :=
    SmoothRep.equivOfIso (st.app Z)
  have hsa : ∀ v, (kpUniformWord hd σ D A sk).representation y v = gk 1 • v := by
    intro v
    have h := hgy sk v
    rwa [show gk sk = gk 1 by simpa using hgswap 1] at h
  let κs := eigenSubrepCodRestrict (eZ.symm.toIntertwiningMap.comp (SmoothRep.hom φs)) y hyI
    (gk 1) hsa
  have hκs : Function.Injective κs := eigenSubrepCodRestrict_injective _ y hyI _ hsa
    (eZ.symm.toLinearEquiv.injective.comp hφs)
  let eI := SmoothRep.equivOfIso (kpLeviJacquet_eigenspaceIso σ D hn hIJ (RJ.obj Z) y hy (gk 1))
  let θ' : (RJ.obj Z).subrepresentation XZ ⟶ S₀' := SmoothRep.ofHom θ
  have hθ' : Function.Injective (SmoothRep.hom (RIJ.map θ')) :=
    Derivative.LevelCalculus.map_injective_of_exact (kpLeviJacquet_isExact σ D hn hIJ) θ' hθ
  let ψ := eS.toIntertwiningMap.comp ((SmoothRep.hom (RIJ.map θ')).comp
    (eI.symm.toIntertwiningMap.comp κs))
  have hψ : Function.Injective ψ := eS.toLinearEquiv.injective.comp
    (hθ'.comp (eI.symm.toLinearEquiv.injective.comp hκs))
  obtain ⟨v, hv⟩ := exists_ne_zero_of_isIrreducible (kpUniformWord_isIrreducible hd σ D A hA sk)
  have hψv : ψ v ≠ 0 := fun h => hv (hψ (h.trans (map_zero ψ).symm))
  have h1 : A.representation z (ψ v) = f sk • ψ v := by
    rw [← ψ.isIntertwining, hfz, map_smul]
  have h2 := (hzA (ψ v)).symm.trans h1
  exact hsk1 (hf (smul_left_injective ℂ hψv h2)).symm

end Langlands.KazhdanPatterson
