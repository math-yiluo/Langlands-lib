import Langlands.Cohomology.OpenMayerVietoris
import Langlands.Topology.CompactIntervalSlicing
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Topology.Separation.Regular

/-! # Vanishing of cohomology near closed sets

Mayer–Vietoris gives a gluing criterion for cohomology classes that vanish after
restricting to neighborhoods of the two closed pieces.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Filter Opposite TopologicalSpace

namespace Langlands.Cohomology.OpenMayerVietoris

universe u

variable {X : TopCat.{u}} {R : Type u} [CommRing R] {F : TopCat.Sheaf (ModuleCat.{u} R) X}
  (I : InjectiveResolution F)

private def mvProdRestrict {A B A' B' : Opens X} (hA : A' ≤ A) (hB : B' ≤ B) :
    prodComplex I A B ⟶ prodComplex I A' B' where
  f n := ModuleCat.ofHom (((resC I hA).f n).hom.prodMap ((resC I hB).f n).hom)
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext
    (ConcreteCategory.congr_hom ((resC I hA).comm i j) x.1)
    (ConcreteCategory.congr_hom ((resC I hB).comm i j) x.2))

private def mvShortComplexRestrict {A B A' B' : Opens X} (hA : A' ≤ A) (hB : B' ≤ B) :
    mvShortComplex I A B ⟶ mvShortComplex I A' B' where
  τ₁ := resC I (sup_le_sup hA hB)
  τ₂ := mvProdRestrict I hA hB
  τ₃ := resC I (inf_le_inf hA hB)
  comm₁₂ := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => by
    refine Prod.ext ?_ ?_
    · change (resC I le_sup_left).f n ((resC I (sup_le_sup hA hB)).f n x) =
        (resC I hA).f n ((resC I le_sup_left).f n x)
      rw [resC_f_comp_apply, resC_f_comp_apply]
    · change (resC I le_sup_right).f n ((resC I (sup_le_sup hA hB)).f n x) =
        (resC I hB).f n ((resC I le_sup_right).f n x)
      rw [resC_f_comp_apply, resC_f_comp_apply])
  comm₂₃ := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => by
    change (resC I inf_le_left).f n ((resC I hA).f n x.1) -
        (resC I inf_le_right).f n ((resC I hB).f n x.2) =
      (resC I (inf_le_inf hA hB)).f n
        ((resC I inf_le_left).f n x.1 - (resC I inf_le_right).f n x.2)
    simp only [map_sub, resC_f_comp_apply])

/-- Naturality of the Mayer–Vietoris connecting morphism under shrinking the two opens. -/
theorem mvδ_restrict {A B A' B' : Opens X} (hA : A' ≤ A) (hB : B' ≤ B)
    (q : ℕ) (d : H I q (A ⊓ B)) :
    res I (q + 1) (sup_le_sup hA hB) (mvδ I A B q d) =
      mvδ I A' B' q (res I q (inf_le_inf hA hB) d) :=
  ConcreteCategory.congr_hom
    (HomologicalComplex.HomologySequence.δ_naturality (mvShortComplexRestrict I hA hB)
      (mvShortComplex_shortExact I A B) (mvShortComplex_shortExact I A' B') q (q + 1) rfl) d

/-- The class `c` vanishes after shrinking its domain to a neighborhood of `K`. -/
def CohomologyClassVanishesNear {q : ℕ} {U : Opens X} (c : H I q U) (K : Set X) : Prop :=
  ∃ (V : Opens X) (h : V ≤ U), K ⊆ (V : Set X) ∧ res I q h c = 0

/-- Every class in the given degree over a neighborhood of `K` vanishes after shrinking. -/
def CohomologyVanishesNear (q : ℕ) (K : Set X) : Prop :=
  ∀ (U : Opens X), K ⊆ (U : Set X) → ∀ c : H I q U, CohomologyClassVanishesNear I c K

/-- Positive-degree classes vanish near a single point. -/
theorem cohomologyVanishesNear_singleton (q : ℕ) (x : X) :
    CohomologyVanishesNear I (q + 1) {x} := by
  intro U hx c
  obtain ⟨V, hV, hxV, hz⟩ := exists_res_eq_zero I q c (hx (Set.mem_singleton x))
  exact ⟨V, hV, Set.singleton_subset_iff.mpr hxV, hz⟩

/-- Classes near the intersection split as differences of restrictions after shrinking the
two neighborhoods. -/
def CohomologySplitsNear (q : ℕ) (K L : Set X) : Prop :=
  ∀ (A B : Opens X), K ⊆ (A : Set X) → L ⊆ (B : Set X) →
      ∀ d : H I q (A ⊓ B), ∃ (A' B' : Opens X) (hA' : A' ≤ A) (hB' : B' ≤ B),
        K ⊆ (A' : Set X) ∧ L ⊆ (B' : Set X) ∧
        ∃ (a : H I q A') (b : H I q B'),
          res I q (inf_le_inf hA' hB') d = res I q inf_le_left a - res I q inf_le_right b

/-- A splitting for sections gives a splitting for their degree-zero cohomology classes. -/
theorem cohomologySplitsNear_zero_of_sections {K L : Set X}
    (hs : ∀ (A B : Opens X), K ⊆ (A : Set X) → L ⊆ (B : Set X) →
      ∀ s : F.obj.obj (op (A ⊓ B)), ∃ (A' B' : Opens X) (hA' : A' ≤ A) (hB' : B' ≤ B),
        K ⊆ (A' : Set X) ∧ L ⊆ (B' : Set X) ∧
        ∃ (a : F.obj.obj (op A')) (b : F.obj.obj (op B')),
          F.obj.map (homOfLE (inf_le_inf hA' hB')).op s =
            F.obj.map (homOfLE inf_le_left).op a - F.obj.map (homOfLE inf_le_right).op b) :
    CohomologySplitsNear I 0 K L := by
  intro A B hKA hLB d
  obtain ⟨s, rfl⟩ := (φ_bijective I (A ⊓ B)).2 d
  obtain ⟨A', B', hA', hB', hKA', hLB', a, b, hab⟩ := hs A B hKA hLB s
  refine ⟨A', B', hA', hB', hKA', hLB', φ I A' a, φ I B' b, ?_⟩
  simp only [φ_naturality, hab, map_sub]

/-- Splitting in the preceding degree allows two local vanishing witnesses for one class to
be glued. -/
theorem cohomologyClassVanishesNear_union (q : ℕ) {K L : Set X}
    {U : Opens X} {c : H I (q + 1) U}
    (hK : CohomologyClassVanishesNear I c K) (hL : CohomologyClassVanishesNear I c L)
    (hsplit : CohomologySplitsNear I q K L) :
    CohomologyClassVanishesNear I c (K ∪ L) := by
  obtain ⟨A, hA, hKA, hAc⟩ := hK
  obtain ⟨B, hB, hLB, hBc⟩ := hL
  let e := res I (q + 1) (sup_le hA hB) c
  have heA : res I (q + 1) le_sup_left e = 0 :=
    (res_comp_apply I (q + 1) (sup_le hA hB) le_sup_left c).trans hAc
  have heB : res I (q + 1) le_sup_right e = 0 :=
    (res_comp_apply I (q + 1) (sup_le hA hB) le_sup_right c).trans hBc
  obtain ⟨d, hd⟩ := exists_mvδ_eq I A B q e heA heB
  obtain ⟨A', B', hA', hB', hKA', hLB', a, b, hab⟩ := hsplit A B hKA hLB d
  refine ⟨A' ⊔ B', sup_le (hA'.trans hA) (hB'.trans hB), Set.union_subset
    (hKA'.trans le_sup_left) (hLB'.trans le_sup_right), ?_⟩
  change res I (q + 1) ((sup_le_sup hA' hB').trans (sup_le hA hB)) c = 0
  rw [← res_comp_apply I (q + 1) (sup_le hA hB) (sup_le_sup hA' hB'),
    show res I (q + 1) (sup_le hA hB) c = e from rfl, ← hd,
    mvδ_restrict I hA' hB', hab, mvδ_res_sub]

/-- Vanishing near two sets and splitting near their intersection imply vanishing near the
union. -/
theorem cohomologyVanishesNear_union (q : ℕ) {K L : Set X}
    (hK : CohomologyVanishesNear I (q + 1) K) (hL : CohomologyVanishesNear I (q + 1) L)
    (hsplit : CohomologySplitsNear I q K L) :
    CohomologyVanishesNear I (q + 1) (K ∪ L) := by
  intro U hU c
  exact cohomologyClassVanishesNear_union I q
    (hK U (Set.subset_union_left.trans hU) c) (hL U (Set.subset_union_right.trans hU) c) hsplit

private theorem exists_opens_inf_le [NormalSpace X] {K L : Set X}
    (hK : IsClosed K) (hL : IsClosed L) {A B W : Opens X}
    (hA : K ⊆ (A : Set X)) (hB : L ⊆ (B : Set X)) (hW : K ∩ L ⊆ (W : Set X)) :
    ∃ (A' B' : Opens X), A' ≤ A ∧ B' ≤ B ∧ K ⊆ (A' : Set X) ∧ L ⊆ (B' : Set X) ∧
      A' ⊓ B' ≤ W := by
  have hm := W.isOpen.mem_nhdsSet.mpr hW
  rw [hK.nhdsSet_inter_eq hL, Filter.mem_inf_iff_superset] at hm
  obtain ⟨S, hS, T, hT, hST⟩ := hm
  obtain ⟨S', hS'o, hKS', hS'S⟩ := mem_nhdsSet_iff_exists.mp hS
  obtain ⟨T', hT'o, hLT', hT'T⟩ := mem_nhdsSet_iff_exists.mp hT
  exact ⟨A ⊓ ⟨S', hS'o⟩, B ⊓ ⟨T', hT'o⟩, inf_le_left, inf_le_left,
    fun _ hx => ⟨hA hx, hKS' hx⟩, fun _ hx => ⟨hB hx, hLT' hx⟩,
    fun _ hx => hST ⟨hS'S hx.1.2, hT'T hx.2.2⟩⟩

/-- Vanishing near a closed intersection implies splitting, with both classes taken to be
zero. -/
theorem cohomologySplitsNear_of_inter [NormalSpace X] (q : ℕ) {K L : Set X}
    (hKc : IsClosed K) (hLc : IsClosed L)
    (hinter : CohomologyVanishesNear I q (K ∩ L)) :
    CohomologySplitsNear I q K L := by
  intro A B hA hB d
  obtain ⟨W, hW, hKW, hWd⟩ := hinter (A ⊓ B)
    (fun _ hx => ⟨hA hx.1, hB hx.2⟩) d
  obtain ⟨A', B', hA', hB', hKA', hLB', hW'⟩ := exists_opens_inf_le hKc hLc hA hB hKW
  refine ⟨A', B', hA', hB', hKA', hLB', 0, 0, ?_⟩
  rw [map_zero, map_zero, sub_zero]
  exact res_eq_zero_of_le I q hW hW' d hWd

/-- If cohomology vanishes near each closed set in degree `q + 1` and near the
intersection in degree `q`, it vanishes near the union in degree `q + 1`. -/
theorem cohomologyVanishesNear_union_of_inter [NormalSpace X] (q : ℕ) {K L : Set X}
    (hKc : IsClosed K) (hLc : IsClosed L)
    (hK : CohomologyVanishesNear I (q + 1) K) (hL : CohomologyVanishesNear I (q + 1) L)
    (hinter : CohomologyVanishesNear I q (K ∩ L)) :
    CohomologyVanishesNear I (q + 1) (K ∪ L) :=
  cohomologyVanishesNear_union I q hK hL (cohomologySplitsNear_of_inter I q hKc hLc hinter)

/-- Vanishing near the level sets of a compact interval slice extends to the whole slice
when splitting holds across each pair of adjacent slices. -/
theorem cohomologyVanishesNear_interval_of_splitting (q : ℕ)
    {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b)
    (hlevel : ∀ t ∈ Set.Icc a b, CohomologyVanishesNear I (q + 1) (K ∩ f ⁻¹' {t}))
    (hsplit : ∀ l t r, a ≤ l → l ≤ t → t ≤ r → r ≤ b →
      CohomologySplitsNear I q (K ∩ f ⁻¹' Set.Icc l t) (K ∩ f ⁻¹' Set.Icc t r)) :
    CohomologyVanishesNear I (q + 1) (K ∩ f ⁻¹' Set.Icc a b) := by
  intro U hU c
  apply Langlands.Topology.interval_of_local_and_adjacent
    (P := fun l r => CohomologyClassVanishesNear I c (K ∩ f ⁻¹' Set.Icc l r)) hab
  · intro t ht
    have hlevelU : K ∩ f ⁻¹' {t} ⊆ (U : Set X) := by
      intro x hx
      have he : f x = t := Set.mem_singleton_iff.mp hx.2
      exact hU ⟨hx.1, show f x ∈ Set.Icc a b from he.symm ▸ ht⟩
    obtain ⟨V, hVU, hlevelV, hV0⟩ := hlevel t ht U hlevelU c
    obtain ⟨u, v, hu, hv, hslabV⟩ :=
      Langlands.Topology.exists_interval_slice_subset hK V.isOpen hf hlevelV
    refine ⟨u, v, hu, hv, fun l r _ _ _ hul hrv => ⟨V, hVU, ?_, hV0⟩⟩
    exact fun _ hx => hslabV ⟨hx.1, (Set.Icc_subset_Icc hul hrv) hx.2⟩
  · intro l t r hl hlt htr hr hleft hright
    rw [← Set.Icc_union_Icc_eq_Icc hlt htr, Set.preimage_union, Set.inter_union_distrib_left]
    exact cohomologyClassVanishesNear_union I q hleft hright (hsplit l t r hl hlt htr hr)

/-- If cohomology vanishes near each fiber in degrees `q` and `q + 1`, then it vanishes
near the compact interval slice in degree `q + 1`. -/
theorem cohomologyVanishesNear_interval_of_levels [T2Space X] [NormalSpace X] (q : ℕ)
    {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b)
    (hprev : ∀ t ∈ Set.Icc a b, CohomologyVanishesNear I q (K ∩ f ⁻¹' {t}))
    (hlevel : ∀ t ∈ Set.Icc a b, CohomologyVanishesNear I (q + 1) (K ∩ f ⁻¹' {t})) :
    CohomologyVanishesNear I (q + 1) (K ∩ f ⁻¹' Set.Icc a b) := by
  apply cohomologyVanishesNear_interval_of_splitting I q hK hf hab hlevel
  intro l t r hl hlt htr hr
  apply cohomologySplitsNear_of_inter I q
    (hK.isClosed.inter (isClosed_Icc.preimage hf)) (hK.isClosed.inter (isClosed_Icc.preimage hf))
  rw [Set.inter_inter_inter_comm, Set.inter_self, ← Set.preimage_inter,
    Set.Icc_inter_Icc_eq_singleton hlt htr]
  exact hprev t ⟨hl.trans hlt, htr.trans hr⟩

end Langlands.Cohomology.OpenMayerVietoris
