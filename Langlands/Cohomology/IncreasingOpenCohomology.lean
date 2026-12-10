import Langlands.Cohomology.CompactNeighborhoodCohomology
import Langlands.Cohomology.Profinite.Comparison.FilteredHomology
import Langlands.Sheaf.CompactSoft
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Cohomology on a countable increasing union of opens

A class that restricts to zero on every open of an increasing cover vanishes if the
difference map on families of cohomology classes in the preceding degree is surjective.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Langlands.ProfiniteCohomology

namespace Langlands.Cohomology.OpenMayerVietoris

universe u

variable {X : TopCat.{u}} {R : Type u} [CommRing R] {F : TopCat.Sheaf (ModuleCat.{u} R) X}
  (I : InjectiveResolution F)

private theorem exists_glue_of_adjacent (A : ℕ → Opens X) (hA : Monotone A) (q : ℕ)
    (s : ∀ n, (sectionComplex I (A n)).X q)
    (hs : ∀ n, (resC I (hA (Nat.le_succ n))).f q (s (n + 1)) = s n) :
    ∃ t : (sectionComplex I (⨆ n, A n)).X q,
      ∀ n, (resC I (le_iSup A n)).f q t = s n := by
  have hr {m n : ℕ} (hmn : m ≤ n) : (resC I (hA hmn)).f q (s n) = s m := by
    induction n, hmn using Nat.le_induction with
    | base => rw [resC_refl, HomologicalComplex.id_f]; rfl
    | succ n hmn ih =>
      rw [← resC_f_comp_apply I q (hA (Nat.le_succ n)) (hA hmn), hs, ih]
  obtain ⟨t, ht, -⟩ := (I.cocomplex.X q).existsUnique_gluing A s (by
    intro m n
    change (resC I (inf_le_left : A m ⊓ A n ≤ A m)).f q (s m) =
      (resC I (inf_le_right : A m ⊓ A n ≤ A n)).f q (s n)
    rcases le_total m n with hmn | hnm
    · rw [← resC_f_comp_apply I q (hA hmn) (inf_le_left : A m ⊓ A n ≤ A m), hr hmn]
    · rw [← resC_f_comp_apply I q (hA hnm) (inf_le_right : A m ⊓ A n ≤ A n), hr hnm])
  exact ⟨t, ht⟩

/-- Injectivity of restriction to an increasing cover in degree `q + 1` follows from
surjectivity of the countable difference map in degree `q`. -/
theorem eq_zero_of_res_of_increasing (A : ℕ → Opens X) (hA : Monotone A) (q : ℕ)
    (hdiff : ∀ a : ∀ n, H I q (A n), ∃ b : ∀ n, H I q (A n),
      ∀ n, b n - res I q (hA (Nat.le_succ n)) (b (n + 1)) = a n)
    (c : H I (q + 1) (⨆ n, A n))
    (hc : ∀ n, res I (q + 1) (le_iSup A n) c = 0) : c = 0 := by
  classical
  let step (n : ℕ) : A n ≤ A (n + 1) := hA (Nat.le_succ n)
  let incl (n : ℕ) : A n ≤ ⨆ j, A j := le_iSup A n
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((sectionComplex I (⨆ n, A n)).homologyπ (q + 1))).1 inferInstance c
  let zk := (sectionComplex I (⨆ n, A n)).iCycles (q + 1) z
  have localPrim (n : ℕ) : ∃ s : (sectionComplex I (A n)).X q,
      (sectionComplex I (A n)).d q (q + 1) s = (resC I (incl n)).f (q + 1) zk := by
    let zn := HomologicalComplex.cyclesMap (resC I (incl n)) (q + 1) z
    have hn : (sectionComplex I (A n)).homologyπ (q + 1) zn = 0 :=
      (homologyMap_homologyπ_apply (resC I (incl n)) (q + 1) z).symm.trans (hc n)
    have h := homologyπ_eq_zero_iff (sectionComplex I (A n)) zn
    rw [CochainComplex.prev_nat_succ, iCycles_cyclesMap_apply] at h
    exact h.1 hn
  choose s hs using localPrim
  have cycleRep (n : ℕ) : ∃ v : (sectionComplex I (A n)).cycles q,
      (sectionComplex I (A n)).iCycles q v =
        s n - (resC I (step n)).f q (s (n + 1)) := by
    apply exists_iCycles_eq
    rw [CochainComplex.next, map_sub, ← hom_f_d_apply, hs, hs, resC_f_comp_apply, sub_self]
  choose v hv using cycleRep
  obtain ⟨b, hb⟩ := hdiff fun n => (sectionComplex I (A n)).homologyπ q (v n)
  have cycleLift (n : ℕ) : ∃ w : (sectionComplex I (A n)).cycles q,
      (sectionComplex I (A n)).homologyπ q w = b n :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance (b n)
  choose w hw using cycleLift
  let p := (ComplexShape.up ℕ).prev q
  let corrected (n : ℕ) : (sectionComplex I (A n)).X q :=
    s n - (sectionComplex I (A n)).iCycles q (w n)
  have hcorr (n : ℕ) :
      (sectionComplex I (A n)).d q (q + 1) (corrected n) = (resC I (incl n)).f (q + 1) zk := by
    simp only [corrected, map_sub, iCycles_d_apply, sub_zero, hs]
  have boundaryRep (n : ℕ) : ∃ u : (sectionComplex I (A n)).X p,
      (sectionComplex I (A n)).d p q u =
        corrected n - (resC I (step n)).f q (corrected (n + 1)) := by
    let w' := v n - (w n - HomologicalComplex.cyclesMap (resC I (step n)) q (w (n + 1)))
    have hw' : (sectionComplex I (A n)).homologyπ q w' = 0 := by
      rw [show w' = v n - (w n - HomologicalComplex.cyclesMap (resC I (step n)) q (w (n + 1)))
        from rfl, map_sub, map_sub, ← homologyMap_homologyπ_apply, hw, hw]
      exact sub_eq_zero.mpr (hb n).symm
    obtain ⟨u, hu⟩ := (homologyπ_eq_zero_iff (sectionComplex I (A n)) w').1 hw'
    refine ⟨u, hu.trans ?_⟩
    simp only [w', map_sub, hv, iCycles_cyclesMap_apply, corrected]
    abel
  choose u hu using boundaryRep
  have lift (n : ℕ) :
      Function.Surjective ((resC I (step n)).f p) := by
    have hfl : (I.cocomplex.X p).IsFlasque := CompactSoft.isFlasque_of_injective _
    exact (ModuleCat.epi_iff_surjective _).1 (hfl.epi (homOfLE (step n)).op)
  let t (n : ℕ) : (sectionComplex I (A n)).X p :=
    Nat.rec 0 (fun j t => (lift j (t - u j)).choose) n
  have ht (n : ℕ) : (resC I (step n)).f p (t (n + 1)) = t n - u n :=
    (lift n (t n - u n)).choose_spec
  let prim (n : ℕ) := corrected n - (sectionComplex I (A n)).d p q (t n)
  have hd (n : ℕ) :
      (sectionComplex I (A n)).d q (q + 1) (prim n) = (resC I (incl n)).f (q + 1) zk := by
    have hz : (sectionComplex I (A n)).d q (q + 1) ((sectionComplex I (A n)).d p q (t n)) = 0 :=
      ConcreteCategory.congr_hom ((sectionComplex I (A n)).d_comp_d p q (q + 1)) (t n)
    simp only [prim, map_sub, hz, sub_zero, hcorr]
  have hp (n : ℕ) : (resC I (step n)).f q (prim (n + 1)) = prim n := by
    simp only [prim, map_sub, hom_f_d_apply, ht, hu]
    abel
  obtain ⟨g, hg⟩ := exists_glue_of_adjacent I A hA q prim hp
  apply (homologyπ_eq_zero_iff (sectionComplex I (⨆ n, A n)) z).2
  rw [CochainComplex.prev_nat_succ]
  refine ⟨g, (I.cocomplex.X (q + 1)).eq_of_locally_eq A _ _ fun n => ?_⟩
  change (resC I (incl n)).f (q + 1) ((sectionComplex I (⨆ n, A n)).d q (q + 1) g) =
    (resC I (incl n)).f (q + 1) zk
  rw [hom_f_d_apply, hg, hd]

/-- A countable increasing union has zero cohomology in degree `q + 1` if each
successive restriction in that degree is zero and the difference map in degree `q`
is surjective. -/
theorem isZero_H_iSup_of_increasing (A : ℕ → Opens X) (hA : Monotone A) (q : ℕ)
    (hzero : ∀ n, res I (q + 1) (hA (Nat.le_succ n)) = 0)
    (hdiff : ∀ a : ∀ n, H I q (A n), ∃ b : ∀ n, H I q (A n),
      ∀ n, b n - res I q (hA (Nat.le_succ n)) (b (n + 1)) = a n) :
    IsZero (H I (q + 1) (⨆ n, A n)) := by
  rw [IsZero.iff_id_eq_zero]
  ext c
  change c = 0
  apply eq_zero_of_res_of_increasing I A hA q hdiff
  intro n
  calc
    res I (q + 1) (le_iSup A n) c =
        res I (q + 1) (hA (Nat.le_succ n)) (res I (q + 1) (le_iSup A (n + 1)) c) :=
      (res_comp_apply I _ _ _ c).symm
    _ = 0 := by rw [hzero]; rfl

/-- The open at a given stage of a compact exhaustion is its interior. -/
def exhaustionInterior (K : CompactExhaustion X) (n : ℕ) : Opens X :=
  ⟨interior (K n), isOpen_interior⟩

theorem monotone_exhaustionInterior (K : CompactExhaustion X) : Monotone (exhaustionInterior K) :=
  fun _ _ h => interior_mono (K.subset h)

/-- Vanishing near every compact stage and surjectivity of the difference map on sections
of the interiors imply positive-degree ordinary cohomology vanishes on the whole space. -/
theorem isZero_ordinaryCohomology_of_compactExhaustion (K : CompactExhaustion X)
    (hvan : ∀ n q, CohomologyVanishesNear I (q + 1) (K n))
    (hsections : ∀ a : ∀ n, F.obj.obj (op (exhaustionInterior K n)),
      ∃ b : ∀ n, F.obj.obj (op (exhaustionInterior K n)),
        ∀ n, b n - F.obj.map (homOfLE
          (monotone_exhaustionInterior K (Nat.le_succ n))).op (b (n + 1)) = a n)
    (q : ℕ) :
    IsZero ((TopologicalDerivedSections.ordinaryCohomology X R (q + 1)).obj F) := by
  let A := exhaustionInterior K
  have hA := monotone_exhaustionInterior K
  have hcover : (⨆ n, A n) = ⊤ := by
    refine le_antisymm le_top fun x _ => ?_
    obtain ⟨n, hn⟩ := K.exists_mem x
    exact Opens.mem_iSup.mpr ⟨n + 1, K.subset_interior_succ n hn⟩
  have hzero (n p : ℕ) : res I (p + 1) (hA (Nat.le_succ n)) = 0 := by
    ext c
    change res I (p + 1) (hA (Nat.le_succ n)) c = 0
    obtain ⟨V, hV, hKV, hz⟩ := hvan n p (A (n + 1)) (K.subset_interior_succ n) c
    exact res_eq_zero_of_le I (p + 1) hV (interior_subset.trans hKV : A n ≤ V) c hz
  have hdiff : ∀ a : ∀ n, H I q (A n), ∃ b : ∀ n, H I q (A n),
      ∀ n, b n - res I q (hA (Nat.le_succ n)) (b (n + 1)) = a n := by
    cases q with
    | zero =>
      intro a
      choose s hs using fun n => (φ_bijective I (A n)).2 (a n)
      obtain ⟨b, hb⟩ := hsections s
      refine ⟨fun n => φ I (A n) (b n), fun n => ?_⟩
      rw [φ_naturality, ← map_sub, hb, hs]
    | succ p =>
      exact fun a => ⟨a, fun n => by rw [hzero n p]; exact sub_zero (a n)⟩
  have hz : IsZero (H I (q + 1) (⨆ n, A n)) :=
    isZero_H_iSup_of_increasing I A hA q (fun n => hzero n q) hdiff
  rw [hcover] at hz
  exact hz.of_iso (isoOrdinaryTop I (q + 1)).symm

open Langlands.Sheaf.CompactSoft in
/-- The degree-zero difference equation can be solved on germs along the compacts.
The opens and compacts interleave, so such a solution yields a solution on the opens. -/
theorem isZero_ordinaryCohomology_of_compactExhaustion_of_germs (K : CompactExhaustion X)
    (hvan : ∀ n q, CohomologyVanishesNear I (q + 1) (K n))
    (hsections : ∀ a : ∀ n, setSections F.obj (K n),
      ∃ b : ∀ n, setSections F.obj (K n),
        ∀ n, b n - setSectionsRes F.obj (K.subset (Nat.le_succ n)) (b (n + 1)) = a n)
    (q : ℕ) :
    IsZero ((TopologicalDerivedSections.ordinaryCohomology X R (q + 1)).obj F) := by
  let A := exhaustionInterior K
  let fromGerms (n : ℕ) : setSections F.obj (K n) ⟶ F.obj.obj (op (A n)) :=
    setSectionsRes F.obj interior_subset ≫ (openSectionsIso F.obj (A n)).hom
  let toGerms (n : ℕ) : F.obj.obj (op (A (n + 1))) ⟶ setSections F.obj (K n) :=
    setGerm F.obj (A (n + 1)) (K.subset_interior_succ n)
  have hg (n : ℕ) (U : Opens X) (h : K n ⊆ U) :
      setGerm F.obj U h ≫ fromGerms n =
        F.obj.map (homOfLE (show A n ≤ U from interior_subset.trans h)).op := by
    let i : A n ⟶ U := homOfLE (interior_subset.trans h)
    let e := openSectionsIso F.obj (A n)
    calc
      _ = setGerm F.obj U (show (A n : Set X) ⊆ U from interior_subset.trans h) ≫ e.hom :=
        setGerm_setSectionsRes_assoc F.obj interior_subset U h e.hom
      _ = F.obj.map i.op ≫ e.inv ≫ e.hom :=
        (setGerm_res_assoc F.obj i Set.Subset.rfl e.hom).symm
      _ = _ := by simp [i]
  have hres (n : ℕ) (s : F.obj.obj (op (A (n + 1)))) :
      fromGerms n (toGerms n s) = F.obj.map
        (homOfLE (monotone_exhaustionInterior K (Nat.le_succ n))).op s :=
    ConcreteCategory.congr_hom (hg n _ (K.subset_interior_succ n)) s
  have hresGerms (n : ℕ) :
      fromGerms (n + 1) ≫ toGerms n = setSectionsRes F.obj (K.subset (Nat.le_succ n)) := by
    refine setSections_hom_ext fun U hU => ?_
    rw [← Category.assoc, hg]
    exact (setGerm_res F.obj (homOfLE (interior_subset.trans hU))
      (K.subset_interior_succ n)).trans (setGerm_setSectionsRes F.obj _ U hU).symm
  refine isZero_ordinaryCohomology_of_compactExhaustion I K hvan ?_ q
  intro a
  obtain ⟨b, hb⟩ := hsections (fun n => toGerms n (a (n + 1)))
  refine ⟨fun n => a n + fromGerms n (b n), fun n => ?_⟩
  have hb' : b n = toGerms n (a (n + 1) + fromGerms (n + 1) (b (n + 1))) := by
    rw [map_add]
    exact (sub_eq_iff_eq_add.mp (hb n)).trans (congrArg (toGerms n (a (n + 1)) + ·)
      (ConcreteCategory.congr_hom (hresGerms n) (b (n + 1))).symm)
  rw [← hres, ← hb', add_sub_cancel_right]

end Langlands.Cohomology.OpenMayerVietoris
