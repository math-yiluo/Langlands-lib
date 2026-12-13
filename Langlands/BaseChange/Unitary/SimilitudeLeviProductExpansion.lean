import Langlands.BaseChange.Unitary.SimilitudeLeviProductHaar
import Langlands.BaseChange.Unitary.SimilitudeSplitSphericalExpansion
import Batteries.Tactic.OpenPrivate

/-! # Spherical double cosets on a product Levi -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Topology Langlands.GeneralLinear Langlands.Shimura
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open scoped BigOperators

namespace Langlands.BaseChange.Unitary

open private doubleCosetSphereExpansion mem_doubleCoset_map_iff mem_doubleCoset_prod
  mem_doubleCoset_pi indicator_prod_pair from Langlands.BaseChange.Unitary.SimilitudeSplitSphericalExpansion

section Product

variable {H A : Type*} {ι : Type*} [Fintype ι] {L : ι → Type*}
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
  [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)] [∀ i, IsTopologicalGroup (L i)]
  [∀ i, T2Space (L i)]

/-- The characteristic function of the level double coset through `g`. -/
def levelDoubleCoset (K : CompactOpenLevel H) (g : H) : SchwartzBruhat H :=
  Hecke.TestFunction.doubleCosetIndicator K.openSubgroup K.isCompact g

theorem levelDoubleCoset_mem (K : CompactOpenLevel H) (g : H) :
    levelDoubleCoset K g ∈ Hecke.TestFunction.biInvariant K.subgroup K.subgroup :=
  Hecke.TestFunction.doubleCosetIndicator_mem K.openSubgroup K.isCompact g

/-- A spherical test is a finite sum of actual level double coset indicators. -/
theorem levelDoubleCoset_expansion [LocallyCompactSpace H] (K : CompactOpenLevel H)
    (f : SchwartzBruhat H) (hf : f ∈ Hecke.TestFunction.biInvariant K.subgroup K.subgroup) :
    ∃ (m : ℕ) (g : Fin m → H) (c : Fin m → ℂ), f = ∑ i, c i • levelDoubleCoset K (g i) := by
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  obtain ⟨m, g, c, hg⟩ := doubleCosetSphereExpansion K.openSubgroup K.isCompact
    (Measure.haarMeasure (levelPositiveCompacts K)) Measure.haarMeasure_self f hf
  refine ⟨m, g, c, ?_⟩
  ext x
  rw [hg]
  let ev : SchwartzBruhat H →ₗ[ℂ] ℂ :=
    { toFun := fun a => a x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (map_sum ev (fun i => c i • levelDoubleCoset K (g i)) Finset.univ).symm

private theorem levelDoubleCoset_pi (K : ∀ i, CompactOpenLevel (L i)) (g x : ∀ i, L i) :
    let J := Subgroup.pi Set.univ (fun i => (K i).subgroup)
    (DoubleCoset.doubleCoset g J J).indicator (fun _ => (1 : ℂ)) x =
      ∏ i, levelDoubleCoset (K i) (g i) (x i) := by
  classical
  intro J
  have hm := mem_doubleCoset_pi (fun i => (K i).subgroup) g x
  by_cases hx : x ∈ DoubleCoset.doubleCoset g J J
  · rw [indicator_of_mem hx]
    exact (Finset.prod_eq_one fun i _ => indicator_of_mem (hm.mp hx i) (fun _ => (1 : ℂ))).symm
  · obtain ⟨i, hi⟩ := not_forall.mp (mt hm.mpr hx)
    rw [indicator_of_notMem hx]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi (fun _ => (1 : ℂ)))).symm

/-- Double coset indicators factor through a product chart carrying the level
onto the product of the given levels. -/
theorem levelDoubleCoset_product (e : H ≃ₜ* (∀ i, L i) × A) (KH : CompactOpenLevel H)
    (K : ∀ i, CompactOpenLevel (L i)) (KA : CompactOpenLevel A)
    (he : ∀ h : H, h ∈ KH.subgroup ↔
      (∀ i, (e h).1 i ∈ (K i).subgroup) ∧ (e h).2 ∈ KA.subgroup) (g x : H) :
    levelDoubleCoset KH g x =
      (∏ i, levelDoubleCoset (K i) ((e g).1 i) ((e x).1 i)) * levelDoubleCoset KA (e g).2 (e x).2 := by
  let J := Subgroup.pi Set.univ (fun i => (K i).subgroup)
  have he' (y : H) : y ∈ KH.subgroup ↔ e y ∈ J.prod KA.subgroup := by
    rw [he]
    simp only [J, Subgroup.mem_prod, Subgroup.mem_pi, Set.mem_univ, true_imp_iff]
  have hm := (mem_doubleCoset_map_iff e.toMulEquiv he' g x).trans
    (mem_doubleCoset_prod J KA.subgroup (e g) (e x))
  exact (indicator_prod_pair hm).trans (congrArg (· * levelDoubleCoset KA (e g).2 (e x).2)
    (levelDoubleCoset_pi K (e g).1 (e x).1))

end Product

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)
  (B : BlockShape n) (P : StandardLeviShape C.unitary) (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B)
  (O : Subring S) (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O)

/-- The finite spherical expansion on the standard Levi itself. -/
theorem leviLevel_expansion (f : SchwartzBruhat (C.standardLevi P))
    (hf : f ∈ Hecke.TestFunction.biInvariant (C.leviLevel P).subgroup (C.leviLevel P).subgroup) :
    ∃ (m : ℕ) (g : Fin m → C.standardLevi P) (c : Fin m → ℂ),
      f = ∑ i, c i • levelDoubleCoset (C.leviLevel P) (g i) := by
  let : LocallyCompactSpace (C.standardLevi P) := (C.isClosed_standardLevi P).locallyCompactSpace
  exact levelDoubleCoset_expansion _ _ hf

include hO in
/-- The last factor of each summand is a spherical test on the middle group. -/
theorem levelDoubleCoset_productMiddle (i : MiddleBlock B) [NeZero (B.size i.val)]
    (g x : C.standardLevi P) :
    let e := C.leviProductEquivMiddle B P hP hB i
    levelDoubleCoset (C.leviLevel P) g x =
      (∏ j, levelDoubleCoset (C.linearBlockLevel (B.size j.val)) ((e g).1 j) ((e x).1 j)) *
        levelDoubleCoset (C.antidiagonalRank (B.size i.val)).K (e g).2 (e x).2 :=
  levelDoubleCoset_product (C.leviProductEquivMiddle B P hP hB i) (C.leviLevel P)
    (fun j => C.linearBlockLevel (B.size j.val)) (C.antidiagonalRank (B.size i.val)).K
    (fun y => C.mem_leviLevel_iff_product_middle B P hP hB O hO y i) g x

include hO in
/-- Without a middle block the last factor is a test on multiplier units. -/
theorem levelDoubleCoset_productMultiplier (ho : IsOpen (O : Set S)) (hc : IsCompact (O : Set S))
    (h : IsEmpty (MiddleBlock B)) (g x : C.standardLevi P) :
    let e := C.leviProductEquivMultiplier B P hP hB h
    levelDoubleCoset (C.leviLevel P) g x =
      (∏ j, levelDoubleCoset (C.linearBlockLevel (B.size j.val)) ((e g).1 j) ((e x).1 j)) *
        levelDoubleCoset (multiplierLevel O ho hc) (e g).2 (e x).2 :=
  levelDoubleCoset_product (C.leviProductEquivMultiplier B P hP hB h) (C.leviLevel P)
    (fun j => C.linearBlockLevel (B.size j.val)) (multiplierLevel O ho hc)
    (fun y => C.mem_leviLevel_iff_product_multiplier B P hP hB O hO y h) g x

end SimilitudeModel

end Langlands.BaseChange.Unitary
