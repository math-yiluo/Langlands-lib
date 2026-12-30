import Langlands.Geometry.Building.KPLieLatticePointSeparation
import Langlands.Geometry.Building.KPFacetFixers

/-! # Detection of facets by Lie lattices at small positive depths -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj Pointwise

namespace Langlands.Geometry.Building.ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G}

set_option maxHeartbeats 1600000

/-- Saturation of a root filtration by right multiplication by elements of the
double-root subgroup. This is the filtration detected before separating
the double-root coordinate. -/
def filtrationModDouble (P : ParahoricBuildingData G) (x : P.Apartment)
    (α : relativeRoots P.i) (t : NNReal) : Set (rationalPoints G) :=
  {g | ∃ k ∈ P.filtration x α.1 t, k⁻¹ * g ∈ doubleRootGroupPoints P.i α.1}

variable (hZ : CentralizerModelStatement.{u}) (hU : AffineRootGroupModelStatement.{u})
  (hOrder : MinimalCongruentOrderStatement.{u}) (hP : P.SatisfiesApartmentAxioms)

/-- The block for a multipliable root determines the filtration in the quotient
by the double-root subgroup. -/
private theorem multipliable_filtration_mod_double (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∈ relativeRoots P.i) {x y : P.Apartment} {t : NNReal} (ht : 0 < t)
    (h : (P.lieFiltrationData hZ hU hOrder hP).rootBlockLie x α t =
      (P.lieFiltrationData hZ hU hOrder hP).rootBlockLie y α t)
    {g : rationalPoints G} (hg : g ∈ P.filtration x α.1 t) :
    g ∈ P.filtrationModDouble y α t := by
  obtain ⟨θ, hθ, hm⟩ := multipliableRootModelLieImageStatement_of_adaptedChart
    (multipliableRootAdaptedChart unramifiedRootFiberOneStabilizer) F G P hU hP α h2a
  have hmem : θ g + P.doubleRootPointLie hP α h2a 1 ∈
      (P.lieFiltrationData hZ hU hOrder hP).rootBlockLie x α t :=
    (P.mem_rootBlockLie_iff unramifiedRootFiberOneStabilizer hZ hU hOrder hP x α h2a θ hθ
      hm t ht _).2 ⟨g, hg, 1, (P.filtration x (2 • α.1) t).one_mem, rfl⟩
  rw [h] at hmem
  obtain ⟨k, hk, w, hw, he⟩ :=
    (P.mem_rootBlockLie_iff unramifiedRootFiberOneStabilizer hZ hU hOrder hP y α h2a θ hθ
      hm t ht _).1 hmem
  rw [P.doubleRootPointLie_one hP α h2a, add_zero] at he
  have hgU := (KPApartmentData.mem_filtration.1 hg).1
  have hi := (rootGroupPoints P.i α.1).inv_mem hgU
  have hkU := (KPApartmentData.mem_filtration.1 hk).1
  have hwU := (KPApartmentData.mem_filtration.1 hw).1
  have hkg := (rootGroupPoints P.i α.1).mul_mem hi hkU
  have hsum : θ (g⁻¹ * k) + P.doubleRootPointLie hP α h2a w = 0 := by
    rw [hθ.map_mul hi hkU, add_assoc, he, ← hθ.map_mul hi hgU, inv_mul_cancel, hθ.map_one]
  rw [hθ.disjoint hkg hwU hsum, add_zero] at hsum
  refine ⟨k, hk, ?_⟩
  rw [doubleRootGroupPoints, ite_eq_left h2a]
  simpa only [mul_inv_rev, inv_inv] using
    (rootGroupPoints P.i (2 • α.1)).inv_mem ((hθ.eq_zero_iff hkg).1 hsum)

/-- The Lie lattice at a positive depth determines each root filtration
at that depth modulo the double-root subgroup. -/
theorem filtration_mod_double_of_lieFiltration_eq
    {x y : P.Apartment} {t : NNReal} (ht : 0 < t)
    (h : (P.lieFiltrationData hZ hU hOrder hP).lieFiltration x t =
      (P.lieFiltrationData hZ hU hOrder hP).lieFiltration y t)
    (β : relativeRoots P.i) {g : rationalPoints G} (hg : g ∈ P.filtration x β.1 t) :
    g ∈ P.filtrationModDouble y β t := by
  let L := P.lieFiltrationData hZ hU hOrder hP
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hT : IsSplitTorus P.S.toGrp := P.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨ν, -, hpos⟩ := RelativeRoot.exists_genericCocharacter_pairing_pos P.i hT
    (mem_relativeRoots.1 β.2).1
  obtain ⟨a, ha, hβa⟩ := P.apartment.exists_indivisiblePositiveRoot_eq_or_double
    hP.isAffineRootSystem_extendedAffineRoots hP.derivativeRoots_extendedAffineRoots ν
    ⟨β.2, hpos⟩
  have hb : L.rootBlockLie x ⟨a, ha.1.1⟩ t = L.rootBlockLie y ⟨a, ha.1.1⟩ t :=
    L.rootBlockLie_eq_of_lieFiltration_eq hP h ha.1
  rcases hβa with hβ | hβ
  · obtain rfl : β = ⟨a, ha.1.1⟩ := Subtype.ext hβ
    let α : relativeRoots P.i := ⟨a, ha.1.1⟩
    by_cases h2a : 2 • α.1 ∈ relativeRoots P.i
    · exact multipliable_filtration_mod_double hZ hU hOrder hP α h2a ht hb hg
    have he : L.rootLie x α t = L.rootLie y α t := by
      rw [← L.rootBlockLie_of_double_not_mem x α h2a t,
        ← L.rootBlockLie_of_double_not_mem y α h2a t]
      exact hb
    have heq := filtration_eq_of_rootLie_eq_of_double_not_mem hZ hU hOrder hP α h2a he
    refine ⟨g, heq ▸ hg, ?_⟩
    rw [inv_mul_cancel]
    exact (doubleRootGroupPoints P.i α.1).one_mem
  · have h2a : 2 • a ∈ relativeRoots P.i := hβ ▸ β.2
    have heq := filtration_double_eq_of_rootBlockLie_eq hZ hU hOrder hP ⟨a, ha.1.1⟩ h2a ht hb
    refine ⟨g, ?_, ?_⟩
    · rw [hβ, ← heq]
      rwa [hβ] at hg
    · rw [inv_mul_cancel]
      exact (doubleRootGroupPoints P.i β.1).one_mem

private theorem affineRoot_pos_of_lieFiltrationReal_eq_small
    {x y : P.Apartment} {ε : ℚ} (hε : 0 < ε)
    (h : ∀ q : ℚ, 0 < q → q ≤ ε →
      (P.lieFiltrationData hZ hU hOrder hP).lieFiltrationReal x q =
        (P.lieFiltrationData hZ hU hOrder hP).lieFiltrationReal y q)
    {ψ : P.Apartment →ᵃ[ℝ] ℝ} (hψ : ψ ∈ P.affineRoots) (hx : 0 < ψ x) : 0 < ψ y := by
  obtain ⟨q, hq, hle⟩ := exists_rat_btwn
    (lt_min hx (show (0 : ℝ) < ε by exact_mod_cast hε))
  obtain ⟨hxq, hεq⟩ := lt_min_iff.mp hle
  let t := Real.toNNReal q
  have ht : 0 < t := Real.toNNReal_pos.2 hq
  have htq : (t : ℝ) = q := Real.coe_toNNReal _ hq.le
  let L := P.lieFiltrationData hZ hU hOrder hP
  have hl : L.lieFiltration x t = L.lieFiltration y t := by
    rw [← L.lieFiltrationReal_coe, ← L.lieFiltrationReal_coe, htq]
    exact h q (by exact_mod_cast hq) (by exact_mod_cast hεq.le)
  obtain ⟨α, hlin, hproper⟩ := hψ
  by_contra! hy
  apply hproper
  intro g hg
  have hg' : g ∈ P.filtration x α.1 t := by
    have hmem := (KPApartmentData.mem_affineRootGroup_iff hlin x).1 hg
    exact KPApartmentData.mem_filtration.2 ⟨hmem.1,
      (WithTop.coe_le_coe.mpr (htq.le.trans hxq.le)).trans hmem.2⟩
  obtain ⟨k, hk, hkg⟩ :=
    filtration_mod_double_of_lieFiltration_eq hZ hU hOrder hP ht hl α hg'
  refine ⟨k, ?_, k⁻¹ * g, hkg, mul_inv_cancel_left k g⟩
  obtain ⟨hkU, hval⟩ := KPApartmentData.mem_filtration.1 hk
  exact (KPApartmentData.mem_affineRootGroupPlus_iff hlin y).2
    ⟨hkU, (WithTop.coe_lt_coe.mpr ((hy.trans_lt hq).trans_le htq.ge)).trans_le hval⟩

/-- Equal Moy–Prasad Lie lattices at all sufficiently small positive rational
depths imply that the two points lie in the same facet of the apartment. -/
theorem facetRel_of_lieFiltrationReal_eq_small
    {x y : P.Apartment} {ε : ℚ} (hε : 0 < ε)
    (h : ∀ q : ℚ, 0 < q → q ≤ ε →
      (P.lieFiltrationData hZ hU hOrder hP).lieFiltrationReal x q =
        (P.lieFiltrationData hZ hU hOrder hP).lieFiltrationReal y q) :
    AffineRootSystem.facetRel P.affineRoots x y := by
  have pos : ∀ ψ ∈ P.affineRoots, 0 < ψ x ↔ 0 < ψ y := fun _ hψ =>
    ⟨affineRoot_pos_of_lieFiltrationReal_eq_small hZ hU hOrder hP hε h hψ,
      affineRoot_pos_of_lieFiltrationReal_eq_small hZ hU hOrder hP hε
        (fun q hq hεq => (h q hq hεq).symm) hψ⟩
  intro ψ hψ
  have hp := pos ψ hψ
  have hn : ψ x < 0 ↔ ψ y < 0 := by
    simpa using pos (-ψ) (hP.isAffineRootSystem_affineRoots.neg_mem hψ)
  rcases lt_trichotomy (ψ x) 0 with hx | hx | hx
  · rw [sign_neg hx, sign_neg (hn.mp hx)]
  · have hy : ψ y = 0 := le_antisymm
      (le_of_not_gt (fun h' => (ne_of_gt (hp.mpr h')) hx))
      (le_of_not_gt (fun h' => (ne_of_lt (hn.mpr h')) hx))
    rw [hx, hy]
  · rw [sign_pos hx, sign_pos (hp.mp hx)]

end Langlands.Geometry.Building.ParahoricBuildingData
