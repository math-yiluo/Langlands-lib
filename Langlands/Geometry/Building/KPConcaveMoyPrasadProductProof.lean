import Langlands.Geometry.Building.KPConcaveRankOneExchange
import Langlands.Geometry.Building.GenericPointSharpExchange
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.TwoCharacterPositiveCocharacter
import Langlands.GroupTheory.GeneratedCommutator

/-! # The sign product at positive concave torus depth -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupTheory Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj Pointwise commutatorElement

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom G.X.hom]
  (B : BuildingData F G) (x : B.Apartment) (f : characterLattice B.S → DepthIndex)

local notation "U(" a ")" => B.apartment.depthFiltration x a (f a)

private def blockMultipliers (a : characterLattice B.S) : Set ℕ :=
  {n | (n = 1 ∨ n = 2) ∧ n • a ∈ relativeRoots B.i}

private theorem blockMultiplier_pos {a : characterLattice B.S} (n : B.blockMultipliers a) :
    0 < n.val := by
  rcases n.property.1 with h | h <;> omega

set_option maxHeartbeats 800000 in
private theorem depthRootBlock_eq_iSup {a : characterLattice B.S}
    (ha : a ∈ relativeRoots B.i) :
    B.depthRootBlock x f a = ⨆ n : B.blockMultipliers a, U(n.val • a) := by
  have hfirst : (1 : ℕ) ∈ B.blockMultipliers a :=
    ⟨Or.inl rfl, by simpa only [one_nsmul] using ha⟩
  let V (n : B.blockMultipliers a) := U(n.val • a)
  change U(a) ⊔ B.depthDoubleFiltration x f a = ⨆ n, V n
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun n => ?_)
  · simpa only [V, one_nsmul] using le_iSup V ⟨1, hfirst⟩
  · by_cases h : 2 • a ∈ relativeRoots B.i
    · rw [depthDoubleFiltration, ite_eq_left h]
      exact le_iSup V ⟨2, Or.inr rfl, h⟩
    · rw [depthDoubleFiltration, ite_eq_right h]
      exact bot_le
  · change U(n.val • a) ≤ U(a) ⊔ B.depthDoubleFiltration x f a
    obtain hn | hn := n.property.1
    · rw [hn, one_nsmul]
      exact le_sup_left
    · have h : 2 • a ∈ relativeRoots B.i := hn ▸ n.property.2
      rw [hn, depthDoubleFiltration, ite_eq_left h]
      exact le_sup_right

private def positiveConeRoots (a b : characterLattice B.S) : Set (relativeRoots B.i) :=
  {c | ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p • a + q • b = c.val}

set_option maxHeartbeats 1600000 in
private theorem depthFiltration_commutator_le_positiveCone
    (hS : IsSplitTorus B.S.toGrp) (hR : HasRelativeRootSystem B.i)
    (hf : KPApartmentData.IsDepthConcave (i := B.i) f)
    {a b : characterLattice B.S} {nu : cocharacterLattice B.S}
    (hapos : 0 < latticePairing B.S a nu) (hbpos : 0 < latticePairing B.S b nu)
    {c d : characterLattice B.S} (hc : c ∈ relativeRoots B.i) (hd : d ∈ relativeRoots B.i)
    {p q r s : ℕ} (hec : c = p • a + q • b) (hed : d = r • a + s • b)
    (hpr : 0 < p + r) (hqs : 0 < q + s) :
    ⁅U(c), U(d)⁆ ≤ ⨆ e : B.positiveConeRoots a b, U(e.val.val) := by
  have hpos {e : characterLattice B.S} (he : e ∈ relativeRoots B.i)
      (m n : ℕ) (heq : e = m • a + n • b) : e ∈ positiveRelativeRoots B.i nu := by
    refine ⟨he, ?_⟩
    rw [heq]
    simp only [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · have hn : 0 < n := by
        by_contra! h
        have hn : n = 0 := by omega
        exact he.1 (by simpa only [hm, hn, zero_nsmul, add_zero] using heq)
      simp only [hm, Nat.cast_zero, zero_mul, zero_add]
      exact mul_pos (Int.natCast_pos.mpr hn) hbpos
    · exact add_pos_of_pos_of_nonneg (mul_pos (Int.natCast_pos.mpr hm) hapos)
        (mul_nonneg (Int.natCast_nonneg n) hbpos.le)
  refine (B.apartment.depthFiltration_commutator_le hS hR x hf hc hd
    (KPApartmentData.positiveRoots_nonopposite nu (hpos hc p q hec) (hpos hd r s hed))).trans ?_
  refine iSup_le fun j => iSup_le fun k => iSup_le fun hj => iSup_le fun hk =>
    iSup_le fun hjk => ?_
  have hj' : 1 ≤ j := hj
  have hk' : 1 ≤ k := hk
  have hweighted (m n : ℕ) (hmn : 0 < m + n) : 0 < j * m + k * n := by
    have hm : m ≤ j * m := by simpa only [one_mul] using Nat.mul_le_mul_right m hj'
    have hn : n ≤ k * n := by simpa only [one_mul] using Nat.mul_le_mul_right n hk'
    omega
  have he : j • c + k • d = (j * p + k * r) • a + (j * q + k * s) • b := by
    rw [hec, hed]
    simp only [nsmul_add, add_nsmul, mul_nsmul', add_assoc, add_left_comm]
  exact le_iSup (fun e : B.positiveConeRoots a b => U(e.val.val))
    ⟨⟨j • c + k • d, hjk⟩, j * p + k * r, j * q + k * s, hweighted p r hpr,
      hweighted q s hqs, he.symm⟩

set_option maxHeartbeats 1600000 in
private theorem depthRootBlock_hasCommutatorRelations
    (hS : IsSplitTorus B.S.toGrp) (hR : HasRelativeRootSystem B.i)
    (hf : KPApartmentData.IsDepthConcave (i := B.i) f) :
    RootGroupFamily.HasCommutatorRelations B.i (B.depthRootBlock x f) := by
  intro a b ha hb hnon
  obtain ⟨nu, hapos, hbpos⟩ :=
    hS.exists_cocharacter_pos_pair_of_not_opposite a b ha.1 hb.1 hnon
  let V (e : B.positiveConeRoots a b) := U(e.val.val)
  let K : Subgroup (rationalPoints G) := ⨆ e, V e
  have hcomm {c d : characterLattice B.S} (hc : c ∈ relativeRoots B.i)
      (hd : d ∈ relativeRoots B.i) {p q r s : ℕ}
      (hec : c = p • a + q • b) (hed : d = r • a + s • b)
      (hpr : 0 < p + r) (hqs : 0 < q + s) : ⁅U(c), U(d)⁆ ≤ K :=
    B.depthFiltration_commutator_le_positiveCone x f hS hR hf hapos hbpos hc hd hec hed hpr hqs
  have hnorm {c : characterLattice B.S} (hc : c ∈ relativeRoots B.i) {p q : ℕ}
      (hec : c = p • a + q • b) : U(c) ≤ Subgroup.normalizer (K : Set (rationalPoints G)) := by
    refine Langlands.GroupTheory.le_normalizer_iSup_of_commutator_le (U(c)) V fun e => ?_
    obtain ⟨r, s, hr, hs, he⟩ := e.property
    exact hcomm hc e.val.property hec he.symm (by omega) (by omega)
  let A (n : B.blockMultipliers a) := U(n.val • a)
  let D (n : B.blockMultipliers b) := U(n.val • b)
  have hnormA (n : B.blockMultipliers a) : A n ≤ Subgroup.normalizer (K : Set (rationalPoints G)) :=
    hnorm (p := n.val) (q := 0) n.property.2 (by rw [zero_nsmul, add_zero])
  have hnormD (n : B.blockMultipliers b) : D n ≤ Subgroup.normalizer (K : Set (rationalPoints G)) :=
    hnorm (p := 0) (q := n.val) n.property.2 (by rw [zero_nsmul, zero_add])
  have hblock : ⁅B.depthRootBlock x f a, B.depthRootBlock x f b⁆ ≤ K := by
    rw [B.depthRootBlock_eq_iSup x f ha, B.depthRootBlock_eq_iSup x f hb]
    refine commutator_iSup_le_of_normalizes A D K hnormA hnormD fun n m => ?_
    have hn := B.blockMultiplier_pos n
    have hm := B.blockMultiplier_pos m
    exact hcomm (p := n.val) (q := 0) (r := 0) (s := m.val)
      n.property.2 m.property.2 (by rw [zero_nsmul, add_zero])
      (by rw [zero_nsmul, zero_add]) (by omega) (by omega)
  refine hblock.trans (iSup_le (f := V) fun e => ?_)
  obtain ⟨p, q, hp, hq, he⟩ := e.property
  have hroot : p • a + q • b ∈ relativeRoots B.i := he.symm ▸ e.val.property
  refine le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le hp (le_iSup_of_le hq
    (le_iSup_of_le hroot ?_))))
  change U(e.val.val) ≤ B.depthRootBlock x f (p • a + q • b)
  rw [he]
  exact le_sup_left

set_option maxHeartbeats 800000 in
private theorem iSup_depthRootBlock_positive (ν : cocharacterLattice B.S) :
    (⨆ a : positiveRelativeRoots B.i ν, B.depthRootBlock x f a) =
      B.concaveRootSpan x f (positiveRelativeRoots B.i ν) := by
  refine le_antisymm (iSup_le fun a => sup_le ?_ ?_) (iSup_le fun a => ?_)
  · exact le_iSup (fun b : {b : relativeRoots B.i // b.val ∈ positiveRelativeRoots B.i ν} =>
      U(b.val.val)) ⟨⟨a.val, a.property.1⟩, a.property⟩
  · by_cases h : 2 • a.val ∈ relativeRoots B.i
    · rw [depthDoubleFiltration, ite_eq_left h]
      have hpos : 2 • a.val ∈ positiveRelativeRoots B.i ν := by
        refine ⟨h, ?_⟩
        rw [two_nsmul, map_add, LinearMap.add_apply]
        exact add_pos a.property.2 a.property.2
      exact le_iSup (fun b : {b : relativeRoots B.i // b.val ∈ positiveRelativeRoots B.i ν} =>
        U(b.val.val)) ⟨⟨2 • a.val, h⟩, hpos⟩
    · rw [depthDoubleFiltration, ite_eq_right h]
      exact bot_le
  · exact le_iSup_of_le (f := fun b : positiveRelativeRoots B.i ν => B.depthRootBlock x f b.val)
      ⟨a.val.val, a.property⟩
      (show U(a.val.val) ≤ B.depthRootBlock x f a.val.val from le_sup_left)

set_option maxHeartbeats 800000 in
private theorem depthMoyPrasad_eq_negative_image_positive (hT : IsTorus B.centralizer.Z)
    {ν : cocharacterLattice B.S} (hν : IsGenericCocharacter B.i ν)
    (hf : KPApartmentData.IsDepthConcave (i := B.i) f) (hf0 : 0 < f 0) :
    (B.depthMoyPrasad hT x f : Set (rationalPoints G)) =
      (B.concaveRootSpan x f (positiveRelativeRoots B.i (-ν)) : Set (rationalPoints G)) *
        B.depthTorusImage hT (f 0) * B.concaveRootSpan x f (positiveRelativeRoots B.i ν) := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let A : Subgroup (rationalPoints G) := ⨆ a : relativeRoots B.i, U(a.val)
  let Z := B.depthTorusImage hT (f 0)
  let N := B.concaveRootSpan x f (positiveRelativeRoots B.i (-ν))
  let P := B.concaveRootSpan x f (positiveRelativeRoots B.i ν)
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hR : HasRelativeRootSystem B.i :=
    relativeRootSystem (UnramifiedClosure F) G B.isConnectedReductive B.S B.i B.isMaximalSplitTorus
  have hneg (a : characterLattice B.S) (ha : a ∈ relativeRoots B.i) :
      -a ∈ relativeRoots B.i :=
    B.neg_mem_relativeRoots_of_hasOppositeFactorPairs B.hasOppositeFactorPairs ⟨a, ha⟩
  have hdouble (a : characterLattice B.S) (ha : a ∈ relativeRoots B.i)
      (h2a : 2 • a ∈ relativeRoots B.i) : B.depthRootBlock x f (2 • a) ≤ B.depthRootBlock x f a := by
    have h4 : 2 • (2 • a) ∉ relativeRoots B.i := by
      rw [← mul_nsmul]
      exact hR.nsmul_not_mem_of_three_le (i := B.i) ha (by decide)
    simp only [depthRootBlock, depthDoubleFiltration, ite_eq_right h4, sup_bot_eq, ite_eq_left h2a]
    exact le_sup_right
  have hex (a : characterLattice B.S) (ha : a ∈ relativeRoots B.i) :
      (B.depthRootBlock x f (-a) : Set (rationalPoints G)) * B.depthRootBlock x f a ⊆
        (B.depthRootBlock x f a : Set (rationalPoints G)) * B.depthRootBlock x f (-a) * Z := by
    have he := B.depthRootBlock_mul_opposite_subset hT x hf hf0 (hneg a ha)
    rw [neg_neg] at he
    refine he.trans (le_of_eq ?_)
    have hc := Subgroup.set_mul_normalizer_comm (Z : Set (rationalPoints G))
      (B.depthRootBlock x f (-a))
      (B.depthTorusImage_le_normalizer_depthRootBlock hT (f 0) x f (-a))
    rw [mul_assoc, hc, ← mul_assoc]
  have hray : RootGroupFamily.HasRayProperty B.i :=
    KPApartmentData.hasRayProperty_of_rankOne hS
      (rootRankOneFactorization (UnramifiedClosure F) G B.isConnectedReductive
        B.S B.i B.isMaximalSplitTorus)
  have hcover : (A : Set (rationalPoints G)) ⊆ (N : Set (rationalPoints G)) * P * Z := by
    have hle : A ≤ ⨆ a : relativeRoots B.i, B.depthRootBlock x f a :=
      iSup_le fun a => le_iSup_of_le a le_sup_left
    refine Set.Subset.trans hle ?_
    simpa only [B.iSup_depthRootBlock_positive x f] using
      RootGroupFamily.iSup_subset_mul_of_exchange (i := B.i) (H := Z)
        (B.depthRootBlock_hasCommutatorRelations x f hS hR hf) (hS.finite_relativeRoots B.i)
        hray hneg hdouble hex ν hν
  have hZA : Z ≤ Subgroup.normalizer (A : Set (rationalPoints G)) :=
    (le_iInf fun a : relativeRoots B.i =>
      B.depthTorusImage_le_normalizer_depthFiltration hT (f 0) x a.val (f a.val)).trans
      (Subgroup.iInf_normalizer_le_normalizer_iSup _)
  have hZP : (Z : Set (rationalPoints G)) * P = (P : Set (rationalPoints G)) * Z :=
    Subgroup.set_mul_normalizer_comm _ _ <|
      (le_iInf fun a : {a : relativeRoots B.i // a.val ∈ positiveRelativeRoots B.i ν} =>
        B.depthTorusImage_le_normalizer_depthFiltration hT (f 0) x a.val.val (f a.val.val)).trans
        (Subgroup.iInf_normalizer_le_normalizer_iSup _)
  change ((Z ⊔ A : Subgroup (rationalPoints G)) : Set (rationalPoints G)) =
    (N : Set (rationalPoints G)) * Z * P
  apply Set.Subset.antisymm
  · rw [sup_comm, Subgroup.coe_mul_of_right_le_normalizer_left _ _ hZA]
    refine (Set.mul_subset_mul_right hcover).trans (le_of_eq ?_)
    rw [mul_assoc ((N : Set (rationalPoints G)) * P), coe_mul_coe]
    rw [mul_assoc (N : Set (rationalPoints G)), ← hZP, ← mul_assoc]
  · have hle (nu : cocharacterLattice B.S) :
        B.concaveRootSpan x f (positiveRelativeRoots B.i nu) ≤ A :=
      iSup_le fun a => le_iSup (fun a : relativeRoots B.i => U(a.val)) a.val
    rintro _ ⟨_, ⟨n, hn, z, hz, rfl⟩, p, hp, rfl⟩
    exact (Z ⊔ A).mul_mem
      ((Z ⊔ A).mul_mem ((show A ≤ Z ⊔ A from le_sup_right) (hle (-ν) hn))
        ((show Z ≤ Z ⊔ A from le_sup_left) hz))
      ((show A ≤ Z ⊔ A from le_sup_right) (hle ν hp))

end MaximalUnramified.BuildingData

/-- The sign product for concave Moy–Prasad groups at positive torus depth. -/
theorem depthMoyPrasadProduct : DepthMoyPrasadProductStatement.{u} := by
  intro F _ _ _ _ G _ B hT x f ν hν hf hf0
  exact B.depthMoyPrasad_eq_negative_image_positive x f hT hν hf hf0

end Langlands.Geometry.Building
