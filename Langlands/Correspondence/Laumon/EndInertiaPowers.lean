import Langlands.Correspondence.Laumon.CompletionGaloisProof
import Langlands.Correspondence.Laumon.CompletionRamificationProof
import Langlands.Correspondence.Laumon.TameInertiaProof
import Langlands.Galois.Local.WildInertiaCommutators
import Langlands.Topology.OpenKernelProcyclicQuotient

/-! # Prime-to-residue-characteristic powers in inertia -/

noncomputable section

open Topology Langlands.LocalGalois.SepClosed Langlands.Ramification.Local

namespace Langlands.Henniart.Laumon

namespace TameRoots

variable {F : Type*} [Field F] {p : ℕ}

private def unitComponentHom (n : TameIndex p) : TameRoots F p →* Fˣ where
  toFun ζ := ζ.unitComponent n
  map_one' := rfl
  map_mul' _ _ := rfl

open scoped BigOperators in
/-- The inverse limit of the groups of roots of unity of order prime to `p` is procyclic. -/
theorem exists_dense_zpowers (hp : p.Prime) :
    ∃ ζ : TameRoots F p, Dense (Subgroup.zpowers ζ : Set (TameRoots F p)) := by
  classical
  let : TopologicalSpace (Fˣ) := ⊥
  let : DiscreteTopology (Fˣ) := ⟨rfl⟩
  let generates (n : TameIndex p) : Set (TameRoots F p) :=
    {ζ | ∀ ξ : TameRoots F p, ξ.unitComponent n ∈ Subgroup.zpowers (ζ.unitComponent n)}
  have hclosed (n : TameIndex p) : IsClosed (generates n) :=
    (isClosed_discrete (s := {g : Fˣ | ∀ ξ : TameRoots F p,
      ξ.unitComponent n ∈ Subgroup.zpowers g})).preimage (continuous_unitComponent n)
  obtain ⟨ζ, hζ⟩ := CompactSpace.iInter_nonempty hclosed (fun s => by
    let m : TameIndex p := ⟨∏ n ∈ s, n.val, Finset.prod_pos (fun n _ => n.property.1),
      hp.prime.not_dvd_finsetProd (fun n _ => n.property.2)⟩
    let fm : TameRoots F p →* Fˣ := unitComponentHom m
    have hμ : fm.range ≤ rootsOfUnity m.val F := by
      rintro _ ⟨ξ, rfl⟩
      exact (mem_rootsOfUnity _ _).mpr (ξ.unitComponent_pow m)
    let : NeZero m.val := ⟨m.property.1.ne'⟩
    let : IsCyclic fm.range := Subgroup.isCyclic_of_le hμ
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := fm.range)
    obtain ⟨ζ, hgζ⟩ := g.property
    refine ⟨ζ, Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => ?_⟩
    intro ξ
    obtain ⟨z, hz⟩ := hg ⟨fm ξ, ξ, rfl⟩
    have he : (ζ.unitComponent m) ^ z = ξ.unitComponent m :=
      (congrArg (fun y : Fˣ => y ^ z) hgζ).trans (congrArg Subtype.val hz)
    have hnm : n.val ∣ m.val := Finset.dvd_prod_of_mem Subtype.val hn
    refine ⟨z, ?_⟩
    rw [← ζ.unitComponent_compat n m hnm, ← ξ.unitComponent_compat n m hnm]
    exact ((powMonoidHom (m.val / n.val)).map_zpow (ζ.unitComponent m) z).symm.trans
      (congrArg (fun a : Fˣ => a ^ (m.val / n.val)) he))
  refine ⟨ζ, fun ξ => ?_⟩
  let H := (Subgroup.zpowers ζ).topologicalClosure
  let : CompactSpace H := isCompact_iff_compactSpace.mp
    ((Subgroup.zpowers ζ).isClosed_topologicalClosure.isCompact)
  let fibers (n : TameIndex p) : Set H := {x | (x : TameRoots F p).unitComponent n = ξ.unitComponent n}
  have hclosed' (n : TameIndex p) : IsClosed (fibers n) :=
    isClosed_eq ((continuous_unitComponent n).comp continuous_subtype_val) continuous_const
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed' (fun s => by
    let m : TameIndex p := ⟨∏ n ∈ s, n.val, Finset.prod_pos (fun n _ => n.property.1),
      hp.prime.not_dvd_finsetProd (fun n _ => n.property.2)⟩
    obtain ⟨z, hz⟩ := (Set.mem_iInter.mp hζ m : ζ ∈ generates m) ξ
    let x : H := ⟨ζ ^ z, (Subgroup.zpowers ζ).le_topologicalClosure ⟨z, rfl⟩⟩
    have hxm : (x : TameRoots F p).unitComponent m = ξ.unitComponent m :=
      ((unitComponentHom m).map_zpow ζ z).trans hz
    refine ⟨x, Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => ?_⟩
    have hnm : n.val ∣ m.val := Finset.dvd_prod_of_mem Subtype.val hn
    change (x : TameRoots F p).unitComponent n = ξ.unitComponent n
    rw [← (x : TameRoots F p).unitComponent_compat n m hnm, hxm, ξ.unitComponent_compat n m hnm])
  have hxξ : (x : TameRoots F p) = ξ := TameRoots.ext (fun n => Set.mem_iInter.mp hx n)
  exact hxξ ▸ x.property

end TameRoots

section Wild

open IsLocalRing ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- Every element of wild inertia has prime-to-residue-characteristic roots in its closed cyclic
subgroup. In a finite quotient its order is a power of the residue characteristic. The images of
powers in the closed cyclic subgroup form a closed set, and contain the element modulo every
finite Galois layer. -/
theorem exists_pow_eq_of_mem_localWildInertia {x : Gal(Ω/K)}
    (hx : x ∈ localWildInertia K Ω) {m : ℕ} (hm : m.Coprime (ringChar 𝓀[K])) :
    ∃ y ∈ (Subgroup.zpowers x).topologicalClosure, y ^ m = x := by
  let H := (Subgroup.zpowers x).topologicalClosure
  let : CompactSpace H := isCompact_iff_compactSpace.mp
    ((Subgroup.zpowers x).isClosed_topologicalClosure.isCompact)
  let P := Set.range fun y : H => (y : Gal(Ω/K)) ^ m
  have hclosed : IsClosed P := (isCompact_range (continuous_subtype_val.pow m)).isClosed
  suffices x ∈ closure P by
    rw [hclosed.closure_eq] at this
    obtain ⟨y, hy⟩ := this
    exact ⟨y, y.property, hy⟩
  apply mem_closure_iff_nhds.mpr
  intro V hV
  have hpre : (fun y : Gal(Ω/K) => y * x) ⁻¹' V ∈ 𝓝 (1 : Gal(Ω/K)) := by
    simpa only [one_mul] using (continuous_mul_const x).continuousAt.preimage_mem_nhds hV
  obtain ⟨L, hL⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp hpre
  let r : Gal(Ω/K) →* Gal(L.toIntermediateField/K) :=
    AlgEquiv.restrictNormalHom L.toIntermediateField
  have hr : r.ker = L.fixingSubgroup := IntermediateField.restrictNormalHom_ker _
  have hrU : (r.ker : Set Gal(Ω/K)) ∈ 𝓝 (1 : Gal(Ω/K)) := by
    rw [hr]
    exact (IntermediateField.fixingSubgroup_isOpen L.toIntermediateField).mem_nhds
      (L.fixingSubgroup.one_mem)
  obtain ⟨a, ha⟩ := exists_pow_mem_of_mem_localWildInertia K Ω hx hrU
  have hpow : (r x) ^ ringChar 𝓀[K] ^ a = 1 := (map_pow r x _).symm.trans ha
  have hcop : m.Coprime (orderOf (r x)) := (hm.pow_right a).of_dvd_right
    (orderOf_dvd_of_pow_eq_one hpow)
  obtain ⟨b, hb⟩ := exists_pow_eq_self_of_coprime hcop
  have hs : (x ^ b) ^ m * x⁻¹ ∈ L.fixingSubgroup := by
    rw [← hr, MonoidHom.mem_ker, map_mul, map_inv, map_pow, map_pow, pow_right_comm, hb,
      mul_inv_cancel]
  have hmem : (x ^ b) ^ m ∈ V := by
    have h := hL hs
    change (x ^ b) ^ m * x⁻¹ * x ∈ V at h
    simpa only [inv_mul_cancel_right] using h
  exact ⟨_, hmem, ⟨⟨x ^ b, (Subgroup.zpowers x).le_topologicalClosure
    (Subgroup.npow_mem_zpowers x b)⟩, rfl⟩⟩

end Wild

section EndInertia

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable (k : Type*) [Field k] [Finite k]

private abbrev CompleteGalois := Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k)
private abbrev CompleteInertia := absoluteInertia (LaurentSeries k) (SeparableClosure (LaurentSeries k))
private abbrev CompleteWild := localWildInertia (LaurentSeries k) (SeparableClosure (LaurentSeries k))

open IsLocalRing ValuativeRel in
private theorem exists_isOpen_subgroup_forall_mul_powers_completeInertia (U : Subgroup (CompleteGalois k))
    (hU : IsOpen (U : Set (CompleteGalois k))) {m : ℕ} (hm0 : 0 < m)
    (hm : m.Coprime (ringChar k)) :
    ∃ V : Subgroup (CompleteGalois k), IsOpen (V : Set (CompleteGalois k)) ∧
      ∀ σ ∈ V, σ ∈ CompleteInertia k → ∃ a ∈ U, a ∈ CompleteInertia k ∧
        ∃ b ∈ U, b ∈ CompleteInertia k ∧ σ = a ^ m * b ^ m := by
  have : Finite (CompleteGalois k ⧸ U) := U.quotient_finite_of_isOpen hU
  let N := U.index.factorial
  have hN (g : CompleteGalois k) : g ^ N ∈ U :=
    Subgroup.pow_mem_of_index_ne_zero_of_dvd U.index_ne_zero_of_finite g
      (fun i hi hiU => Nat.dvd_factorial hi hiU)
  obtain ⟨θ, -, -⟩ := (localTameInertiaQuotient k).1
  let π := θ.toMonoidHom.comp (QuotientGroup.mk' ((CompleteWild k).subgroupOf (CompleteInertia k)))
  have hπ : Continuous π := θ.continuous.comp QuotientGroup.continuous_mk
  have hπs : Function.Surjective π := θ.surjective.comp (QuotientGroup.mk'_surjective _)
  obtain ⟨φ, hφ⟩ := TameRoots.exists_dense_zpowers (F := endConstants k)
    (CharP.char_is_prime k (ringChar k))
  obtain ⟨A, hA, hpowA⟩ := Langlands.exists_isOpen_subgroup_forall_eq_pow_of_dense φ hφ
    (N * m) (Nat.mul_pos (Nat.factorial_pos _) hm0)
  have hπA : IsOpen ((A.comap π : Subgroup (CompleteInertia k)) : Set (CompleteInertia k)) :=
    hA.preimage hπ
  obtain ⟨S, hS, hsub⟩ := (mem_nhds_subtype (CompleteInertia k : Set (CompleteGalois k))
    (1 : CompleteInertia k) _).mp (hπA.mem_nhds ((A.comap π).one_mem))
  obtain ⟨L, hL⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois S).mp hS
  refine ⟨U ⊓ L.fixingSubgroup, hU.inter (IntermediateField.fixingSubgroup_isOpen _), ?_⟩
  intro σ hσ hσI
  let s : CompleteInertia k := ⟨σ, hσI⟩
  obtain ⟨r, hr⟩ := hpowA (π s) (hsub (hL hσ.2 : σ ∈ S))
  obtain ⟨τ, rfl⟩ := hπs r
  let a := τ ^ N
  have ha : (a : CompleteGalois k) ∈ U := hN τ
  let w := (a ^ m)⁻¹ * s
  have hw : (w : CompleteGalois k) ∈ U := U.mul_mem (U.inv_mem (U.pow_mem ha _)) hσ.1
  have he : π w = 1 := by
    change π (((τ ^ N) ^ m)⁻¹ * s) = 1
    rw [map_mul, map_inv, map_pow, map_pow, ← pow_mul, hr, inv_mul_cancel]
  have hwild : (w : CompleteGalois k) ∈ CompleteWild k := by
    change θ (QuotientGroup.mk w) = 1 at he
    exact (QuotientGroup.eq_one_iff w).mp (θ.injective (he.trans θ.map_one.symm))
  have hchar : ringChar 𝓀[LaurentSeries k] = ringChar k := by
    let e := (Langlands.LocalField.Laurent.residueEquiv k).toRingHom
    exact ringChar.eq_iff.2 ((e.charP_iff_charP _).mpr (ringChar.charP k))
  obtain ⟨b, hb, hbm⟩ := exists_pow_eq_of_mem_localWildInertia hwild (hchar ▸ hm)
  have hc : (Subgroup.zpowers (w : CompleteGalois k)).topologicalClosure ≤ U ⊓ CompleteInertia k :=
    (Subgroup.zpowers (w : CompleteGalois k)).topologicalClosure_minimal
      (Subgroup.zpowers_le_of_mem ⟨hw, w.property⟩)
      ((U.isClosed_of_isOpen hU).inter (isClosed_absoluteInertia _ _))
  exact ⟨a, ha, a.property, b, (hc hb).1, (hc hb).2, by
    rw [hbm]
    change (s : CompleteGalois k) = (a : CompleteGalois k) ^ m *
      (((a : CompleteGalois k) ^ m)⁻¹ * s)
    rw [mul_inv_cancel_left]⟩

/-- For an open subgroup `U` of the Galois group of the end field, the inertia in some open
subgroup consists of products of two `m`-th powers of elements of `U` in inertia, when `m` is
positive and coprime to the residue characteristic. -/
theorem exists_isOpen_subgroup_forall_mul_powers_endInertia
    (U : Subgroup Gal(endGenericClosure k/endField k))
    (hU : IsOpen (U : Set Gal(endGenericClosure k/endField k)))
    {m : ℕ} (hm0 : 0 < m) (hm : m.Coprime (ringChar k)) :
    ∃ V : Subgroup Gal(endGenericClosure k/endField k),
      IsOpen (V : Set Gal(endGenericClosure k/endField k)) ∧
      ∀ σ ∈ V, σ ∈ (endUnramifiedField k).fixingSubgroup →
        ∃ a ∈ U, a ∈ (endUnramifiedField k).fixingSubgroup ∧
          ∃ b ∈ U, b ∈ (endUnramifiedField k).fixingSubgroup ∧ σ = a ^ m * b ^ m := by
  have h := henselianCompletionGalois k
  have hI := (henselianCompletionRamification k).1
  obtain ⟨V, hV, hp⟩ := exists_isOpen_subgroup_forall_mul_powers_completeInertia k
    (U.comap (completionRestriction k)) (hU.preimage h.continuous) hm0 hm
  refine ⟨V.map (completionRestriction k), h.isOpenMap _ hV, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩ hσI
  obtain ⟨τ, hτ, he⟩ := Subgroup.mem_map.mp (hI ▸ hσI)
  have hσI' : σ ∈ CompleteInertia k := h.injective he ▸ hτ
  obtain ⟨a, ha, haI, b, hb, hbI, rfl⟩ := hp σ hσ hσI'
  exact ⟨_, ha, hI ▸ Subgroup.mem_map.mpr ⟨a, haI, rfl⟩,
    _, hb, hI ▸ Subgroup.mem_map.mpr ⟨b, hbI, rfl⟩, by rw [map_mul, map_pow, map_pow]⟩

end EndInertia

end Langlands.Henniart.Laumon
