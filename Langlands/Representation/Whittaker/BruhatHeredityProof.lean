import Langlands.Representation.Whittaker.BruhatHeredityStatement
import Langlands.Representation.Whittaker.LocalizationDual
import Langlands.Representation.Jacquet.LocalizationExactnessProof
import Langlands.Representation.Induction.CompactLocallyConstant
import Langlands.Representation.Induction.CompactCoinvariantBijectivityProof
import Langlands.Analysis.Local.CompactOpenCoverUnimodularityProof
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Whittaker heredity by compact averaging and the open orbit -/

noncomputable section
open scoped Classical
namespace Langlands.Whittaker
open Induction Representation

universe g m v

namespace Heredity

variable {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [T2Space G] [LocallyCompactSpace G] {P U : Subgroup G}
  {V : Type v} [AddCommGroup V] [Module ℂ V]

omit [T2Space G] in
private theorem small (hu : IsClosed (U : Set G)) (O : Set U) (ho : IsOpen O)
    (h1 : 1 ∈ O) :
    ∃ K : OpenSubgroup U, IsCompact (K : Set U) ∧ (K : Set U) ⊆ O := by
  let : LocallyCompactSpace U := hu.locallyCompactSpace
  obtain ⟨D, hD, hD1⟩ := exists_compact_mem_nhds (1 : U)
  obtain ⟨B, hb, hb1, hsub⟩ := mem_nhds_iff.mp (Filter.inter_mem (ho.mem_nhds h1) hD1)
  obtain ⟨A, hA, rfl⟩ := isOpen_induced_iff.mp hb1
  obtain ⟨J, hJ⟩ := NonarchimedeanGroup.is_nonarchimedean A (hA.mem_nhds
    (show (1 : G) ∈ A from hsub))
  let K := OpenSubgroup.comap U.subtype continuous_subtype_val J
  have hK : (K : Set U) ⊆ O ∩ D := fun _ hk => hb (hJ hk)
  exact ⟨K, hD.of_isClosed_subset K.isClosed (hK.trans Set.inter_subset_right),
    hK.trans Set.inter_subset_left⟩

omit [T2Space G] in
private theorem contain (hu : IsClosed (U : Set G))
    (hl : Jacquet.Localization.IsLimitOfCompactSubgroups U)
    {C : Set U} (hc : IsCompact C) :
    ∃ K : OpenSubgroup U, IsCompact (K : Set U) ∧ C ⊆ (K : Set U) := by
  obtain ⟨J, hj, _⟩ := small hu Set.univ isOpen_univ (Set.mem_univ _)
  obtain ⟨K, hk, hsub⟩ := hl _ (hc.union hj)
  have ho := K.isOpen_of_mem_nhds (g := (1 : U))
    (Filter.mem_of_superset (J.isOpen.mem_nhds J.one_mem)
      (Set.subset_union_right.trans hsub))
  exact ⟨⟨K, ho⟩, hk, Set.subset_union_left.trans hsub⟩

omit [NonarchimedeanGroup G] [T2Space G] in
/-- On a compact part of a cell the right coordinates can be kept compact. -/
private theorem coordinates (hu : IsClosed (U : Set G)) {r : G}
    (hop : IsOpenMap (Set.rangeFactorization (cellMap P U r)))
    {C : Set G} (hc : IsCompact C) (hsub : C ⊆ Set.range (cellMap P U r)) :
    ∃ D : Set U, IsCompact D ∧ ∀ x ∈ C, ∃ p : P, ∃ u ∈ D, (p : G) * r * (u : G) = x := by
  let : LocallyCompactSpace U := hu.locallyCompactSpace
  let R := Set.range (cellMap P U r)
  let q : P × U → R := Set.rangeFactorization (cellMap P U r)
  have hC : IsCompact ((Subtype.val : R → G) ⁻¹' C) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Set.image_preimage_eq_of_subset]
    · exact hc
    · exact fun x hx => ⟨⟨x, hsub hx⟩, rfl⟩
  choose a ha using (show Function.Surjective q from Set.rangeFactorization_surjective)
  choose B hB hn using fun x : R => exists_compact_mem_nhds (a x).2
  have hn' (x : R) : q '' (Prod.snd ⁻¹' B x) ∈ nhds x := by
    simpa only [ha x] using (show IsOpenMap q from hop).image_mem_nhds
      (continuous_snd.continuousAt (x := a x) (hn x))
  obtain ⟨I, _, hI⟩ := hC.elim_nhds_subcover _ (fun x _ => hn' x)
  refine ⟨⋃ y ∈ I, B y, I.isCompact_biUnion (fun y _ => hB y), ?_⟩
  intro x hx
  obtain ⟨y, hy, ⟨p, u⟩, hu', he⟩ := Set.mem_iUnion₂.mp (hI (show (⟨x,hsub hx⟩ : R) ∈
    (Subtype.val : R → G) ⁻¹' C from hx))
  exact ⟨p, u, Set.mem_iUnion₂.mpr ⟨y, hy, hu'⟩, congrArg Subtype.val he⟩

variable (τ : Representation ℂ P V) (χ : U →* ℂˣ)

private abbrev action := twist χ⁻¹ ((smoothInduced P τ).comp U.subtype)

omit [T2Space G] [LocallyCompactSpace G] in
private theorem smooth (hχ : IsOpen (χ.ker : Set U)) : IsSmooth (action τ χ) := by
  have hker : (χ⁻¹).ker = χ.ker := by ext u; simp
  exact (isSmooth_twist_iff χ⁻¹ _ (hker.symm ▸ hχ : IsOpen ((χ⁻¹).ker : Set U))).mpr
    (isSmooth_comp U.subtype continuous_subtype_val (smoothInduced_smooth P τ))

private def value (x : G) : SmoothFunctions P τ →ₗ[ℂ] V where
  toFun f := eval P τ f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [T2Space G] [LocallyCompactSpace G] in
private theorem average (hχ : IsOpen (χ.ker : Set U))
    (K : OpenSubgroup U) (hk : IsCompact (K : Set U)) (f : SmoothFunctions P τ) :
    ∃ f' : SmoothFunctions P τ,
      Coinvariants.mk (action τ χ) f' = Coinvariants.mk (action τ χ) f ∧
      (∀ (x : G) (k : U), k ∈ K → eval P τ f' (x * k) = (χ k : ℂ) • eval P τ f' x) ∧
      ∀ x : G, eval P τ f' x ≠ 0 → ∃ k : U, k ∈ K ∧ eval P τ f (x * k) ≠ 0 := by
  let ρ := action τ χ
  let σ := ρ.comp K.toSubgroup.subtype
  let : Finite (Compact.orbit σ f) := Compact.finite_orbit_of_smooth ρ (smooth τ χ hχ) K hk f
  let t := Compact.orbitMean σ f
  refine ⟨t, ?_, ?_, ?_⟩
  · apply sub_eq_zero.mp
    rw [← map_sub, Coinvariants.mk_eq_zero]
    apply coinvariants_ker_comp_subgroup_le ρ K.toSubgroup
    rw [← Coinvariants.mk_eq_zero, map_sub]
    exact sub_eq_zero.mpr (Compact.mk_orbitMean σ f)
  · intro x k h
    have he := congrArg (value τ x) (Compact.orbitMean_invariant σ f ⟨k,h⟩)
    change ((χ k)⁻¹ : ℂˣ).val • eval P τ t (x * k) = eval P τ t x at he
    rw [← he, smul_smul, Units.mul_inv, one_smul]
  · intro x hx
    by_contra! hn
    let := Fintype.ofFinite (Compact.orbit σ f)
    have hz (z : Compact.orbit σ f) : value τ x z.val = 0 := by
      obtain ⟨k, he⟩ := z.property
      rw [← he]
      change ((χ k.val)⁻¹ : ℂˣ).val • eval P τ f (x * (k.val : G)) = 0
      rw [hn k.val k.property, smul_zero]
    apply hx
    change value τ x (Compact.orbitMean σ f) = 0
    rw [Compact.orbitMean_eq_finiteMean]
    simp only [Compact.finiteMean, map_smul, map_sum, hz, Finset.sum_const_zero, smul_zero]

omit [T2Space G] in
/-- Remove the last cell of an open initial union modulo twisted relations. -/
private theorem removeCell (hu : IsClosed (U : Set G))
    (hl : Jacquet.Localization.IsLimitOfCompactSubgroups U)
    (hχ : IsOpen (χ.ker : Set U)) {C : Set G} (hc : IsCompact C)
    (hcover : ∀ x : G, ∃ p : P, ∃ y ∈ C, (p : G) * y = x)
    (O : Set G) (ho : IsOpen O) (hstable : ∀ y ∈ O, ∀ (p : P) (u : U), (p : G) * y * u ∈ O)
    (r : G) (hop : IsOpenMap (Set.rangeFactorization (cellMap P U r)))
    (hobs : ∃ (p : P) (u : U), (p : G) * r = r * u ∧ τ p = 1 ∧ χ u ≠ 1)
    (f : SmoothFunctions P τ)
    (hf : ∀ x, eval P τ f x ≠ 0 → x ∉ O → x ∈ Set.range (cellMap P U r)) :
    ∃ f' : SmoothFunctions P τ,
      Coinvariants.mk (action τ χ) f' = Coinvariants.mk (action τ χ) f ∧
      ∀ x, eval P τ f' x ≠ 0 → x ∈ O := by
  have hzero := ((eval_isLocallyConstant P τ f).isOpen_fiber 0).isClosed_compl
  have hC := (hc.inter_right hzero).inter_right ho.isClosed_compl
  obtain ⟨D, hD, hcoord⟩ := coordinates hu hop hC
    (fun x hx => hf x hx.1.2 hx.2)
  obtain ⟨p, u, he, ht, hn⟩ := hobs
  obtain ⟨K, hK, hsub⟩ := contain hu hl (hD.insert u)
  obtain ⟨f', heq, hcov, hs⟩ := average τ χ hχ K hK f
  have hz : eval P τ f' r = 0 := by
    have ha := hcov r u (hsub (Set.mem_insert _ _))
    rw [← he, eval_covariant, ht, Module.End.one_apply] at ha
    have hb : ((χ u : ℂ) - 1) • eval P τ f' r = 0 := by
      rw [sub_smul, one_smul, ← ha, sub_self]
    exact (smul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr (mt Units.val_eq_one.mp hn))
  refine ⟨f', heq, ?_⟩
  intro x hx
  obtain ⟨k, hk, hxk⟩ := hs x hx
  obtain ⟨a, y, hy, hey⟩ := hcover (x * k)
  have hy' : eval P τ f y ≠ 0 := by
    intro hy0
    apply hxk
    rw [← hey, eval_covariant, hy0, map_zero]
  by_contra hxo
  have hyo : y ∉ O := fun hyO => hxo (by
    simpa only [hey, Subgroup.coe_inv, mul_inv_cancel_right] using hstable y hyO a k⁻¹)
  obtain ⟨b, v, hv, hb⟩ := hcoord y ⟨⟨hy, hy'⟩, hyo⟩
  have hvK : v ∈ K := hsub (Set.mem_insert_of_mem _ hv)
  have hyz : eval P τ f' y = 0 := by
    rw [← hb, hcov _ v hvK, eval_covariant, hz, map_zero, smul_zero]
  have hz' := hcov x k hk
  rw [← hey, eval_covariant, hyz, map_zero] at hz'
  exact (smul_ne_zero (χ k).ne_zero hx) hz'.symm

omit [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G] in
private theorem inCell {x y : G} (hy : y ∈ Set.range (cellMap P U x))
    (p : P) (u : U) : (p : G) * y * u ∈ Set.range (cellMap P U x) := by
  obtain ⟨⟨a,b⟩, rfl⟩ := hy
  exact ⟨(p*a,b*u), by simp only [cellMap, Subgroup.coe_mul, mul_assoc]⟩

omit [T2Space G] in
/-- Every twisted class has a representative supported on the open cell. -/
private theorem reduce (hu : IsClosed (U : Set G))
    (hl : Jacquet.Localization.IsLimitOfCompactSubgroups U)
    (hχ : IsOpen (χ.ker : Set U)) {C : Set G} (hc : IsCompact C)
    (hcover : ∀ x : G, ∃ p : P, ∃ y ∈ C, (p : G) * y = x)
    {w : G} (hcell : HasBruhatCells P U w)
    (hobs : ∀ x : G, x ∉ Set.range (cellMap P U w) →
      ∃ (p : P) (u : U), (p : G) * x = x * u ∧ τ p = 1 ∧ χ u ≠ 1)
    (f : SmoothFunctions P τ) :
    ∃ f' : SmoothFunctions P τ,
      Coinvariants.mk (action τ χ) f' = Coinvariants.mk (action τ χ) f ∧
      ∀ x, eval P τ f' x ≠ 0 → x ∈ Set.range (cellMap P U w) := by
  obtain ⟨n, r, rfl, hfull, hd, ho, hop⟩ := hcell
  let O := fun i : Fin (n+1) => {x : G | ∃ j ≤ i, x ∈ Set.range (cellMap P U (r j))}
  have aux (i : Fin (n+1)) (t : SmoothFunctions P τ)
      (ht : ∀ x, eval P τ t x ≠ 0 → x ∈ O i) :
      ∃ t' : SmoothFunctions P τ,
        Coinvariants.mk (action τ χ) t' = Coinvariants.mk (action τ χ) t ∧
        ∀ x, eval P τ t' x ≠ 0 → x ∈ Set.range (cellMap P U (r 0)) := by
    induction i using Fin.induction generalizing t with
    | zero =>
      refine ⟨t, rfl, ?_⟩
      intro x hx
      obtain ⟨j,hj,h⟩ := ht x hx
      rwa [le_antisymm hj (Fin.zero_le j)] at h
    | succ i ih =>
      have hstable (x) (hx : x ∈ O i.castSucc) (p : P) (u : U) :
          (p : G) * x * u ∈ O i.castSucc := by
        obtain ⟨j,hj,h⟩ := hx
        exact ⟨j, hj, inCell h p u⟩
      have hr : r i.succ ∉ Set.range (cellMap P U (r 0)) :=
        Set.disjoint_left.mp (hd i.succ 0 (Fin.succ_ne_zero i))
          (show r i.succ ∈ Set.range (cellMap P U (r i.succ)) from
            ⟨(1,1), by simp [cellMap]⟩)
      obtain ⟨t',he,h'⟩ := removeCell τ χ hu hl hχ hc hcover _ (ho i.castSucc) hstable
        (r i.succ) (hop _) (hobs _ hr) t (by
          intro x hx hn
          obtain ⟨j,hj,h⟩ := ht x hx
          have hne : ¬ j ≤ i.castSucc := fun hle => hn ⟨j, hle, h⟩
          have hj' : j = i.succ := le_antisymm hj (show i.val + 1 ≤ j.val from lt_of_not_ge hne)
          rwa [hj'] at h)
      obtain ⟨t'',he',h''⟩ := ih t' h'
      exact ⟨t'', he'.trans he, h''⟩
  apply aux (Fin.last n) f
  intro x _
  obtain ⟨i, hi⟩ := hfull x
  exact ⟨i, Fin.le_last i, hi⟩

section Orbit

variable (w : G)

private def stabilizer (P U : Subgroup G) (w : G) : Subgroup U :=
  P.comap ((MulAut.conj w).toMonoidHom.comp U.subtype)

private def conjugate (P U : Subgroup G) (w : G) : stabilizer P U w →* P :=
  (((MulAut.conj w).toMonoidHom.comp U.subtype).comp
    (stabilizer P U w).subtype).codRestrict P (fun s => s.property)

omit [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G] in
private theorem conjugate_mul (s : stabilizer P U w) :
    (conjugate P U w s : G) * w = w * (s.val : G) := by
  change w * (s.val : G) * w⁻¹ * w = _
  rw [inv_mul_cancel_right]

omit [T2Space G] [LocallyCompactSpace G] in
private theorem closedStabilizer (hp : IsClosed (P : Set G)) :
    IsClosed (stabilizer P U w : Set U) :=
  hp.preimage (show Continuous (fun u : U => w * (u : G) * w⁻¹) by fun_prop)

omit [T2Space G] [LocallyCompactSpace G] in
private theorem continuousConjugate :
    Continuous (conjugate P U w) :=
  (show Continuous (fun s : stabilizer P U w => w * (s.val : G) * w⁻¹) by fun_prop
    ).subtype_mk (fun s => s.property)

omit [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G] in
private theorem sameCoset {X : Type g} [Group X] (H : Subgroup X) (x y : X) :
    quotientMap H x = quotientMap H y ↔ y * x⁻¹ ∈ H :=
  ⟨fun h => QuotientGroup.rightRel_apply.mp (Quotient.exact h),
    fun h => Quotient.sound (QuotientGroup.rightRel_apply.mpr h)⟩

omit [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G] in
private theorem orbitEq (P : Subgroup G) (u v : U) :
    quotientMap P (w * u) = quotientMap P (w * v) ↔
    quotientMap (stabilizer P U w) u = quotientMap (stabilizer P U w) v := by
  rw [sameCoset, sameCoset]
  change _ ↔ w * ((v * u⁻¹ : U) : G) * w⁻¹ ∈ P
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc]

omit [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G] in
private theorem coset (p : P) (x : G) : quotientMap P ((p : G) * x) = quotientMap P x := by
  symm
  rw [sameCoset, mul_inv_cancel_right]
  exact p.property

omit [T2Space G] [LocallyCompactSpace G] in
private theorem charLC (hχ : IsOpen (χ.ker : Set U)) : IsLocallyConstant χ := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro u
  refine ⟨(fun x => u⁻¹ * x) ⁻¹' (χ.ker : Set U), hχ.preimage (by fun_prop),
    show u⁻¹ * u ∈ χ.ker by simp, ?_⟩
  intro x hx
  have h : χ (u⁻¹ * x) = 1 := hx
  rw [map_mul, map_inv, inv_mul_eq_one] at h
  exact h.symm

omit [T2Space G] [LocallyCompactSpace G] in
private theorem orbitLC (hs : IsSmooth τ) (z : V) :
    IsLocallyConstant fun p => τ p z := by
  obtain ⟨K,hK⟩ := hs z
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  refine ⟨(fun x => p⁻¹ * x) ⁻¹' (K : Set P), K.isOpen.preimage (by fun_prop),
    show p⁻¹ * p ∈ K by simp, ?_⟩
  intro x hx
  have he : τ (p⁻¹ * x) z = z := hK ⟨_,hx⟩
  calc
    τ x z = τ p (τ (p⁻¹ * x) z) := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    _ = _ := by rw [he]

private abbrev fiber := twist (χ⁻¹.comp (stabilizer P U w).subtype)
  (τ.comp (conjugate P U w))

variable (t : CompactFunctions (stabilizer P U w) (fiber τ χ w))

private def untwist (u : U) : V :=
  (χ u : ℂ) • eval _ (fiber τ χ w) t.val u

omit [T2Space G] [LocallyCompactSpace G] in
private theorem untwistCov (s : stabilizer P U w) (u : U) :
    untwist τ χ w t (s.val * u) = τ (conjugate P U w s) (untwist τ χ w t u) := by
  unfold untwist
  rw [eval_covariant, map_mul, Units.val_mul, map_smul]
  change ((χ s.val : ℂ) * (χ u : ℂ)) • (((χ s.val)⁻¹ : ℂˣ).val •
    τ (conjugate P U w s) _) = _
  rw [smul_smul, mul_comm (χ s.val : ℂ), mul_assoc, Units.mul_inv, mul_one]

omit [T2Space G] [LocallyCompactSpace G] in
private theorem compatible (a b : P) (u v : U)
    (he : (a : G) * w * u = (b : G) * w * v) :
    τ a (untwist τ χ w t u) = τ b (untwist τ χ w t v) := by
  have hc : w * ((v * u⁻¹ : U) : G) * w⁻¹ = ((b⁻¹ * a : P) : G) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    calc
      _ = (b : G)⁻¹ * ((b : G) * w * v) * (u : G)⁻¹ * w⁻¹ := by simp [mul_assoc]
      _ = _ := by rw [← he]; simp [mul_assoc]
  let s : stabilizer P U w := ⟨v * u⁻¹, show w * ((v * u⁻¹ : U) : G) * w⁻¹ ∈ P from
    hc.symm ▸ (b⁻¹ * a).property⟩
  have hs : conjugate P U w s = b⁻¹ * a := Subtype.ext hc
  have hsv : s.val * u = v := inv_mul_cancel_right v u
  rw [← hsv, untwistCov, ← Module.End.mul_apply, ← map_mul, hs, mul_inv_cancel_left]

private def extend (x : G) : V :=
  if hx : x ∈ Set.range (cellMap P U w) then
    τ hx.choose.1 (untwist τ χ w t hx.choose.2)
  else 0

omit [T2Space G] [LocallyCompactSpace G] in
private theorem extend_cell (p : P) (u : U) :
    extend τ χ w t ((p : G) * w * u) = τ p (untwist τ χ w t u) := by
  have hx : (p : G) * w * u ∈ Set.range (cellMap P U w) := ⟨(p,u),rfl⟩
  rw [extend, dite_eq_left hx]
  exact compatible τ χ w t _ _ _ _ hx.choose_spec

omit [T2Space G] [LocallyCompactSpace G] in
private theorem extend_support (x : G) (hx : extend τ χ w t x ≠ 0) :
    x ∈ Set.range (cellMap P U w) := by
  by_contra h
  exact hx (dite_eq_right h)

omit [T2Space G] [LocallyCompactSpace G] in
private theorem extend_covariant (p : P) (x : G) :
    extend τ χ w t ((p : G) * x) = τ p (extend τ χ w t x) := by
  by_cases hx : x ∈ Set.range (cellMap P U w)
  · obtain ⟨⟨a,u⟩,rfl⟩ := hx
    change extend τ χ w t ((p : G) * ((a : G) * w * u)) = τ p (extend τ χ w t ((a : G) * w * u))
    rw [← mul_assoc, ← mul_assoc, ← Subgroup.coe_mul, extend_cell, extend_cell,
      map_mul, Module.End.mul_apply]
  · have hn : (p : G) * x ∉ Set.range (cellMap P U w) := fun he => hx (by
      simpa only [Subgroup.coe_inv, inv_mul_cancel_left, Subgroup.coe_one, mul_one] using
        inCell he p⁻¹ 1)
    rw [extend, dite_eq_right hn, extend, dite_eq_right hx, map_zero]

omit [T2Space G] in
private theorem projected (hp : IsClosed (P : Set G)) (hu : IsClosed (U : Set G)) :
    ∃ D : Set U, IsCompact D ∧
      quotientSupport P (extend τ χ w t) ⊆ (fun u : U => quotientMap P (w * u)) '' D := by
  let : LocallyCompactSpace U := hu.locallyCompactSpace
  obtain ⟨D,hD,hq⟩ := QuotientIntegration.leftQuotient_exists_isCompact_image
    _ (closedStabilizer (U := U) w hp)
    (show IsCompact (quotientSupport _ (eval _ (fiber τ χ w) t.val)) from t.property)
  refine ⟨D, hD, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨⟨p,u⟩,rfl⟩ := extend_support τ χ w t x hx
  change extend τ χ w t ((p : G) * w * u) ≠ 0 at hx
  have hmem : quotientMap (stabilizer P U w) u ∈ quotientSupport _ (eval _ (fiber τ χ w) t.val) := by
    refine ⟨u, ?_, rfl⟩
    intro h
    apply hx
    rw [extend_cell, untwist, h, smul_zero, map_zero]
  rw [← hq] at hmem
  obtain ⟨v,hv,he⟩ := hmem
  refine ⟨v, hv, ?_⟩
  change quotientMap P (w * v) = quotientMap P ((p : G) * w * u)
  rw [mul_assoc, coset, orbitEq]
  exact he

omit [T2Space G] [LocallyCompactSpace G] in
private theorem localOnCell (hχ : IsOpen (χ.ker : Set U)) (hs : IsSmooth τ) :
    IsLocallyConstant (extend τ χ w t ∘ cellMap P U w) := by
  have hlc : IsLocallyConstant (untwist τ χ w t) :=
    (charLC χ hχ).comp₂ (eval_isLocallyConstant _ _ t.val) (fun c z => (c : ℂ) • z)
  apply (IsLocallyConstant.iff_exists_open _).mpr
  rintro ⟨p,u⟩
  obtain ⟨A, hA, ha, hA'⟩ := (IsLocallyConstant.iff_exists_open _).mp
    (orbitLC τ hs (untwist τ χ w t u)) p
  obtain ⟨B, hB, hb, hB'⟩ := (IsLocallyConstant.iff_exists_open _).mp hlc u
  refine ⟨A ×ˢ B, hA.prod hB, ⟨ha,hb⟩, ?_⟩
  rintro ⟨p',u'⟩ ⟨ha',hb'⟩
  simp only [Function.comp_apply, cellMap, extend_cell, hB' u' hb']
  exact hA' p' ha'

omit [T2Space G] in
private theorem extendLC (hp : IsClosed (P : Set G)) (hu : IsClosed (U : Set G))
    (hχ : IsOpen (χ.ker : Set U)) (hs : IsSmooth τ) (hop : IsOpenMap (cellMap P U w)) :
    IsLocallyConstant (extend τ χ w t) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  by_cases hx : x ∈ Set.range (cellMap P U w)
  · obtain ⟨a,rfl⟩ := hx
    obtain ⟨A,hA,ha,he⟩ := (IsLocallyConstant.iff_exists_open _).mp
      (localOnCell τ χ w t hχ hs) a
    refine ⟨cellMap P U w '' A, hop _ hA, ⟨a,ha,rfl⟩, ?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact he b hb
  · let : T2Space (LeftQuotient P) := QuotientIntegration.leftQuotient_t2Space P hp
    have hcont : Continuous (quotientMap P) :=
      (QuotientIntegration.leftQuotient_isOpenQuotientMap P).continuous
    obtain ⟨D, hD, hsub⟩ := projected τ χ w t hp hu
    let B := (fun u : U => quotientMap P (w * u)) '' D
    have hc : IsClosed B :=
      (hD.image (hcont.comp (show Continuous (fun u : U => w * (u : G)) by fun_prop))).isClosed
    have hnx : quotientMap P x ∉ B := by
      rintro ⟨u, _, he⟩
      have h := (sameCoset P (w * u) x).mp he
      exact hx ⟨(⟨_,h⟩,u), by simp [cellMap, mul_assoc]⟩
    have hz (y : G) (hy : quotientMap P y ∉ B) : extend τ χ w t y = 0 :=
      by_contra fun hn => hy (hsub ⟨y,hn,rfl⟩)
    exact ⟨quotientMap P ⁻¹' Bᶜ, hc.isOpen_compl.preimage hcont, hnx,
      fun y hy => (hz y hy).trans (hz x hnx).symm⟩

private theorem compactSupport {X : Type g} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] (H : Subgroup X) (σ : Representation ℂ H V)
    (f : X → V) (hcov : ∀ (p : H) (x : X), f ((p : X) * x) = σ p (f x))
    (hc : IsLocallyConstant f) {D : Set (LeftQuotient H)} (hD : IsCompact D)
    (hsub : quotientSupport H f ⊆ D) : IsCompact (quotientSupport H f) := by
  apply hD.of_isClosed_subset _ hsub
  apply (isQuotientMap_quotient_mk' (s := QuotientGroup.rightRel H)).isCoinducing.isClosed_preimage.mp
  have he : quotientMap H ⁻¹' quotientSupport H f = {x | f x = 0}ᶜ :=
    Set.ext (fun x => quotientMap_mem_quotientSupport_iff_of_covariant H σ f hcov x)
  change IsClosed (quotientMap H ⁻¹' quotientSupport H f)
  rw [he]
  exact (hc.isOpen_fiber 0).isClosed_compl

omit [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G] in
private theorem eval_ext {f f' : SmoothFunctions P τ}
    (he : ∀ x, eval P τ f x = eval P τ f' x) : f = f' :=
  Subtype.ext (Subtype.ext (funext he))

omit [T2Space G] [LocallyCompactSpace G] in
private theorem extend_unique (f : SmoothFunctions P τ)
    (hsupp : ∀ x, eval P τ f x ≠ 0 → x ∈ Set.range (cellMap P U w))
    (hcell : ∀ u : U, eval P τ f (w * u) = untwist τ χ w t u) :
    ∀ x, extend τ χ w t x = eval P τ f x := by
  intro x
  by_cases hx : x ∈ Set.range (cellMap P U w)
  · obtain ⟨⟨p,u⟩,rfl⟩ := hx
    change extend τ χ w t ((p : G) * w * u) = eval P τ f ((p : G) * w * u)
    rw [extend_cell, mul_assoc, eval_covariant, hcell]
  · rw [extend, dite_eq_right hx]
    exact (not_ne_iff.mp (mt (hsupp x) hx)).symm

omit [T2Space G] in
private theorem extension (hp : IsClosed (P : Set G)) (hu : IsClosed (U : Set G))
    (hχ : IsOpen (χ.ker : Set U)) (hs : IsSmooth τ) (hop : IsOpenMap (cellMap P U w)) :
    ∃ j : (compactInduced _ (fiber τ χ w)).IntertwiningMap (action τ χ),
      Function.Injective j ∧ ∀ t x, eval P τ (j t) x = extend τ χ w t x := by
  have hfun (a : CompactFunctions _ (fiber τ χ w)) :
      ∃ f : SmoothFunctions P τ, ∀ x, eval P τ f x = extend τ χ w a x := by
    obtain ⟨D, hD, hsub⟩ := projected τ χ w a hp hu
    have hcont : Continuous (quotientMap P) :=
      (QuotientIntegration.leftQuotient_isOpenQuotientMap P).continuous
    have hc := hD.image (hcont.comp (show Continuous (fun u : U => w * (u : G)) by fun_prop))
    have hlc := extendLC τ χ w a hp hu hχ hs hop
    have hcov := extend_covariant τ χ w a
    exact ⟨(compactFunctionOfLocallyConstant P hp τ _ hcov hlc
      (compactSupport P τ _ hcov hlc hc hsub)).val, fun _ => rfl⟩
  choose j hj using hfun
  have hjw (a : CompactFunctions _ (fiber τ χ w)) (u : U) :
      eval P τ (j a) (w * u) = untwist τ χ w a u := by
    rw [hj]
    simpa only [Subgroup.coe_one, one_mul, map_one, Module.End.one_apply] using
      extend_cell τ χ w a 1 u
  have hinj : Function.Injective j := by
    intro a b he
    apply Subtype.ext
    apply eval_ext
    intro u
    have h := (hjw a u).symm.trans ((congrArg (value τ (w * u)) he).trans (hjw b u))
    exact (smul_right_injective _ (χ u).ne_zero) h
  let T : (compactInduced _ (fiber τ χ w)).IntertwiningMap (action τ χ) :=
    { toFun := j
      map_add' := by
        intro a b
        apply eval_ext
        intro x
        change eval P τ (j (a + b)) x = eval P τ (j a) x + eval P τ (j b) x
        rw [hj, hj, hj]
        by_cases hx : x ∈ Set.range (cellMap P U w)
        · obtain ⟨⟨p,u⟩,rfl⟩ := hx
          simp only [cellMap, extend_cell, untwist]
          exact (congrArg (τ p) (smul_add (χ u : ℂ)
            (eval _ (fiber τ χ w) a.val u) (eval _ (fiber τ χ w) b.val u))).trans
              (map_add _ _ _)
        · simp only [extend, dite_eq_right hx, add_zero]
      map_smul' := by
        intro c a
        apply eval_ext
        intro x
        change eval P τ (j (c • a)) x = c • eval P τ (j a) x
        rw [hj, hj]
        by_cases hx : x ∈ Set.range (cellMap P U w)
        · obtain ⟨⟨p,u⟩,rfl⟩ := hx
          simp only [cellMap, extend_cell, untwist]
          exact (congrArg (τ p) (smul_comm (χ u : ℂ) c
            (eval _ (fiber τ χ w) a.val u))).trans (map_smul _ _ _)
        · simp only [extend, dite_eq_right hx, smul_zero]
      isIntertwining' := by
        intro k
        apply LinearMap.ext
        intro a
        apply eval_ext
        intro x
        change eval P τ (j (compactInduced _ (fiber τ χ w) k a)) x =
          eval P τ (action τ χ k (j a)) x
        rw [hj]
        apply extend_unique τ χ w _ _ _ _ x
        · intro y hy
          have h : extend τ χ w a (y * k) ≠ 0 := by
            intro he
            apply hy
            change ((χ k)⁻¹ : ℂˣ).val • eval P τ (j a) (y * k) = 0
            rw [hj, he, smul_zero]
          simpa only [Subgroup.coe_one, one_mul, Subgroup.coe_inv, mul_inv_cancel_right]
            using inCell (extend_support τ χ w a _ h) 1 k⁻¹
        · intro u
          change ((χ k)⁻¹ : ℂˣ).val • eval P τ (j a) (w * u * k) =
            (χ u : ℂ) • eval _ (fiber τ χ w) a.val (u * k)
          rw [mul_assoc, ← Subgroup.coe_mul, hjw, untwist, map_mul, Units.val_mul,
            smul_smul, mul_comm (χ u : ℂ), ← mul_assoc, Units.inv_mul, one_mul] }
  exact ⟨T, hinj, hj⟩

omit [T2Space G] in
private theorem restriction (hp : IsClosed (P : Set G)) (hu : IsClosed (U : Set G))
    (hχ : IsOpen (χ.ker : Set U)) {C : Set G} (hc : IsCompact C)
    (hcover : ∀ x : G, ∃ p : P, ∃ y ∈ C, (p : G) * y = x)
    (hop : IsOpenMap (Set.rangeFactorization (cellMap P U w)))
    (f : SmoothFunctions P τ) (hf : ∀ x, eval P τ f x ≠ 0 → x ∈ Set.range (cellMap P U w)) :
    ∃ a : CompactFunctions _ (fiber τ χ w), ∀ x, extend τ χ w a x = eval P τ f x := by
  let : LocallyCompactSpace U := hu.locallyCompactSpace
  let S := stabilizer P U w
  let F := fun u : U => ((χ u)⁻¹ : ℂˣ).val • eval P τ f (w * u)
  have hcov (s : S) (u : U) : F (s.val * u) = fiber τ χ w s (F u) := by
    change ((χ (s.val * u))⁻¹ : ℂˣ).val • eval P τ f (w * ((s.val * u : U) : G)) =
      ((χ s.val)⁻¹ : ℂˣ).val • τ (conjugate P U w s) (((χ u)⁻¹ : ℂˣ).val • eval P τ f (w * u))
    rw [Subgroup.coe_mul, ← mul_assoc, ← conjugate_mul, mul_assoc, eval_covariant,
      map_smul, map_mul, mul_inv_rev, Units.val_mul, mul_comm, smul_smul]
  have hlc : IsLocallyConstant F :=
    (charLC χ hχ).comp₂ ((eval_isLocallyConstant P τ f).comp_continuous
      (show Continuous (fun u : U => w * (u : G)) by fun_prop))
        (fun c z => (c⁻¹ : ℂˣ).val • z)
  have hD := hc.inter_right ((eval_isLocallyConstant P τ f).isOpen_fiber 0).isClosed_compl
  obtain ⟨B,hB,hcoord⟩ := coordinates hu hop hD (fun x hx => hf x hx.2)
  have hsub : quotientSupport S F ⊆ quotientMap S '' B := by
    rintro _ ⟨u,hu',rfl⟩
    obtain ⟨a,y,hy,he⟩ := hcover (w * u)
    have hy' : eval P τ f y ≠ 0 := by
      intro hy0
      apply hu'
      change ((χ u)⁻¹ : ℂˣ).val • eval P τ f (w * u) = 0
      rw [← he, eval_covariant, hy0, map_zero, smul_zero]
    obtain ⟨b,v,hv,hb⟩ := hcoord y ⟨hy,hy'⟩
    refine ⟨v,hv,(orbitEq w P v u).mp ?_⟩
    rw [← he, coset, ← hb, mul_assoc, coset]
  have hq := hB.image (QuotientIntegration.leftQuotient_isOpenQuotientMap S).continuous
  let a := compactFunctionOfLocallyConstant S (closedStabilizer w hp) _ F hcov hlc
    (compactSupport S _ F hcov hlc hq hsub)
  refine ⟨a, extend_unique τ χ w a f hf ?_⟩
  intro u
  change eval P τ f (w * u) = (χ u : ℂ) • (((χ u)⁻¹ : ℂˣ).val • eval P τ f (w * u))
  rw [smul_smul, Units.mul_inv, one_smul]

omit [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G] in
private theorem openMap (hcell : HasBruhatCells P U w) :
    IsOpenMap (Set.rangeFactorization (cellMap P U w)) ∧ IsOpenMap (cellMap P U w) := by
  obtain ⟨n,r,rfl,_,_,ho,hop⟩ := hcell
  have h : IsOpen (Set.range (cellMap P U (r 0))) := by
    have he : {x : G | ∃ j ≤ (0 : Fin (n+1)), x ∈ Set.range (cellMap P U (r j))} =
        Set.range (cellMap P U (r 0)) := by
      ext x
      constructor
      · rintro ⟨j,hj,hx⟩
        rwa [le_antisymm hj (Fin.zero_le _)] at hx
      · exact fun hx => ⟨0,le_rfl,hx⟩
    rw [← he]
    exact ho 0
  exact ⟨hop 0,h.isOpenMap_subtype_val.comp (hop 0)⟩

omit [T2Space G] in
private theorem openCoinvariants (hp : IsClosed (P : Set G)) (hu : IsClosed (U : Set G))
    (hl : Jacquet.Localization.IsLimitOfCompactSubgroups U)
    (hχ : IsOpen (χ.ker : Set U)) (hs : IsSmooth τ)
    {C : Set G} (hc : IsCompact C) (hcover : ∀ x : G, ∃ p : P, ∃ y ∈ C, (p : G) * y = x)
    (hcell : HasBruhatCells P U w)
    (hobs : ∀ x : G, x ∉ Set.range (cellMap P U w) →
      ∃ (p : P) (u : U), (p : G) * x = x * u ∧ τ p = 1 ∧ χ u ≠ 1) :
    Nonempty (Coinvariants (action τ χ) ≃ₗ[ℂ]
      Coinvariants (compactInduced _ (fiber τ χ w))) := by
  obtain ⟨hop,hop'⟩ := openMap w hcell
  obtain ⟨j,hi,hj⟩ := extension τ χ w hp hu hχ hs hop'
  have hfinite (s : Finset U) :
      ∃ K : OpenSubgroup U, IsCompact (K : Set U) ∧ ∀ u ∈ s, u ∈ K := by
    obtain ⟨K,hk,hsub⟩ := contain hu hl (s.finite_toSet.isCompact)
    exact ⟨K,hk,fun _ h => hsub h⟩
  have hinj := coinvariants_map_injective_of_smooth hfinite j hi (smooth τ χ hχ)
  refine ⟨(LinearEquiv.ofBijective (Coinvariants.map _ _ j) ⟨hinj,?_⟩).symm⟩
  intro z
  obtain ⟨f,rfl⟩ := Coinvariants.mk_surjective (action τ χ) z
  obtain ⟨f', he, hf'⟩ := reduce τ χ hu hl hχ hc hcover hcell hobs f
  obtain ⟨a,ha⟩ := restriction τ χ w hp hu hχ hc hcover hop f' hf'
  have heq : j a = f' := eval_ext τ (fun x => (hj a x).trans (ha x))
  exact ⟨Coinvariants.mk _ a, by rw [Coinvariants.map_mk, heq, he]⟩

open MeasureTheory MeasureTheory.Measure in
private theorem fiberCoinvariants (hp : IsClosed (P : Set G)) (hu : IsClosed (U : Set G))
    (hl : Jacquet.Localization.IsLimitOfCompactSubgroups U)
    (hχ : IsOpen (χ.ker : Set U)) (hs : IsSmooth τ) :
    Nonempty (Coinvariants (compactInduced _ (fiber τ χ w)) ≃ₗ[ℂ]
      Coinvariants (fiber τ χ w)) := by
  let S := stabilizer P U w
  have hS : IsClosed (S : Set U) := closedStabilizer w hp
  have hker : (χ⁻¹).ker = χ.ker := by ext u; simp
  have hfiber : IsSmooth (fiber τ χ w) := by
    have hχ' : IsOpen ((χ⁻¹).ker : Set U) := by rwa [hker]
    exact (isSmooth_twist_iff (χ⁻¹.comp S.subtype) (τ.comp (conjugate P U w))
      (hχ'.preimage continuous_subtype_val)).mpr (isSmooth_comp _ (continuousConjugate w) hs)
  have hcover (u : U) : ∃ K : OpenSubgroup U, IsCompact (K : Set U) ∧ u ∈ K := by
    obtain ⟨K,hk,hsub⟩ := contain hu hl (isCompact_singleton (x := u))
    exact ⟨K,hk,hsub (Set.mem_singleton u)⟩
  let : LocallyCompactSpace U := hu.locallyCompactSpace
  let : LocallyCompactSpace S := hS.locallyCompactSpace
  borelize ↥U
  borelize ↥S
  borelize (LeftQuotient S)
  let μ : Measure U := haar
  let μS : Measure S := haar
  have hR := Haar.compactOpenCoverUnimodularity hcover
  let : IsMulRightInvariant μ := hR.1 μ
  let : IsMulRightInvariant μS := hR.2 S hS μS
  obtain ⟨ν,hν⟩ := QuotientIntegration.compatibleMeasureExists S hS μ μS
  let : ν.Regular := hν.regular
  exact ⟨LinearEquiv.ofBijective (compactCoinvariantDesc S _ ν hν.right_invariant)
    (compactCoinvariantIntegralBijective (small hu) S hS μ μS ν hν V _ hfiber)⟩

end Orbit

private def dual {X : Type g} [Group X] {Y : Type v} [AddCommGroup Y] [Module ℂ Y]
    (H : Subgroup X) (ψ : H →* ℂˣ) (ρ : Representation ℂ X Y) :
    functionals H ψ ρ ≃ₗ[ℂ] Module.Dual ℂ (Coinvariants (twist ψ⁻¹ (ρ.comp H.subtype))) :=
  (functionalsLocalizationDualEquiv H ψ ρ).trans
    (Submodule.quotEquivOfEq _ _ (Jacquet.Localization.relations_eq_twisted_ker ρ H ψ)).symm.dualMap

private theorem ker_le {X : Type g} [Group X] {Y : Type m} [Group Y]
    (ρ : Representation ℂ X V) (σ : Representation ℂ Y V)
    (h : ∀ x, ∃ y, ρ x = σ y) : Coinvariants.ker ρ ≤ Coinvariants.ker σ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,z⟩,rfl⟩
  obtain ⟨y,he⟩ := h x
  change ρ x z - z ∈ Coinvariants.ker σ
  rw [he]
  exact Coinvariants.sub_mem_ker (ρ := σ) y z

omit [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G] in
private theorem leviKer {M : Type m} [Group M] (q : P →* M) (δ : SmoothCharacter ℂ P)
    (Uₘ : Subgroup M) (χₘ : Uₘ →* ℂˣ) (π : Representation ℂ M V) (w : G)
    (hproj : ∀ (p : P) (u : U), (p : G) * w = w * u →
      δ.toMonoidHom p = 1 ∧ ∃ h : q p ∈ Uₘ, χₘ ⟨q p, h⟩ = χ u)
    (hsurj : ∀ b : Uₘ, ∃ (p : P) (u : U), (p : G) * w = w * u ∧ q p = b) :
    Coinvariants.ker (fiber (twist δ.toMonoidHom (π.comp q)) χ w) =
      Coinvariants.ker (twist χₘ⁻¹ (π.comp Uₘ.subtype)) := by
  let σ := fiber (twist δ.toMonoidHom (π.comp q)) χ w
  let ρ := twist χₘ⁻¹ (π.comp Uₘ.subtype)
  have comp (s : stabilizer P U w) :
      ∃ b : Uₘ, q (conjugate P U w s) = b ∧ σ s = ρ b := by
    let a := conjugate P U w s
    obtain ⟨hd,h,hχ⟩ := hproj a s.val (conjugate_mul w s)
    refine ⟨⟨q a,h⟩,rfl,?_⟩
    change ((χ s.val)⁻¹ : ℂˣ).val • ((δ.toMonoidHom a : ℂ) • π (q a)) =
      ((χₘ ⟨q a,h⟩)⁻¹ : ℂˣ).val • π (q a)
    rw [hd, Units.val_one, one_smul, hχ]
  apply le_antisymm
  · apply ker_le
    intro s
    obtain ⟨b,_,he⟩ := comp s
    exact ⟨b,he⟩
  · apply ker_le
    intro b
    obtain ⟨p,u,he,hq⟩ := hsurj b
    have hp : w * (u : G) * w⁻¹ = p := by rw [← he, mul_inv_cancel_right]
    let s : stabilizer P U w := ⟨u, show w * (u : G) * w⁻¹ ∈ P from hp.symm ▸ p.property⟩
    have hs : conjugate P U w s = p := Subtype.ext hp
    obtain ⟨b',hb,ha⟩ := comp s
    have heq : b' = b := Subtype.ext (hb.symm.trans ((congrArg q hs).trans hq))
    exact ⟨s,heq ▸ ha.symm⟩

end Heredity

open Heredity in
/-- The open cell computes the Whittaker functionals of normalized induction. -/
theorem bruhatHeredity : BruhatHeredityStatement.{g,m,v} := by
  intro G _ _ _ _ _ P U M _ q δ χ Uₘ χₘ V _ _ π hp hu hc hl hχ hgeom hs
  obtain ⟨C,hc,hcover⟩ := hc
  obtain ⟨w,hcell,hproj,hsurj,hobs⟩ := hgeom
  let τ := twist δ.toMonoidHom (π.comp q)
  have ht : IsSmooth τ := (isSmooth_twist_iff _ _ δ.isOpen_ker).mpr hs
  have hbad (x : G) (hx : x ∉ Set.range (cellMap P U w)) :
      ∃ (p : P) (u : U), (p : G) * x = x * u ∧ τ p = 1 ∧ χ u ≠ 1 := by
    obtain ⟨p,u,he,hd,hq,hn⟩ := hobs x hx
    refine ⟨p,u,he,?_,hn⟩
    change (δ.toMonoidHom p : ℂ) • π (q p) = 1
    rw [hd, Units.val_one, one_smul, hq, map_one]
  obtain ⟨e⟩ := openCoinvariants τ χ w hp hu hl hχ ht hc hcover hcell hbad
  obtain ⟨e'⟩ := fiberCoinvariants τ χ w hp hu hl hχ ht
  let e'' : Coinvariants (fiber τ χ w) ≃ₗ[ℂ] Coinvariants (twist χₘ⁻¹ (π.comp Uₘ.subtype)) :=
    Submodule.quotEquivOfEq _ _ (leviKer χ q δ Uₘ χₘ π w hproj hsurj)
  exact ⟨((dual Uₘ χₘ π).trans ((e.trans e').trans e'').dualMap).trans
    (dual U χ (smoothInduced P τ)).symm⟩

end Langlands.Whittaker
