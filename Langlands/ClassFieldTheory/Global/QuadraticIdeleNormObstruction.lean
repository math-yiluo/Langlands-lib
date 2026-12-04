import Langlands.ClassFieldTheory.Global.Artin.FiniteArtin
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.TowerBaseChange
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.InfiniteOnePlaceBaseNorm
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.HasseNormPrinciple
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.InfiniteLocalGlobalArtinCompatibility

/-! # The obstruction to a principal representative of an idelic norm class -/

noncomputable section

set_option autoImplicit false

namespace Langlands.ClassFieldTheory.Global

open NumberField GlobalClassFieldTheory.ClassFieldAxiom GlobalClassFieldTheory.Reciprocity

universe u

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L]

local instance : FiniteDimensional K L :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)

local instance : IsAbelianGalois K L where
  is_comm := ⟨fun x y => (IsCyclic.commGroup (α := L ≃ₐ[K] L)).mul_comm x y⟩

local notation "cls" M => QuotientGroup.mk' (IdeleGroup.principalSubgroup M)

/-- The quadratic Artin symbol of a norm class of idèles, trivial on principal idèles. -/
def quadraticIdeleNormObstruction : IdeleGroup K →* (L ≃ₐ[K] L) :=
  (arithmeticGlobalNormResidueMonoidHom K L).comp (cls K)

/-- An idelic norm class has a principal representative exactly when its
quadratic Artin symbol is trivial. -/
theorem quadraticIdeleNormObstruction_eq_one_iff (a : IdeleGroup K) :
    quadraticIdeleNormObstruction K L a = 1 ↔
      ∃ (k : Kˣ) (z : IdeleGroup L), a = IdeleGroup.principalIdele K k * IdeleGroup.norm K L z := by
  change arithmeticGlobalNormResidueMonoidHom K L ((cls K) a) = 1 ↔ _
  rw [← MonoidHom.mem_ker, arithmeticGlobalNormResidueMonoidHom_ker]
  constructor
  · intro h
    rcases h with ⟨c, hc⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (IdeleGroup.principalSubgroup L) c
    rw [ideleClassNorm_mk] at hc
    have hprincipal : a / IdeleGroup.norm K L z ∈ IdeleGroup.principalSubgroup K := by
      apply (QuotientGroup.eq_one_iff _).mp
      change (cls K) (a / IdeleGroup.norm K L z) = 1
      rw [map_div, hc, div_self']
    obtain ⟨k, hk⟩ := hprincipal
    exact ⟨k, z, (eq_div_iff_mul_eq'.mp hk).symm⟩
  · rintro ⟨k, z, rfl⟩
    refine ⟨(cls L) z, ?_⟩
    have hk : (cls K) (IdeleGroup.principalIdele K k) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨k, rfl⟩
    rw [ideleClassNorm_mk, map_mul, hk]
    exact (one_mul ((cls K) (IdeleGroup.norm K L z))).symm

theorem quadraticIdeleNormObstruction_surjective :
    Function.Surjective (quadraticIdeleNormObstruction K L) :=
  (arithmeticGlobalNormResidueMonoidHom_surjective K L).comp
    (QuotientGroup.mk'_surjective (IdeleGroup.principalSubgroup K))

omit [NumberField L] in
private theorem eq_of_ne_one {x y : L ≃ₐ[K] L} (hx : x ≠ 1) (hy : y ≠ 1) : x = y := by
  classical
  let : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  have hcard : Fintype.card (L ≃ₐ[K] L) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  have huniv : (Finset.univ : Finset (L ≃ₐ[K] L)) = {1, x} := by
    symm
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, hcard, Finset.card_pair_eq_two_iff.mpr (Ne.symm hx)]
  have hmem : y ∈ ({1, x} : Finset (L ≃ₐ[K] L)) := huniv ▸ Finset.mem_univ y
  exact (Finset.mem_singleton.mp ((Finset.mem_insert.mp hmem).resolve_left hy)).symm

private def quadraticGaloisSign : (L ≃ₐ[K] L) →* ℂ := by
  classical
  refine
    { toFun := fun x => if x = 1 then 1 else -1
      map_one' := ite_eq_left rfl
      map_mul' := ?_ }
  intro x y
  by_cases hx : x = 1
  · simp [hx]
  by_cases hy : y = 1
  · simp [hy]
  have hcard : Nat.card (L ≃ₐ[K] L) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
  have hpow : x ^ 2 = 1 := by rw [← hcard]; exact pow_card_eq_one'
  have hxy : x * y = 1 := by rw [← eq_of_ne_one K L hx hy, ← pow_two, hpow]
  simp [hx, hy, hxy]

/-- The nontrivial character of the two-element obstruction group, pulled back to idèles. -/
def quadraticIdeleNormSign : IdeleGroup K →* ℂ :=
  (quadraticGaloisSign K L).comp (quadraticIdeleNormObstruction K L)

/-- Averaging the two obstruction characters gives the indicator of the idelic
norm classes having a principal representative. -/
theorem quadraticIdeleNormSign_average (a : IdeleGroup K) :
    letI : Decidable (∃ (k : Kˣ) (z : IdeleGroup L),
        a = IdeleGroup.principalIdele K k * IdeleGroup.norm K L z) := Classical.propDecidable _
    (1 + quadraticIdeleNormSign K L a) / 2 =
      if ∃ (k : Kˣ) (z : IdeleGroup L),
          a = IdeleGroup.principalIdele K k * IdeleGroup.norm K L z then 1 else 0 := by
  classical
  let c := quadraticIdeleNormObstruction K L a
  have heq : quadraticIdeleNormSign K L a = if c = 1 then 1 else -1 := rfl
  have h := quadraticIdeleNormObstruction_eq_one_iff K L a
  by_cases hc : c = 1
  · rw [heq, ite_eq_left hc, ite_eq_left (h.mp hc)]
    norm_num
  · rw [heq, ite_eq_right hc, ite_eq_right (fun ha => hc (h.mpr ha))]
    norm_num

/-- Quadratic norm classes of idèles before taking the quotient by principal idèles. -/
abbrev QuadraticIdeleNormClass :=
  IdeleGroup K ⧸ (IdeleGroup.norm K L).range

/-- The sign character on the idelic norm classes. -/
def quadraticIdeleNormClassSign : QuadraticIdeleNormClass K L →* ℂ := by
  refine QuotientGroup.lift _ (quadraticIdeleNormSign K L) ?_
  rintro a ⟨z, rfl⟩
  have h := (quadraticIdeleNormObstruction_eq_one_iff K L (IdeleGroup.norm K L z)).mpr
    ⟨1, z, by simp⟩
  change quadraticGaloisSign K L (quadraticIdeleNormObstruction K L (IdeleGroup.norm K L z)) = 1
  rw [h, map_one]

@[simp] theorem quadraticIdeleNormClassSign_mk (a : IdeleGroup K) :
    quadraticIdeleNormClassSign K L (QuotientGroup.mk a) = quadraticIdeleNormSign K L a := rfl

/-- The norm class contains the idèle of a field unit. -/
def HasPrincipalNormClassRepresentative (q : QuadraticIdeleNormClass K L) : Prop :=
  ∃ k : Kˣ, QuotientGroup.mk (IdeleGroup.principalIdele K k) = q

/-- A principal idèle is a norm of idèles precisely when the original field
unit is a norm of field units. -/
theorem principalIdele_mem_quadraticNorm_range_iff (k : Kˣ) :
    IdeleGroup.principalIdele K k ∈ (IdeleGroup.norm K L).range ↔
      k ∈ (Units.map (Algebra.norm K : L →* K)).range := by
  let e := relativeIdeleBaseChangeMulEquiv (K := K) (L := L)
  have he : (IdeleGroup.norm K L).range = (RelativeIdeleGroup.norm K L).range := by
    ext a
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨e.symm z, by rw [← IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv, e.apply_symm_apply]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨e z, IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv K L z⟩
  rw [he, relativeIdeleNorm_range_eq_allPlaceLocalNormCondition]
  change k ∈ everywhereLocalFieldNormSubgroup K L ↔ k ∈ globalFieldNormSubgroup K L
  rw [hasseNormPrinciple_cyclic K L]

/-- Diagonal inclusion of field units induces the bijection from rational
quadratic norm classes to the principal classes among the idelic norm classes. -/
def principalQuadraticNormClassEquiv :
    Kˣ ⧸ (Units.map (Algebra.norm K : L →* K)).range ≃
      {q : QuadraticIdeleNormClass K L // HasPrincipalNormClassRepresentative K L q} := by
  let N := (Units.map (Algebra.norm K : L →* K)).range
  let M := (IdeleGroup.norm K L).range
  let f := QuotientGroup.map N M (IdeleGroup.principalIdele K)
    (fun k hk => (principalIdele_mem_quadraticNorm_range_iff K L k).mpr hk)
  have hf (q : Kˣ ⧸ N) : HasPrincipalNormClassRepresentative K L (f q) := by
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨k, rfl⟩
  refine Equiv.ofBijective (fun q => ⟨f q, hf q⟩) ⟨?_, ?_⟩
  · intro p q hpq
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective q
    apply QuotientGroup.eq_iff_div_mem.mpr
    have h := QuotientGroup.eq_iff_div_mem.mp
      (show (QuotientGroup.mk (IdeleGroup.principalIdele K k) : IdeleGroup K ⧸ M) =
        QuotientGroup.mk (IdeleGroup.principalIdele K l) from congrArg Subtype.val hpq)
    rw [← map_div] at h
    exact (principalIdele_mem_quadraticNorm_range_iff K L (k / l)).mp h
  · rintro ⟨q, k, hk⟩
    exact ⟨QuotientGroup.mk k, Subtype.ext hk⟩

omit [Algebra.IsQuadraticExtension K L] in
theorem hasPrincipalNormClassRepresentative_mk_iff (a : IdeleGroup K) :
    HasPrincipalNormClassRepresentative K L (QuotientGroup.mk a) ↔
      ∃ (k : Kˣ) (z : IdeleGroup L),
        a = IdeleGroup.principalIdele K k * IdeleGroup.norm K L z := by
  constructor
  · rintro ⟨k, hk⟩
    have hc : a / IdeleGroup.principalIdele K k ∈ (IdeleGroup.norm K L).range :=
      QuotientGroup.eq_iff_div_mem.mp hk.symm
    obtain ⟨z, hz⟩ := hc
    exact ⟨k, z, (div_eq_iff_eq_mul.mp hz.symm).trans (mul_comm _ _)⟩
  · rintro ⟨k, z, rfl⟩
    refine ⟨k, Eq.symm (QuotientGroup.eq_iff_div_mem.mpr ?_)⟩
    exact ⟨z, Eq.symm (div_eq_iff_eq_mul.mpr (mul_comm _ _))⟩

/-- Character averaging is the indicator of the principal classes on the
quotient by the idèle norm. -/
theorem quadraticIdeleNormClassSign_average (q : QuadraticIdeleNormClass K L) :
    letI : Decidable (HasPrincipalNormClassRepresentative K L q) := Classical.propDecidable _
    (1 + quadraticIdeleNormClassSign K L q) / 2 =
      if HasPrincipalNormClassRepresentative K L q then 1 else 0 := by
  classical
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  have h := hasPrincipalNormClassRepresentative_mk_iff K L a
  have hAvg := quadraticIdeleNormSign_average K L a
  rw [quadraticIdeleNormClassSign_mk]
  by_cases hp : HasPrincipalNormClassRepresentative K L (QuotientGroup.mk a)
  · simpa only [ite_eq_left hp, ite_eq_left (h.mp hp)] using hAvg
  · simpa only [ite_eq_right hp, ite_eq_right (fun ha => hp (h.mpr ha))] using hAvg

private theorem hasPrincipalNormClassRepresentative_iff_sign_eq_one
    (q : QuadraticIdeleNormClass K L) :
    HasPrincipalNormClassRepresentative K L q ↔ quadraticIdeleNormClassSign K L q = 1 := by
  classical
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  rw [hasPrincipalNormClassRepresentative_mk_iff, ← quadraticIdeleNormObstruction_eq_one_iff]
  change quadraticIdeleNormObstruction K L a = 1 ↔
    (if quadraticIdeleNormObstruction K L a = 1 then (1 : ℂ) else -1) = 1
  by_cases h : quadraticIdeleNormObstruction K L a = 1 <;> norm_num [h]

private theorem quadraticIdeleNormClassSign_eq_neg_one_of_noPrincipal
    (q : QuadraticIdeleNormClass K L) (hq : ¬ HasPrincipalNormClassRepresentative K L q) :
    quadraticIdeleNormClassSign K L q = -1 := by
  classical
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  have h : quadraticIdeleNormObstruction K L a ≠ 1 := fun ha =>
    hq ((hasPrincipalNormClassRepresentative_mk_iff K L a).mpr
      ((quadraticIdeleNormObstruction_eq_one_iff K L a).mp ha))
  change (if quadraticIdeleNormObstruction K L a = 1 then (1 : ℂ) else -1) = -1
  rw [ite_eq_right h]

/-- At a real place ramified in the quadratic extension, a negative one-place
idèle changes the sign of the principal-representative obstruction. -/
theorem quadraticIdeleNormSign_infinitePlaceIdele_neg_one
    (v : InfinitePlace K) (hv : (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    quadraticIdeleNormSign K L (IdeleGroup.infinitePlaceIdele v (-1)) = -1 := by
  classical
  have hlocal := chosenInfinitePlaceArtinMonoidHom_neg_one_ne_one_of_ramified
    (K := K) (L := L) v hv
  have hcomp := DFunLike.congr_fun
    (arithmeticGlobalNormResidueMonoidHom_comp_infinitePlaceIdeleClass K L v)
      (-1 : v.Completionˣ)
  have hArtin : quadraticIdeleNormObstruction K L (IdeleGroup.infinitePlaceIdele v (-1)) ≠ 1 := by
    change (arithmeticGlobalNormResidueMonoidHom K L).comp (IdeleGroup.infinitePlaceIdeleClass v)
      (-1 : v.Completionˣ) ≠ 1
    rw [hcomp, arithmeticChosenInfinitePlaceArtinMonoidHom_apply, ne_eq, inv_eq_one]
    exact hlocal
  change (if quadraticIdeleNormObstruction K L (IdeleGroup.infinitePlaceIdele v (-1)) = 1
    then (1 : ℂ) else -1) = -1
  rw [ite_eq_right hArtin]

section NormTower

variable (E F : Type u) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E K] [Algebra E L] [IsScalarTower E K L]
  [Algebra F L] [IsScalarTower E F L] [FiniteDimensional E K] [FiniteDimensional F L]

/-- In the two towers of a quadratic extension, a real place upstairs detects that
the norm induces an injection of the two-element obstruction groups. -/
theorem quadraticIdeleNormObstruction_norm_eq_one_iff
    (w : InfinitePlace K) (hw : w.IsReal)
    (hv : (chosenInfinitePlaceAbove (L := F) (infinitePlaceBelow (K := E) w)).IsRamified E)
    (a : IdeleGroup K) :
    quadraticIdeleNormObstruction E F (IdeleGroup.norm E K a) = 1 ↔
      quadraticIdeleNormObstruction K L a = 1 := by
  classical
  let f := quadraticIdeleNormObstruction K L
  let g := (quadraticIdeleNormObstruction E F).comp (IdeleGroup.norm E K)
  have hforward (x : IdeleGroup K) (hx : f x = 1) : g x = 1 := by
    change arithmeticGlobalNormResidueMonoidHom K L ((cls K) x) = 1 at hx
    rw [← MonoidHom.mem_ker, arithmeticGlobalNormResidueMonoidHom_ker] at hx
    obtain ⟨y, hy⟩ := hx
    change arithmeticGlobalNormResidueMonoidHom E F ((cls E) (IdeleGroup.norm E K x)) = 1
    rw [← ideleClassNorm_mk, ← MonoidHom.mem_ker, arithmeticGlobalNormResidueMonoidHom_ker]
    refine ⟨_root_.ideleClassNorm F L y, ?_⟩
    rw [ordinaryIdeleClassNorm_tower E F L, ← ordinaryIdeleClassNorm_tower E K L, hy]
  let s := IdeleGroup.infinitePlaceIdele w (-1)
  have hs : g s ≠ 1 := by
    intro he
    have hnorm : IdeleGroup.norm E K s =
        IdeleGroup.infinitePlaceIdele (infinitePlaceBelow (K := E) w) (-1) := by
      simpa only [s, IdeleGroup.infinitePlaceBaseUnitExtension_neg_one] using
        (IdeleGroup.norm_infinitePlaceIdele_infinitePlaceBaseUnitExtension_of_isReal
          (K := E) (L := K) w hw (-1))
    have hsign := quadraticIdeleNormSign_infinitePlaceIdele_neg_one E F
      (infinitePlaceBelow (K := E) w) hv
    change (if quadraticIdeleNormObstruction E F
        (IdeleGroup.infinitePlaceIdele (infinitePlaceBelow (K := E) w) (-1)) = 1
      then (1 : ℂ) else -1) = -1 at hsign
    change quadraticIdeleNormObstruction E F (IdeleGroup.norm E K s) = 1 at he
    rw [hnorm] at he
    rw [ite_eq_left he] at hsign
    norm_num at hsign
  change g a = 1 ↔ f a = 1
  refine ⟨fun ha => ?_, hforward a⟩
  by_contra hb
  have hsa : f s ≠ 1 := fun h => hs (hforward s h)
  have hfs : f a = f s := eq_of_ne_one K L hb hsa
  have hfdiv : f (a / s) = 1 := by rw [map_div, hfs, div_self']
  have hgdiv := hforward (a / s) hfdiv
  rw [map_div, ha, one_div, inv_eq_one] at hgdiv
  exact hs hgdiv

end NormTower

omit [Algebra.IsQuadraticExtension K L] in
private theorem realSignNormClass_mul_self (v : InfinitePlace K) :
    let m : QuadraticIdeleNormClass K L := QuotientGroup.mk (IdeleGroup.infinitePlaceIdele v (-1))
    m * m = 1 := by
  intro m
  let e := (QuotientGroup.mk' (IdeleGroup.norm K L).range).comp (IdeleGroup.infinitePlaceIdele v)
  change e (-1) * e (-1) = 1
  rw [← map_mul, neg_mul_neg, one_mul, map_one]

omit [Algebra.IsQuadraticExtension K L] in
private theorem realSignNormClass_flip (v : InfinitePlace K) (a : QuadraticIdeleNormClass K L) :
    let m : QuadraticIdeleNormClass K L := QuotientGroup.mk (IdeleGroup.infinitePlaceIdele v (-1))
    m * (m * a) = a := by
  intro m
  have hm : m * m = 1 := realSignNormClass_mul_self K L v
  calc m * (m * a) = (m * m) * a := (mul_assoc m m a).symm
    _ = 1 * a := congrArg (· * a) hm
    _ = a := one_mul a

/-- Translation by a negative sign at a ramified real place pairs terms with
opposite obstruction characters. Invariance of the weights under that translation
therefore forces the signed finite sum to vanish. -/
theorem sum_quadraticIdeleNormClassSign_mul_eq_zero
    (v : InfinitePlace K) (hv : (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (S : Finset (QuadraticIdeleNormClass K L)) (w : QuadraticIdeleNormClass K L → ℂ) :
    let m : QuadraticIdeleNormClass K L := QuotientGroup.mk (IdeleGroup.infinitePlaceIdele v (-1))
    (∀ a ∈ S, m * a ∈ S) → (∀ a ∈ S, w (m * a) = w a) →
      ∑ a ∈ S, quadraticIdeleNormClassSign K L a * w a = 0 := by
  intro m hS hw
  have hm : m * m = 1 := realSignNormClass_mul_self K L v
  have hmsign : quadraticIdeleNormClassSign K L m = -1 :=
    quadraticIdeleNormSign_infinitePlaceIdele_neg_one K L v hv
  let f (a : QuadraticIdeleNormClass K L) := quadraticIdeleNormClassSign K L a * w a
  have hflip (a : QuadraticIdeleNormClass K L) : m * (m * a) = a :=
    realSignNormClass_flip K L v a
  have hreindex : (∑ a ∈ S, f (m * a)) = ∑ a ∈ S, f a :=
    Finset.sum_nbij' (m * ·) (m * ·) hS hS (fun a _ => hflip a) (fun a _ => hflip a)
      (fun _ _ => rfl)
  have hneg : (∑ a ∈ S, f (m * a)) = -(∑ a ∈ S, f a) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [f, map_mul, hmsign, hw a ha, neg_mul, one_mul]
  have hsame := hreindex.symm.trans hneg
  exact add_self_eq_zero.mp ((congrArg (· + ∑ a ∈ S, f a) hsame).trans (neg_add_cancel _))

/-- When a ramified real sign change preserves the support and ordinary weight,
the weight of the principal classes is half the total weight. -/
theorem sum_principalNormClass_eq_half
    (v : InfinitePlace K) (hv : (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (S : Finset (QuadraticIdeleNormClass K L)) (w : QuadraticIdeleNormClass K L → ℂ) :
    let m : QuadraticIdeleNormClass K L := QuotientGroup.mk (IdeleGroup.infinitePlaceIdele v (-1))
    letI : DecidablePred (HasPrincipalNormClassRepresentative K L) := Classical.decPred _
    (∀ a ∈ S, m * a ∈ S) → (∀ a ∈ S, w (m * a) = w a) →
      (∑ a ∈ S.filter (HasPrincipalNormClassRepresentative K L), w a) = (∑ a ∈ S, w a) / 2 := by
  classical
  intro m hS hw
  have hsign := sum_quadraticIdeleNormClassSign_mul_eq_zero K L v hv S w hS hw
  rw [Finset.sum_filter]
  calc
    _ = ∑ a ∈ S, ((1 + quadraticIdeleNormClassSign K L a) / 2) * w a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [quadraticIdeleNormClassSign_average]
      split <;> simp
    _ = ((∑ a ∈ S, w a) + ∑ a ∈ S, quadraticIdeleNormClassSign K L a * w a) / 2 := by
      simp_rw [div_mul_eq_mul_div, add_mul, one_mul]
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = _ := by rw [hsign, add_zero]

/-- If the weights on the principal classes have finite support and a real
sign change preserves all weights, their full support is finite and their
principal sum is half their total sum. -/
theorem exists_sum_principalNormClass_eq_half
    (v : InfinitePlace K) (hv : (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (w : QuadraticIdeleNormClass K L → ℂ)
    (hfinite : {a | HasPrincipalNormClassRepresentative K L a ∧ w a ≠ 0}.Finite)
    (hw : ∀ a, w (QuotientGroup.mk (IdeleGroup.infinitePlaceIdele v (-1)) * a) = w a) :
    ∃ (S : Finset (QuadraticIdeleNormClass K L)), (∀ a, a ∈ S ↔ w a ≠ 0) ∧
      letI : DecidablePred (HasPrincipalNormClassRepresentative K L) := Classical.decPred _
      (∑ a ∈ S.filter (HasPrincipalNormClassRepresentative K L), w a) = (∑ a ∈ S, w a) / 2 := by
  classical
  let m : QuadraticIdeleNormClass K L := QuotientGroup.mk (IdeleGroup.infinitePlaceIdele v (-1))
  have hm : m * m = 1 := realSignNormClass_mul_self K L v
  have hmsign : quadraticIdeleNormClassSign K L m = -1 :=
    quadraticIdeleNormSign_infinitePlaceIdele_neg_one K L v hv
  let P := {a | HasPrincipalNormClassRepresentative K L a ∧ w a ≠ 0}
  have hS : (Function.support w).Finite := (hfinite.union (hfinite.image (m * ·))).subset (by
    intro a ha
    change w a ≠ 0 at ha
    change a ∈ P ∨ a ∈ (m * ·) '' P
    by_cases h : HasPrincipalNormClassRepresentative K L a
    · exact Or.inl ⟨h, ha⟩
    · have h' : HasPrincipalNormClassRepresentative K L (m * a) := by
        apply (hasPrincipalNormClassRepresentative_iff_sign_eq_one K L _).mpr
        rw [map_mul, hmsign, quadraticIdeleNormClassSign_eq_neg_one_of_noPrincipal K L a h]
        norm_num
      exact Or.inr ⟨m * a, ⟨h', fun hzero => ha ((hw a).symm.trans hzero)⟩,
        realSignNormClass_flip K L v a⟩)
  let S := hS.toFinset
  have hmem (a : QuadraticIdeleNormClass K L) : a ∈ S ↔ w a ≠ 0 := hS.mem_toFinset
  refine ⟨S, hmem, ?_⟩
  exact sum_principalNormClass_eq_half K L v hv S w
    (fun a ha => (hmem _).mpr fun hzero => (hmem a).mp ha ((hw a).symm.trans hzero))
    (fun a _ => hw a)

end Langlands.ClassFieldTheory.Global
