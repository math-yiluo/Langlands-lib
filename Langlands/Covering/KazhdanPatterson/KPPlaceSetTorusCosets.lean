import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerPlaceSetExpansionStatement
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Langlands.Global.Arithmetic.SUnitIdelePowerQuotient
import Langlands.Covering.KazhdanPatterson.KPFactorizableTorusMaximalAbelianProof
import Langlands.Covering.GenuineBorelFlatTorusLaw

/-!
# The coset spaces `H̃_{*,𝔸}(S) \ H̃_𝔸(S)` of Kazhdan and Patterson

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2, and the
*Corrections*, p. 419) sum the coefficient functions of the theta representation over the coset
space `H̃_{*,𝔸}(S) \ H̃_𝔸(S)` for a finite set `S` of places, and pass from `S` to `S ∪ {v}` one
place at a time. This file proves the finiteness of these coset spaces and the splitting of a sum
over `H̃_{*,𝔸}(S ∪ {v}) \ H̃_𝔸(S ∪ {v})` into a double sum over `H̃_{*,𝔸}(S) \ H̃_𝔸(S)` and the
local coset space `H v \ H̃_v`.

Throughout `H` is a family of maximal abelian subgroups `H v` of the local torus preimages `H̃_v`
(`IsKPLocalMaximalAbelianFamily`) and the coefficient group `A` has exponent dividing `n`.

## Main results

* `finite_placeCompletion_units_quotient_pow`: the `n`-th powers have finite index in `K_vˣ` at
  every place `v` of a number field `K`.
* `mem_of_commute_of_isKPLocalMaximalAbelianFamily`, `inl_mem_of_isKPLocalMaximalAbelianFamily`:
  `H v` contains every element of `H̃_v` commuting with it, in particular the image of `A`.
* `pow_mul_comm_of_mem_kpLocalTorusPreimage`: `n`-th powers of elements of `H̃_v` are central in
  `H̃_v`.
* `finite_kpLocalTorusCosets`: the local coset space `H v \ H̃_v` is finite.
* `mem_kpPlaceSetCover_iff`, `kpPlaceSetCover_mono`, `coverMap_mem_kpAdelicTorusPreimage_iff`:
  membership in `G̃_𝔸(S)` and in `H̃_𝔸` in terms of restricted families of local elements.
* `exists_mul_localEmbedding_of_mem_kpPlaceSetTorus_insert`,
  `commute_localEmbedding_of_mem_kpPlaceSetTorus`, `mul_inv_mem_of_mul_localEmbedding_eq`: every
  element of `H̃_𝔸(S ∪ {v})` is a product `η ι_v(u)` with `η ∈ H̃_𝔸(S)` and `u ∈ H̃_v`, and the
  cosets of such products determine the cosets of `η` and of `u`.
* `finite_kpPlaceSetTorusCosets`: `H̃_{*,𝔸}(S) \ H̃_𝔸(S)` is finite when, outside `S`, the lifted
  level meets `H̃_w` inside `H w`.
* `finsum_kpPlaceSetTorusCosets_insert`: for `v ∉ S` and `F` constant on the cosets of
  `H̃_{*,𝔸}`,
  `∑_{y ∈ H̃_{*,𝔸}(S ∪ {v}) \ H̃_𝔸(S ∪ {v})} F(y)`
  `= ∑_{η ∈ H̃_{*,𝔸}(S) \ H̃_𝔸(S)} ∑_{u ∈ H v \ H̃_v} F(η ι_v(u))`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl sectionMap)

attribute [local instance] trivialCoefficientAction

universe u w

section Units

variable {K : Type u} [Field K] [NumberField K]

/-- At every place `v` of a number field, the `n`-th powers have finite index in `K_vˣ`. -/
theorem finite_placeCompletion_units_quotient_pow (n : ℕ) [NeZero n] :
    ∀ v : NumberFieldPlace K,
      Finite ((placeCompletion K v)ˣ ⧸ (powMonoidHom n : (placeCompletion K v)ˣ →* _).range)
  | .inl v => by
    let _ := finitePlaceLocalArtinCompletionValuativeRel (K := K) v
    let _ := finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField (K := K) v
    have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
      charZero_of_injective_algebraMap (algebraMap K _).injective
    exact GaloisCohomology.Local.finite_quotient_range_powMonoidHom
      (K := (HeightOneSpectrum.adicAbv K v).Completion) (Nat.cast_ne_zero.mpr (NeZero.ne n))
  | .inr w => by
    have := Global.Arithmetic.SUnitIdelePowerQuotient.infinite_power_finiteIndex w n (NeZero.ne n)
    exact @Subgroup.finite_quotient_of_finiteIndex _ _ _ this

end Units

section Local

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  {H : ∀ v, Subgroup (D.localCocycle v).Extension}

omit [NeZero n] in
/-- An element of the local torus preimage `H̃_v` that commutes with every element of `H v` lies
in `H v`, by maximality of `H v`. -/
theorem mem_of_commute_of_isKPLocalMaximalAbelianFamily (hH : IsKPLocalMaximalAbelianFamily D H)
    {v : NumberFieldPlace K} {z : (D.localCocycle v).Extension}
    (hz : z ∈ kpLocalTorusPreimage D v) (hcomm : ∀ m ∈ H v, m * z = z * m) : z ∈ H v := by
  obtain ⟨hle, hcomm', hmax, -⟩ := hH
  let H' : Subgroup (D.localCocycle v).Extension :=
    Subgroup.closure (insert z (H v : Set (D.localCocycle v).Extension))
  have hpair : (insert z (H v : Set (D.localCocycle v).Extension)).Pairwise Commute := by
    intro a ha b hb _
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact Commute.refl _
    · exact (hcomm b hb).symm
    · exact hcomm a ha
    · exact hcomm' v a ha b hb
  have hcl : IsMulCommutative H' := Subgroup.isMulCommutative_closure hpair
  have hH'comm : ∀ a ∈ H', ∀ b ∈ H', a * b = b * a := fun a ha b hb =>
    Subgroup.mem_centralizer_iff.mp
      (Subgroup.le_centralizer_iff_isMulCommutative.mpr hcl hb) a ha
  have hH'le : H' ≤ kpLocalTorusPreimage D v :=
    (Subgroup.closure_le _).mpr (Set.insert_subset_iff.mpr ⟨hz, hle v⟩)
  exact hmax v H' (fun m hm => Subgroup.subset_closure (Set.mem_insert_of_mem z hm)) hH'le
    hH'comm (Subgroup.subset_closure (Set.mem_insert z _))

omit [NeZero n] in
/-- The image of the coefficient group `A` in the local cover lies in every `H v`. -/
theorem inl_mem_of_isKPLocalMaximalAbelianFamily (hH : IsKPLocalMaximalAbelianFamily D H)
    (v : NumberFieldPlace K) (a : A) : inl (D.localCocycle v) a ∈ H v := by
  refine mem_of_commute_of_isKPLocalMaximalAbelianFamily D hH ?_ fun m _ =>
    Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center _ a) m
  show projection (D.localCocycle v) (inl (D.localCocycle v) a) ∈
    (GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K v)).range
  exact ⟨1, map_one _⟩

omit [NeZero n] in
/-- For `x, y` in the local torus preimage `H̃_v`, the commutator of `x` and `y` lies in the image
of `A`, so `x ^ n` commutes with `y` when every element of `A` has order dividing `n`. -/
theorem pow_mul_comm_of_mem_kpLocalTorusPreimage (hA : ∀ a : A, a ^ n = 1)
    {v : NumberFieldPlace K} {x y : (D.localCocycle v).Extension}
    (hx : x ∈ kpLocalTorusPreimage D v) (hy : y ∈ kpLocalTorusPreimage D v) :
    x ^ n * y = y * x ^ n := by
  have hc : x * y * x⁻¹ * y⁻¹ ∈ (projection (D.localCocycle v)).ker := by
    obtain ⟨d, hd⟩ := hx
    obtain ⟨e, he⟩ := hy
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, ← hd, ← he, ← map_inv,
      ← map_inv, ← map_mul, ← map_mul, ← map_mul, mul_comm d e, mul_inv_cancel_right,
      mul_inv_cancel, map_one]
  obtain ⟨c, hc'⟩ : ∃ c, inl (D.localCocycle v) c = x * y * x⁻¹ * y⁻¹ := by
    rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hc
    exact hc
  have hcen (a : A) (z : (D.localCocycle v).Extension) :
      z * inl (D.localCocycle v) a = inl (D.localCocycle v) a * z :=
    Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center _ a) z
  have hxy : x * y = inl (D.localCocycle v) c * y * x := by
    rw [hc']
    group
  have key (k : ℕ) : x ^ k * y = inl (D.localCocycle v) (c ^ k) * y * x ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc x ^ (k + 1) * y = x * (x ^ k * y) := by rw [pow_succ', mul_assoc]
        _ = x * (inl (D.localCocycle v) (c ^ k) * y * x ^ k) := by rw [ih]
        _ = inl (D.localCocycle v) (c ^ k) * (x * y) * x ^ k := by
          rw [← mul_assoc (inl (D.localCocycle v) (c ^ k)) x y, ← hcen (c ^ k) x]
          group
        _ = inl (D.localCocycle v) (c ^ (k + 1)) * y * x ^ (k + 1) := by
          rw [hxy, pow_succ, map_mul, pow_succ']
          group
  rw [key n, hA c, map_one, one_mul]

/-- The quotient `H v \ H̃_v` of the local torus preimage by a maximal abelian subgroup is finite:
an element of `H̃_v` whose diagonal entries are `n`-th powers is the product of an element of the
image of `A` and an `n`-th power, hence central in `H̃_v` and in `H v`, and the `n`-th powers have
finite index in `K_vˣ`. -/
theorem finite_kpLocalTorusCosets (hH : IsKPLocalMaximalAbelianFamily D H)
    (hA : ∀ a : A, a ^ n = 1) (v : NumberFieldPlace K) :
    Finite (Quotient (QuotientGroup.rightRel ((H v).subgroupOf (kpLocalTorusPreimage D v)))) := by
  classical
  let T := kpLocalTorusPreimage D v
  let e : (GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K v)).range ≃*
      (Fin r → (placeCompletion K v)ˣ) :=
    (MonoidHom.ofInjective Langlands.Covering.GenuineAutomorphic.diagonalMatrixUnits_injective).symm
  let π : T →* (GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K v)).range :=
    ((projection (D.localCocycle v)).comp T.subtype).codRestrict _ fun x => x.2
  let q : (Fin r → (placeCompletion K v)ˣ) →*
      (Fin r → (placeCompletion K v)ˣ ⧸ (powMonoidHom n : (placeCompletion K v)ˣ →* _).range) :=
    MonoidHom.pi fun i => (QuotientGroup.mk' _).comp (Pi.evalMonoidHom _ i)
  let φ := q.comp (e.toMonoidHom.comp π)
  have : Finite ((placeCompletion K v)ˣ ⧸ (powMonoidHom n : (placeCompletion K v)ˣ →* _).range) :=
    finite_placeCompletion_units_quotient_pow n v
  have hker : φ.ker ≤ (H v).subgroupOf T := by
    intro x hx
    have hpow (i : Fin r) : ∃ s : (placeCompletion K v)ˣ, s ^ n = e (π x) i := by
      have h : (QuotientGroup.mk' (powMonoidHom n : (placeCompletion K v)ˣ →* _).range
          (e (π x) i)) = 1 := congrFun (MonoidHom.mem_ker.mp hx) i
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h
      obtain ⟨s, hs⟩ := h
      exact ⟨s, hs⟩
    choose s hs using hpow
    have hdiag : projection (D.localCocycle v) x.1 =
        (GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K v) s) ^ n := by
      rw [← map_pow]
      have h1 : s ^ n = e (π x) := funext fun i => by rw [Pi.pow_apply, hs i]
      rw [h1, MonoidHom.apply_ofInjective_symm]
      rfl
    let z := sectionMap (D.localCocycle v)
      (GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K v) s)
    have hz : z ∈ T := ⟨s, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, inl (D.localCocycle v) a = x.1 * (z ^ n)⁻¹ := by
      rw [← MonoidHom.mem_range, NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection,
        MonoidHom.mem_ker, map_mul, map_inv,
        map_pow, hdiag]
      exact mul_inv_cancel _
    have hx' : x.1 = inl (D.localCocycle v) a * z ^ n := by rw [ha, inv_mul_cancel_right]
    rw [Subgroup.mem_subgroupOf]
    refine mem_of_commute_of_isKPLocalMaximalAbelianFamily D hH x.2 fun m hm => ?_
    rw [hx', ← mul_assoc, Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center _ a) m,
      mul_assoc, ← pow_mul_comm_of_mem_kpLocalTorusPreimage D hA hz (hH.1 v hm), ← mul_assoc]
  have : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker (G := T)
    (G' := Fin r → (placeCompletion K v)ˣ ⧸ (powMonoidHom n : (placeCompletion K v)ˣ →* _).range) φ
  have : ((H v).subgroupOf T).FiniteIndex := Subgroup.finiteIndex_of_le hker
  exact Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm

end Local

section Cosets

variable {G : Type*} [Group G] {P T : Subgroup G}

/-- A representative of the right coset `P a` of an element `a` of `T` differs from `a` on the left
by an element of `P`. -/
theorem rightRel_subgroupOf_mul_inv_out_mem (a : T) :
    (a : G) * ((Quotient.out
      (Quotient.mk'' a : Quotient (QuotientGroup.rightRel (P.subgroupOf T))) : T) : G)⁻¹ ∈ P := by
  have h := Quotient.mk_out' (s₁ := QuotientGroup.rightRel (P.subgroupOf T)) a
  rwa [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf, Subgroup.coe_mul,
    Subgroup.coe_inv] at h

/-- Two elements `a, b` of `T` with `b a⁻¹ ∈ P` have the same right coset `P a = P b`. -/
theorem rightRel_subgroupOf_mk_eq_mk {a b : T} (h : (b : G) * (a : G)⁻¹ ∈ P) :
    (Quotient.mk'' a : Quotient (QuotientGroup.rightRel (P.subgroupOf T))) = Quotient.mk'' b :=
  Quotient.sound' (by
    rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
    exact h)

/-- Two right cosets whose representatives differ on the left by an element of `P` are equal. -/
theorem rightRel_subgroupOf_eq_of_out {q₁ q₂ : Quotient (QuotientGroup.rightRel (P.subgroupOf T))}
    (h : ((Quotient.out q₂ : T) : G) * ((Quotient.out q₁ : T) : G)⁻¹ ∈ P) : q₁ = q₂ := by
  rw [← Quotient.out_eq' q₁, ← Quotient.out_eq' q₂]
  exact rightRel_subgroupOf_mk_eq_mk h

end Cosets

section Global

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  {H : ∀ v, Subgroup (D.localCocycle v).Extension}

omit [NeZero n] in
/-- An element of the adelic cover lies in `G̃_𝔸(S)` exactly when it is the image of a restricted
family whose components at the places outside `S` lie in the lifted levels. -/
theorem mem_kpPlaceSetCover_iff (S : Finset (NumberFieldPlace K)) (x : D.cocycle.Extension) :
    x ∈ kpPlaceSetCover D S ↔
      ∃ y : D.RestrictedLocalCovers, (∀ w ∉ S, y w ∈ D.liftedLevel w) ∧ D.coverMap y = x := by
  unfold kpPlaceSetCover kpAdelicLocalProduct
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, fun w hw => ?_, rfl⟩
    have h := hy w
    dsimp only at h
    rwa [ite_eq_right hw] at h
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, fun w => ?_, rfl⟩
    dsimp only
    split_ifs with hw
    · exact Subgroup.mem_top _
    · exact hy w hw

omit [NeZero n] in
/-- `G̃_𝔸(S)` grows with `S`. -/
theorem kpPlaceSetCover_mono {S S' : Finset (NumberFieldPlace K)} (h : S ⊆ S') :
    kpPlaceSetCover D S ≤ kpPlaceSetCover D S' := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_kpPlaceSetCover_iff D S x).mp hx
  exact (mem_kpPlaceSetCover_iff D S' _).mpr ⟨y, fun w hw => hy w fun hwS => hw (h hwS), rfl⟩

/-- The image of a restricted family lies in `H̃_𝔸` exactly when every component lies in the local
torus preimage. -/
theorem coverMap_mem_kpAdelicTorusPreimage_iff (y : D.RestrictedLocalCovers) :
    D.coverMap y ∈ kpAdelicTorusPreimage D ↔ ∀ w, y w ∈ kpLocalTorusPreimage D w :=
  mem_kpAdelicTorusPreimage_iff D _

variable [DecidableEq (NumberFieldPlace K)]

/-- For `v ∈ S`, the local cover at `v` maps the local torus preimage `H̃_v` into
`H̃_𝔸(S) = H̃_𝔸 ∩ G̃_𝔸(S)`. -/
theorem localEmbedding_mem_kpPlaceSetTorus {S : Finset (NumberFieldPlace K)}
    {v : NumberFieldPlace K}
    (hv : v ∈ S) {u : (D.localCocycle v).Extension} (hu : u ∈ kpLocalTorusPreimage D v) :
    D.localEmbedding v u ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S := by
  have ht :
      D.coverMap (RestrictedProduct.mulSingle D.liftedLevel v u) ∈ kpAdelicTorusPreimage D := by
    refine (coverMap_mem_kpAdelicTorusPreimage_iff D _).mpr fun w => ?_
    by_cases hw : w = v
    · subst hw
      rw [RestrictedProduct.mulSingle_eq_same]
      exact hu
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
      exact (kpLocalTorusPreimage D w).one_mem
  refine ⟨ht, (mem_kpPlaceSetCover_iff D S _).mpr
    ⟨RestrictedProduct.mulSingle D.liftedLevel v u, fun w hw => ?_, rfl⟩⟩
  rw [RestrictedProduct.mulSingle_eq_of_ne _ _ fun (h : w = v) => hw (h ▸ hv)]
  exact (D.liftedLevel w).one_mem

/-- At a place `v ∉ S` where the lifted level meets `H̃_v` inside `H v`, every element of
`H̃_𝔸(S)` commutes with the image of `H v` in the adelic cover. -/
theorem commute_localEmbedding_of_mem_kpPlaceSetTorus (hH : IsKPLocalMaximalAbelianFamily D H)
    {S : Finset (NumberFieldPlace K)} {v : NumberFieldPlace K} (hv : v ∉ S)
    (hlev : D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v) {η : D.cocycle.Extension}
    (hη : η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S) {m : (D.localCocycle v).Extension}
    (hm : m ∈ H v) : η * D.localEmbedding v m = D.localEmbedding v m * η := by
  obtain ⟨y, hy, rfl⟩ := (mem_kpPlaceSetCover_iff D S η).mp hη.2
  have hyv : y v ∈ H v := hlev ⟨hy v hv, (coverMap_mem_kpAdelicTorusPreimage_iff D y).mp hη.1 v⟩
  have h := coverMap_conj_localEmbedding D y v m
  rw [hH.2.1 v _ hyv m hm, mul_inv_cancel_right, mul_inv_eq_iff_eq_mul] at h
  exact h

/-- Every element of `H̃_𝔸(S ∪ {v})` is the product `η ι_v(u)` of an element `η` of `H̃_𝔸(S)` and
the image of an element `u` of the local torus preimage `H̃_v`. -/
theorem exists_mul_localEmbedding_of_mem_kpPlaceSetTorus_insert {S : Finset (NumberFieldPlace K)}
    {v : NumberFieldPlace K} {y' : D.cocycle.Extension}
    (hy' : y' ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D (insert v S)) :
    ∃ η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S, ∃ u ∈ kpLocalTorusPreimage D v,
      y' = η * D.localEmbedding v u := by
  obtain ⟨y, hy, rfl⟩ := (mem_kpPlaceSetCover_iff D _ y').mp hy'.2
  have ht := (coverMap_mem_kpAdelicTorusPreimage_iff D y).mp hy'.1
  set s := RestrictedProduct.mulSingle D.liftedLevel v (y v) with hs
  have hcomp (w : NumberFieldPlace K) : (y * s⁻¹) w = if w = v then 1 else y w := by
    rw [RestrictedProduct.mul_apply, RestrictedProduct.inv_apply]
    split_ifs with hw
    · subst hw
      rw [hs, RestrictedProduct.mulSingle_eq_same, mul_inv_cancel]
    · rw [hs, RestrictedProduct.mulSingle_eq_of_ne _ _ hw, inv_one, mul_one]
  refine ⟨D.coverMap (y * s⁻¹), ⟨(coverMap_mem_kpAdelicTorusPreimage_iff D _).mpr fun w => ?_,
    (mem_kpPlaceSetCover_iff D S _).mpr ⟨y * s⁻¹, fun w hw => ?_, rfl⟩⟩, y v, ht v, ?_⟩
  · rw [hcomp]
    split_ifs
    · exact (kpLocalTorusPreimage D w).one_mem
    · exact ht w
  · rw [hcomp]
    split_ifs with hwv
    · exact (D.liftedLevel w).one_mem
    · exact hy w (by simp [hwv, hw])
  · show D.coverMap y = D.coverMap (y * s⁻¹) * D.coverMap s
    rw [← map_mul, inv_mul_cancel_right]

/-- If `η' ι_v(u') = h η ι_v(u)` with `η, η' ∈ H̃_𝔸(S)`, `u, u'` in the local cover at `v` and
`h ∈ H̃_{*,𝔸}`, at a place `v ∉ S` where the lifted level meets `H̃_v` inside `H v`, then
`η' η⁻¹ ∈ H̃_{*,𝔸}` and `u' u⁻¹ ∈ H v`. -/
theorem mul_inv_mem_of_mul_localEmbedding_eq (hH : IsKPLocalMaximalAbelianFamily D H)
    {S : Finset (NumberFieldPlace K)} {v : NumberFieldPlace K} (hv : v ∉ S)
    (hlev : D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v) {η η' : D.cocycle.Extension}
    (hη : η ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S)
    (hη' : η' ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S)
    {u u' : (D.localCocycle v).Extension} {h : D.cocycle.Extension}
    (hh : h ∈ kpAdelicLocalProduct D H)
    (heq : η' * D.localEmbedding v u' = h * (η * D.localEmbedding v u)) :
    η' * η⁻¹ ∈ kpAdelicLocalProduct D H ∧ u' * u⁻¹ ∈ H v := by
  have hg : u' * u⁻¹ ∈ H v := by
    obtain ⟨z, hz, rfl⟩ := hh
    obtain ⟨a, ha, rfl⟩ := (mem_kpPlaceSetCover_iff D S η).mp hη.2
    obtain ⟨a', ha', rfl⟩ := (mem_kpPlaceSetCover_iff D S η').mp hη'.2
    have hav : a v ∈ H v :=
      hlev ⟨ha v hv, (coverMap_mem_kpAdelicTorusPreimage_iff D a).mp hη.1 v⟩
    have ha'v : a' v ∈ H v :=
      hlev ⟨ha' v hv, (coverMap_mem_kpAdelicTorusPreimage_iff D a').mp hη'.1 v⟩
    set X := z * (a * RestrictedProduct.mulSingle D.liftedLevel v u) with hX
    set Y := a' * RestrictedProduct.mulSingle D.liftedLevel v u' with hY
    have hker : X⁻¹ * Y ∈ D.coverMap.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      change (D.coverMap X)⁻¹ * D.coverMap Y = 1
      rw [hX, hY, map_mul, map_mul, map_mul]
      change (D.coverMap z * (D.coverMap a * D.localEmbedding v u))⁻¹ *
        (D.coverMap a' * D.localEmbedding v u') = 1
      rw [heq, inv_mul_cancel]
    have hright := ((D.mem_ker_coverMap_iff _).mp hker).1 v
    set c := ((X⁻¹ * Y) v).left
    have hinl : (X⁻¹ * Y) v = inl (D.localCocycle v) c :=
      NormalizedTwoCocycle.Extension.ext rfl hright
    have hXv : X v = z v * (a v * u) := by
      rw [hX, RestrictedProduct.mul_apply, RestrictedProduct.mul_apply,
        RestrictedProduct.mulSingle_eq_same]
    have hYv' : Y v = a' v * u' := by
      rw [hY, RestrictedProduct.mul_apply, RestrictedProduct.mulSingle_eq_same]
    have hYv : a' v * u' = z v * (a v * u) * inl (D.localCocycle v) c := by
      rw [← hYv', ← hXv, ← hinl, ← RestrictedProduct.mul_apply, mul_inv_cancel_left]
    have hc : u * inl (D.localCocycle v) c = inl (D.localCocycle v) c * u :=
      Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center _ c) u
    have hcalc : u' * u⁻¹ = (a' v)⁻¹ * z v * a v * inl (D.localCocycle v) c := by
      calc u' * u⁻¹ = (a' v)⁻¹ * (a' v * u') * u⁻¹ := by group
        _ = (a' v)⁻¹ * (z v * (a v * u) * inl (D.localCocycle v) c) * u⁻¹ := by rw [hYv]
        _ = (a' v)⁻¹ * z v * a v * (u * inl (D.localCocycle v) c) * u⁻¹ := by group
        _ = (a' v)⁻¹ * z v * a v * inl (D.localCocycle v) c := by rw [hc]; group
    rw [hcalc]
    exact (H v).mul_mem ((H v).mul_mem ((H v).mul_mem ((H v).inv_mem ha'v) (hz v)) hav)
      (inl_mem_of_isKPLocalMaximalAbelianFamily D hH v c)
  refine ⟨?_, hg⟩
  have hw : D.localEmbedding v ((u' * u⁻¹)⁻¹) =
      D.localEmbedding v u * (D.localEmbedding v u')⁻¹ := by
    rw [mul_inv_rev, inv_inv, map_mul, map_inv]
  have hcomm := commute_localEmbedding_of_mem_kpPlaceSetTorus D hH hv hlev hη ((H v).inv_mem hg)
  have e1 : η' = h * (η * D.localEmbedding v u) * (D.localEmbedding v u')⁻¹ := by
    rw [← heq, mul_inv_cancel_right]
  have hcalc : η' * η⁻¹ = h * D.localEmbedding v ((u' * u⁻¹)⁻¹) := by
    calc η' * η⁻¹ = h * (η * (D.localEmbedding v u * (D.localEmbedding v u')⁻¹)) * η⁻¹ := by
          rw [e1]; group
      _ = h * (D.localEmbedding v ((u' * u⁻¹)⁻¹) * η) * η⁻¹ := by rw [← hw, hcomm]
      _ = h * D.localEmbedding v ((u' * u⁻¹)⁻¹) := by group
  rw [hcalc]
  exact (kpAdelicLocalProduct D H).mul_mem hh
    (localEmbedding_mem_kpAdelicLocalProduct D H v ((H v).inv_mem hg))

/-- For a finite set `S` of places outside of which the lifted level meets `H̃_w` inside `H w`, the
coset space `H̃_{*,𝔸}(S) \ H̃_𝔸(S)` is finite: it is the image of the product over `w ∈ S` of the
finite local coset spaces `H w \ H̃_w`. -/
theorem finite_kpPlaceSetTorusCosets (hH : IsKPLocalMaximalAbelianFamily D H)
    (hA : ∀ a : A, a ^ n = 1) (S : Finset (NumberFieldPlace K))
    (hS : ∀ w ∉ S, D.liftedLevel w ⊓ kpLocalTorusPreimage D w ≤ H w) :
    Finite (KPPlaceSetTorusCosets D H S) := by
  classical
  -- the restricted family with components `x` on `S` and `1` off `S`
  obtain ⟨ext, hext⟩ : ∃ ext : (∀ w : S, (D.localCocycle w).Extension) → D.RestrictedLocalCovers,
      ∀ x w, ext x w = if hw : w ∈ S then x ⟨w, hw⟩ else 1 := by
    refine ⟨fun x => ⟨fun w => if hw : w ∈ S then x ⟨w, hw⟩ else 1,
      Filter.eventually_cofinite.mpr (S.finite_toSet.subset fun w hw => ?_)⟩, fun _ _ => rfl⟩
    by_contra h
    have h' : w ∉ S := fun h'' => h (Finset.mem_coe.mpr h'')
    exact hw (by simp [h'])
  let L : ∀ w : NumberFieldPlace K, Type _ := fun w =>
    Quotient (QuotientGroup.rightRel ((H w).subgroupOf (kpLocalTorusPreimage D w)))
  let rep : (∀ w : S, L w) → ∀ w : S, (D.localCocycle w).Extension := fun x w =>
    ((Quotient.out (x w) : kpLocalTorusPreimage D w) : (D.localCocycle w).Extension)
  have hrep (x : ∀ w : S, L w) (w : S) : rep x w ∈ kpLocalTorusPreimage D w :=
    (Quotient.out (x w)).2
  have hmem (x : ∀ w : S, L w) :
      D.coverMap (ext (rep x)) ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S := by
    refine ⟨(coverMap_mem_kpAdelicTorusPreimage_iff D _).mpr fun w => ?_,
      (mem_kpPlaceSetCover_iff D S _).mpr ⟨_, fun w hw => ?_, rfl⟩⟩
    · rw [hext]
      split_ifs with hw
      · exact hrep x ⟨w, hw⟩
      · exact (kpLocalTorusPreimage D w).one_mem
    · rw [hext, dite_eq_right hw]
      exact (D.liftedLevel w).one_mem
  let g : (∀ w : S, L w) → KPPlaceSetTorusCosets D H S := fun x => Quotient.mk'' ⟨_, hmem x⟩
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨⟨y, hy⟩, rfl⟩ : ∃ y, Quotient.mk'' y = q := ⟨_, Quotient.out_eq' q⟩
    obtain ⟨a, ha, rfl⟩ := (mem_kpPlaceSetCover_iff D S y).mp hy.2
    have ht := (coverMap_mem_kpAdelicTorusPreimage_iff D a).mp hy.1
    let x : ∀ w : S, L w := fun w => Quotient.mk'' ⟨a w, ht w⟩
    have hx (w : S) : a w * (rep x w)⁻¹ ∈ H w :=
      rightRel_subgroupOf_mul_inv_out_mem (P := H w) ⟨a w, ht w⟩
    refine ⟨x, rightRel_subgroupOf_mk_eq_mk ⟨?_, ?_⟩⟩
    · change D.coverMap a * (D.coverMap (ext (rep x)))⁻¹ ∈ kpAdelicLocalProduct D H
      rw [← map_inv, ← map_mul]
      refine ⟨_, fun w => ?_, rfl⟩
      change a w * (ext (rep x) w)⁻¹ ∈ H w
      rw [hext]
      split_ifs with hw
      · exact hx ⟨w, hw⟩
      · rw [inv_one, mul_one]
        exact hS w hw ⟨ha w hw, ht w⟩
    · exact (kpPlaceSetCover D S).mul_mem hy.2 ((kpPlaceSetCover D S).inv_mem (hmem x).2)
  have : ∀ w : S, Finite (L w) := fun w => finite_kpLocalTorusCosets D hH hA w
  exact Finite.of_surjective g hg

/-- The one-place splitting of the sums over the coset spaces: for `v ∉ S`, where the lifted levels
meet the local torus preimages inside `H` at the places outside `S`, and a function `F` on the
adelic cover that is constant on the cosets `H̃_{*,𝔸} y` of `H̃_𝔸(S ∪ {v})`,
`∑_{y ∈ H̃_{*,𝔸}(S ∪ {v}) \ H̃_𝔸(S ∪ {v})} F(y)`
`= ∑_{η ∈ H̃_{*,𝔸}(S) \ H̃_𝔸(S)} ∑_{u ∈ H v \ H̃_v} F(η ι_v(u))`,
each sum over chosen representatives. -/
theorem finsum_kpPlaceSetTorusCosets_insert {M : Type*} [AddCommMonoid M]
    (hH : IsKPLocalMaximalAbelianFamily D H) (hA : ∀ a : A, a ^ n = 1)
    {S : Finset (NumberFieldPlace K)} {v : NumberFieldPlace K} (hv : v ∉ S)
    (hS : ∀ w ∉ S, D.liftedLevel w ⊓ kpLocalTorusPreimage D w ≤ H w) (F : D.cocycle.Extension → M)
    (hF : ∀ y ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D (insert v S),
      ∀ y' ∈ kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D (insert v S),
      y' * y⁻¹ ∈ kpAdelicLocalProduct D H → F y' = F y) :
    ∑ᶠ q : KPPlaceSetTorusCosets D H (insert v S), F (Quotient.out q).1 =
      ∑ᶠ q : KPPlaceSetTorusCosets D H S,
        ∑ᶠ x : Quotient (QuotientGroup.rightRel ((H v).subgroupOf (kpLocalTorusPreimage D v))),
          F ((Quotient.out q).1 * D.localEmbedding v (Quotient.out x).1) := by
  classical
  have hlev := hS v hv
  have hsub : kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S ≤
      kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D (insert v S) :=
    inf_le_inf_left _ (kpPlaceSetCover_mono D (Finset.subset_insert v S))
  have hmem (q : KPPlaceSetTorusCosets D H S)
      (x : Quotient (QuotientGroup.rightRel ((H v).subgroupOf (kpLocalTorusPreimage D v)))) :
      (Quotient.out q).1 * D.localEmbedding v (Quotient.out x).1 ∈
        kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D (insert v S) :=
    Subgroup.mul_mem _ (hsub (Quotient.out q).2)
      (localEmbedding_mem_kpPlaceSetTorus D (Finset.mem_insert_self v S) (Quotient.out x).2)
  let Φ : KPPlaceSetTorusCosets D H S ×
      Quotient (QuotientGroup.rightRel ((H v).subgroupOf (kpLocalTorusPreimage D v))) →
      KPPlaceSetTorusCosets D H (insert v S) :=
    fun p => Quotient.mk'' ⟨_, hmem p.1 p.2⟩
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro ⟨q₁, x₁⟩ ⟨q₂, x₂⟩ h
      have h' := Quotient.exact' h
      rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf, Subgroup.coe_mul,
        Subgroup.coe_inv] at h'
      have heq : (Quotient.out q₂).1 * D.localEmbedding v (Quotient.out x₂).1 =
          ((Quotient.out q₂).1 * D.localEmbedding v (Quotient.out x₂).1) *
            ((Quotient.out q₁).1 * D.localEmbedding v (Quotient.out x₁).1)⁻¹ *
          ((Quotient.out q₁).1 * D.localEmbedding v (Quotient.out x₁).1) := by group
      obtain ⟨h₁, h₂⟩ := mul_inv_mem_of_mul_localEmbedding_eq D hH hv hlev (Quotient.out q₁).2
        (Quotient.out q₂).2 h'.1 heq
      exact Prod.ext (rightRel_subgroupOf_eq_of_out ⟨h₁, (kpPlaceSetCover D S).mul_mem
        (Quotient.out q₂).2.2 ((kpPlaceSetCover D S).inv_mem (Quotient.out q₁).2.2)⟩)
        (rightRel_subgroupOf_eq_of_out h₂)
    · intro q'
      obtain ⟨η, hη, u, hu, hy⟩ :=
        exists_mul_localEmbedding_of_mem_kpPlaceSetTorus_insert D (Quotient.out q').2
      refine ⟨(Quotient.mk'' ⟨η, hη⟩, Quotient.mk'' ⟨u, hu⟩), ?_⟩
      have k₁ := rightRel_subgroupOf_mul_inv_out_mem
        (P := kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S)
        (⟨η, hη⟩ : ↥(kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S))
      have k₂ := rightRel_subgroupOf_mul_inv_out_mem (P := H v)
        (⟨u, hu⟩ : ↥(kpLocalTorusPreimage D v))
      have hc := commute_localEmbedding_of_mem_kpPlaceSetTorus D hH hv hlev hη k₂
      rw [← Quotient.out_eq' q']
      apply rightRel_subgroupOf_mk_eq_mk
      refine ⟨?_, (kpPlaceSetCover D _).mul_mem (Quotient.out q').2.2
        ((kpPlaceSetCover D _).inv_mem (hmem _ _).2)⟩
      set e₁ := ((Quotient.out (Quotient.mk'' ⟨η, hη⟩ : KPPlaceSetTorusCosets D H S) :
        ↥(kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S)) : D.cocycle.Extension) with he₁
      set e₂ := ((Quotient.out (Quotient.mk'' ⟨u, hu⟩ : Quotient (QuotientGroup.rightRel
        ((H v).subgroupOf (kpLocalTorusPreimage D v)))) : ↥(kpLocalTorusPreimage D v)) :
          (D.localCocycle v).Extension) with he₂
      have key : (Quotient.out q').1 * (e₁ * D.localEmbedding v e₂)⁻¹ =
          D.localEmbedding v (u * e₂⁻¹) * (η * e₁⁻¹) := by
        rw [hy]
        calc η * D.localEmbedding v u * (e₁ * D.localEmbedding v e₂)⁻¹ =
            (η * D.localEmbedding v (u * e₂⁻¹)) * e₁⁻¹ := by rw [map_mul, map_inv]; group
          _ = D.localEmbedding v (u * e₂⁻¹) * (η * e₁⁻¹) := by rw [hc]; group
      change (Quotient.out q').1 * (e₁ * D.localEmbedding v e₂)⁻¹ ∈ _
      rw [key]
      exact (kpAdelicLocalProduct D H).mul_mem (localEmbedding_mem_kpAdelicLocalProduct D H v k₂)
        k₁.1
  have hval (p : KPPlaceSetTorusCosets D H S ×
      Quotient (QuotientGroup.rightRel ((H v).subgroupOf (kpLocalTorusPreimage D v)))) :
      F (Quotient.out (Φ p)).1 =
        F ((Quotient.out p.1).1 * D.localEmbedding v (Quotient.out p.2).1) := by
    have k := rightRel_subgroupOf_mul_inv_out_mem
      (P := kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D (insert v S))
      (⟨_, hmem p.1 p.2⟩ : ↥(kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D (insert v S)))
    have k' := (kpAdelicLocalProduct D H).inv_mem k.1
    rw [mul_inv_rev, inv_inv] at k'
    exact hF _ (hmem p.1 p.2) _ (Quotient.out (Φ p)).2 k'
  have : Finite (KPPlaceSetTorusCosets D H S) := finite_kpPlaceSetTorusCosets D hH hA S hS
  have : Finite (Quotient (QuotientGroup.rightRel ((H v).subgroupOf (kpLocalTorusPreimage D v)))) :=
    finite_kpLocalTorusCosets D hH hA v
  let _ := Fintype.ofFinite (KPPlaceSetTorusCosets D H S)
  let _ := Fintype.ofFinite
    (Quotient (QuotientGroup.rightRel ((H v).subgroupOf (kpLocalTorusPreimage D v))))
  calc ∑ᶠ q : KPPlaceSetTorusCosets D H (insert v S), F (Quotient.out q).1
      = ∑ᶠ p, F (Quotient.out (Φ p)).1 := (finsum_comp Φ hΦ).symm
    _ = ∑ᶠ p : KPPlaceSetTorusCosets D H S ×
          Quotient (QuotientGroup.rightRel ((H v).subgroupOf (kpLocalTorusPreimage D v))),
          F ((Quotient.out p.1).1 * D.localEmbedding v (Quotient.out p.2).1) := finsum_congr hval
    _ = _ := by
      rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun q _ => (finsum_eq_sum_of_fintype _).symm

end Global

end Langlands.KazhdanPatterson
