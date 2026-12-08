import Langlands.Covering.KazhdanPatterson.KPLocalSphericalVectors
import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods

/-!
# Spherical factorization in the Kazhdan–Patterson cover

An induced genuine function factors at the tame places where it has integral
level and the inducing character is unramified, provided the integral torus
lifts distinguish the torus cosets outside the inducing subgroup. The remaining
factor is a function of the components at the other places.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open KTheory NumberField
open NormalizedTwoCocycle.Extension (inl projection)
open scoped RestrictedProduct
open Classical

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "V" => NumberFieldPlace K
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "G" => NormalizedTwoCocycle.Extension D.cocycle
local notation "π" => kpNumberFieldAdelicProjection D
local notation "L" => D.liftedLevel
local notation "Q" => kpLocalTorusPreimage D

omit [NeZero n] in
private theorem commute_coverMap_localEmbedding (x : D.RestrictedLocalCovers) (v : V)
    (hx : x v = 1) (y : E v) : Commute (D.coverMap x) (D.localEmbedding v y) := by
  have h : Commute x (RestrictedProduct.mulSingle L v y) := by
    apply RestrictedProduct.ext
    intro w
    by_cases hw : w = v
    · subst w
      simp [hx]
    · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
  exact h.map D.coverMap

omit [NeZero n] in
private theorem localEmbedding_torus_commutator (v : V) {k m : E v}
    (hk : k ∈ Q v) (hm : m ∈ Q v) (hkm : ¬ Commute k m) :
    ∃ a : A, a ≠ 1 ∧ D.localEmbedding v (k * m * k⁻¹ * m⁻¹) = inl D.cocycle a := by
  let c := k * m * k⁻¹ * m⁻¹
  let a := c.left
  let q := projection (D.localCocycle v)
  have hq : Commute (q k) (q m) := by
    obtain ⟨b, hb⟩ := hk
    obtain ⟨d, hd⟩ := hm
    change GroupScheme.GeneralLinear.diagonalMatrixUnits _ b = q k at hb
    change GroupScheme.GeneralLinear.diagonalMatrixUnits _ d = q m at hd
    rw [← hb, ← hd]
    exact (Commute.all b d).map _
  have hqc : q c = 1 := by
    simp only [c, map_mul, map_inv, hq.eq, mul_inv_cancel_right, mul_inv_cancel]
  have hc : c = inl (D.localCocycle v) a :=
    NormalizedTwoCocycle.Extension.ext rfl hqc
  refine ⟨a, ?_, ?_⟩
  · intro ha
    apply hkm
    calc
      k * m = c * (m * k) := by dsimp [c]; group
      _ = m * k := by rw [hc, ha, map_one, one_mul]
  · rw [show k * m * k⁻¹ * m⁻¹ = c from rfl, hc, D.localEmbedding_inl]

section LocalLaw

variable [TopologicalSpace (NormalizedTwoCocycle.Extension D.cocycle)]
  {σ : RationalGL K r →* NormalizedTwoCocycle.Extension D.cocycle}
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  (H : ∀ v, Subgroup (NormalizedTwoCocycle.Extension (D.localCocycle v)))
  (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  (ω' : kpAdelicLocalProduct D H →* ℂˣ)
  (ε : A →* ℂˣ)
  {ψ : NormalizedTwoCocycle.Extension D.cocycle → ℂ}

local notation "W" => kpLocalLiftedUnipotent D hA
local notation "χ" => kpLocalSphericalCharacter D H hB ω'
local notation "F" => fun v => kpLocalSphericalVector D hA v (H v) (χ v)

private theorem kp_mul_localUnipotent (hψ : IsBorelInducedLaw π U (kpAdelicLocalProduct D H) hB ω' ψ)
    (v : V) {u : E v} (hu : u ∈ W v) (g : G) : ψ (D.localEmbedding v u * g) = ψ g := by
  let P : Submonoid (E v) :=
    { carrier := {u | ∀ g, ψ (D.localEmbedding v u * g) = ψ g}
      one_mem' := fun g => by simp
      mul_mem' := by
        intro x y hx hy g
        change ψ (D.localEmbedding v (x * y) * g) = ψ g
        rw [map_mul, mul_assoc]
        exact (hx (D.localEmbedding v y * g)).trans (hy g) }
  have huP := kpLocalLiftedUnipotent_le_of_blockUnipotent D hA v P (fun hab C g => by
    rw [localEmbedding_kpLocalUpperUnipotentLift_blockUnipotent D hA v hab
      (U.isUnipotentLift hab)]
    exact hψ.2 hab _ g) hu
  exact huP g

private theorem kp_mul_localTorus (hψ : IsBorelInducedLaw π U (kpAdelicLocalProduct D H) hB ω' ψ)
    (v : V) (m : H v) (g : G) : ψ (D.localEmbedding v m * g) = (χ v m : ℂ) * ψ g := by
  rw [coe_kpLocalSphericalCharacter]
  exact hψ.1 (kpLocalSubgroupEmbedding D H v m) g

private theorem kp_mul_localSphericalVector (v : V)
    (hψ : IsBorelInducedLaw π U (kpAdelicLocalProduct D H) hB ω' ψ)
    (hε : Function.Injective ε) (hgen : ∀ a e, ψ (inl D.cocycle a * e) = (ε a : ℂ) * ψ e)
    (hv : v ∈ kpNumberFieldTamePlaces n) (hH : H v ≤ Q v) (hL : L v ⊓ Q v ≤ H v)
    (hχ : ∀ m : H v, (m : E v) ∈ L v → χ v m = 1)
    (hsep : ∀ m ∈ Q v, m ∉ H v → ∃ k ∈ L v ⊓ Q v, ¬ Commute k m)
    (hlevel : ∀ k ∈ L v, ∀ e, ψ (e * D.localEmbedding v k) = ψ e)
    (x : D.RestrictedLocalCovers) (hx : x v = 1) (y : E v) :
    ψ (D.localEmbedding v y * D.coverMap x) = F v y * ψ (D.coverMap x) := by
  obtain ⟨m, hm, u, hu, k, hk, rfl⟩ :=
    exists_kpLocalTorus_mul_unipotent_mul_liftedLevel D hA v hv y
  have hkx := commute_coverMap_localEmbedding D x v hx k
  have hreduce : ψ (D.localEmbedding v (m * u * k) * D.coverMap x) =
      ψ (D.localEmbedding v m * D.coverMap x) := by
    have he : D.localEmbedding v (m * u * k) * D.coverMap x =
        (D.localEmbedding v m * (D.localEmbedding v u * D.coverMap x)) *
          D.localEmbedding v k := by
      simp only [map_mul, mul_assoc, hkx.eq]
    have hmu : D.localEmbedding v m * (D.localEmbedding v u * D.coverMap x) =
        D.localEmbedding v (m * u * m⁻¹) * (D.localEmbedding v m * D.coverMap x) := by
      simp only [map_mul, map_inv]
      group
    rw [he, hlevel k hk, hmu, kp_mul_localUnipotent D hA U H hB ω' hψ v
      (conj_mem_kpLocalLiftedUnipotent D hA v hm hu)]
  rw [hreduce]
  by_cases hmH : m ∈ H v
  · have he : F v (m * u * k) = (χ v ⟨m, hmH⟩ : ℂ) :=
      kpLocalSphericalVector_apply D hA v (χ v) hv hH hχ ⟨m, hmH⟩ ⟨u, hu⟩ ⟨k, hk⟩
    rw [he]
    exact kp_mul_localTorus D U H hB ω' hψ v ⟨m, hmH⟩ (D.coverMap x)
  · have hnot : ¬ ∃ (m' : H v) (u' : W v) (k' : L v),
        m * u * k = (m' : E v) * u' * k' := by
      rintro ⟨m', u', k', he⟩
      let t := (m' : E v)⁻¹ * m
      have ht : t ∈ Q v := mul_mem (inv_mem (hH m'.property)) hm
      let u₀ := t⁻¹ * (u' : E v)⁻¹ * t * u
      have hu₀ : u₀ ∈ W v := by
        apply mul_mem _ hu
        simpa only [inv_inv] using
          conj_mem_kpLocalLiftedUnipotent D hA v (inv_mem ht) (inv_mem u'.property)
      have htL : t * u₀ ∈ L v := by
        have he' : t * u₀ = (k' : E v) * k⁻¹ := calc
          _ = (u' : E v)⁻¹ * (m' : E v)⁻¹ * (m * u * k) * k⁻¹ := by
            dsimp [u₀, t]
            group
          _ = _ := by rw [he]; group
        rw [he']
        exact mul_mem k'.property (inv_mem hk)
      have htH := hL ⟨kpLocalTorus_mem_liftedLevel_of_mul D hA v hv ht hu₀ htL, ht⟩
      have hmt := mul_mem m'.property htH
      exact hmH (by simpa only [t, mul_inv_cancel_left] using hmt)
    have hzero : F v (m * u * k) = 0 := kpLocalSphericalVector_eq_zero D hA v (χ v) _ hnot
    rw [hzero, zero_mul]
    obtain ⟨k₀, hk₀, hkm⟩ := hsep m hm hmH
    obtain ⟨a, ha, he⟩ := localEmbedding_torus_commutator D v hk₀.2 hm hkm
    let M := D.localEmbedding v m
    let J := D.localEmbedding v k₀
    let g := D.coverMap x
    have hJ : ∀ e, ψ (J * e) = ψ e := fun e => by
      rw [kp_mul_localTorus D U H hB ω' hψ v ⟨k₀, hL hk₀⟩ e, hχ ⟨k₀, hL hk₀⟩ hk₀.1,
        Units.val_one, one_mul]
    have hcomm : J * (M * g) = inl D.cocycle a * ((M * g) * J) := by
      rw [← he, map_mul, map_mul, map_mul, map_inv, map_inv]
      change J * (M * g) = J * M * J⁻¹ * M⁻¹ * (M * g * J)
      have hgj : g * J = J * g := (commute_coverMap_localEmbedding D x v hx k₀).eq
      rw [mul_assoc M g J, hgj]
      group
    have heq : ψ (M * g) = (ε a : ℂ) * ψ (M * g) := calc
      _ = ψ (J * (M * g)) := (hJ _).symm
      _ = _ := by rw [hcomm, hgen, hlevel k₀ hk₀.1]
    by_contra hn
    have hea : (ε a : ℂ) = 1 :=
      mul_right_cancel₀ hn (by rw [← heq, one_mul])
    apply ha (hε ?_)
    apply Units.ext
    simpa only [map_one, Units.val_one] using hea

omit [NeZero n] in
private def keepLocalComponents (S : Finset V) (x : ∀ v, E v) : D.RestrictedLocalCovers :=
  ⟨fun v => if v ∈ S then x v else 1, S.finite_toSet.eventually_cofinite_notMem.mono fun v hv => by
    change v ∉ S at hv
    change (if v ∈ S then x v else 1) ∈ L v
    rw [ite_eq_right hv]
    exact (L v).one_mem⟩

omit [NeZero n] [TopologicalSpace (NormalizedTwoCocycle.Extension D.cocycle)] in
private theorem keepLocalComponents_apply (S : Finset V) (x : ∀ v, E v) (v : V) :
    keepLocalComponents D S x v = if v ∈ S then x v else 1 :=
  rfl

omit [NeZero n] [TopologicalSpace (NormalizedTwoCocycle.Extension D.cocycle)] in
private theorem coverMap_keepLocalComponents_insert (S : Finset V) (v : V) (hv : v ∉ S)
    (x : ∀ v, E v) : D.coverMap (keepLocalComponents D (insert v S) x) =
      D.localEmbedding v (x v) * D.coverMap (keepLocalComponents D S x) := by
  change D.coverMap _ = D.coverMap (RestrictedProduct.mulSingle L v (x v)) * D.coverMap _
  rw [← map_mul]
  apply congrArg D.coverMap
  apply RestrictedProduct.ext
  intro w
  change keepLocalComponents D (insert v S) x w =
    RestrictedProduct.mulSingle L v (x v) w * keepLocalComponents D S x w
  by_cases hw : w = v
  · subst w
    simp only [keepLocalComponents_apply, Finset.mem_insert_self, ite_true,
      RestrictedProduct.mulSingle_eq_same, ite_eq_right hv, mul_one]
  · simp only [keepLocalComponents_apply, Finset.mem_insert, hw, false_or,
      RestrictedProduct.mulSingle_eq_of_ne _ _ hw, one_mul]

omit [NeZero n] [TopologicalSpace (NormalizedTwoCocycle.Extension D.cocycle)] in
/-- The exceptional-place factor evaluates the adelic function on the family whose
components outside the exceptional set are the identity. -/
def kpExceptionalSphericalFactor (T : Finset V) (ψ : G → ℂ) (t : ∀ v : T, E v.1) : ℂ :=
  ψ (D.coverMap (keepLocalComponents D T (fun v => if hv : v ∈ T then t ⟨v, hv⟩ else 1)))

set_option maxHeartbeats 600000 in
/-- An induced genuine function of integral level outside `T` factors there through the
local spherical vectors. This uses the separation of torus elements outside the inducing
subgroup by commutators with integral torus lifts, and right invariance under the full
product of the lifted levels away from some finite set. -/
theorem exists_kpAdelicSphericalFactorization (hψ : IsBorelInducedLaw π U (kpAdelicLocalProduct D H) hB ω' ψ)
    (hε : Function.Injective ε) (hgen : ∀ a e, ψ (inl D.cocycle a * e) = (ε a : ℂ) * ψ e)
    (T : Finset V) (hT : ∀ v ∉ T, v ∈ kpNumberFieldTamePlaces n ∧ L v ⊓ Q v ≤ H v)
    (hH : ∀ v, H v ≤ Q v) (hχ : ∀ v ∉ T, ∀ m : H v, (m : E v) ∈ L v → χ v m = 1)
    (hsep : ∀ v ∉ T, ∀ m ∈ Q v, m ∉ H v → ∃ k ∈ L v ⊓ Q v, ¬ Commute k m)
    (hlevel : ∀ v ∉ T, ∀ k ∈ L v, ∀ e, ψ (e * D.localEmbedding v k) = ψ e)
    (haway : ∃ S : Finset V, ∀ k ∈ D.liftedLevelAway (S : Set V), ∀ e, ψ (e * k) = ψ e) :
    ∃ φ : (∀ v : T, E v.1) → ℂ, ∀ x : D.RestrictedLocalCovers,
      ψ (D.coverMap x) = φ (fun v => x v.1) * ∏ᶠ v : {v // v ∉ T}, F v.1 (x v.1) := by
  obtain ⟨S, hS⟩ := haway
  refine ⟨kpExceptionalSphericalFactor D T ψ, fun x => ?_⟩
  have hφ : kpExceptionalSphericalFactor D T ψ (fun v => x v.1) =
      ψ (D.coverMap (keepLocalComponents D T x)) := by
    unfold kpExceptionalSphericalFactor
    apply congrArg (ψ ∘ D.coverMap)
    apply RestrictedProduct.ext
    intro v
    by_cases hv : v ∈ T <;> simp [keepLocalComponents_apply, hv]
  let bad := (Filter.eventually_cofinite.mp x.2).toFinset
  let s := (S ∪ bad) \ T
  have hs : Disjoint s T := Finset.disjoint_sdiff.symm
  have hSsub : S ⊆ s ∪ T := by
    intro v hv
    simp only [s, Finset.mem_union, Finset.mem_sdiff]
    exact or_iff_not_imp_right.mpr fun hvT => ⟨Or.inl hv, hvT⟩
  have hxlevel (v : V) (hv : v ∉ s ∪ T) : x v ∈ L v := by
    by_contra hb
    have hb' : v ∈ bad := (Set.Finite.mem_toFinset _).mpr hb
    have hvT : v ∉ T := fun h => hv (Finset.mem_union_right _ h)
    exact hv (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hb', hvT⟩))
  let y := keepLocalComponents D (s ∪ T) x
  have hy : D.coverMap (y⁻¹ * x) ∈ D.liftedLevelAway (S : Set V) := by
    refine D.mem_liftedLevelAway_iff.mpr ⟨y⁻¹ * x, ?_, ?_, rfl⟩
    · intro v
      change (y v)⁻¹ * x v ∈ L v
      by_cases hv : v ∈ s ∪ T
      · simpa only [y, keepLocalComponents_apply, ite_eq_left hv, inv_mul_cancel] using (L v).one_mem
      · simpa only [y, keepLocalComponents_apply, ite_eq_right hv, inv_one, one_mul] using hxlevel v hv
    · intro v hv
      change (y v)⁻¹ * x v = 1
      simp only [y, keepLocalComponents_apply, ite_eq_left (hSsub hv), inv_mul_cancel]
  have hψx : ψ (D.coverMap x) = ψ (D.coverMap y) := calc
    _ = ψ (D.coverMap y * D.coverMap (y⁻¹ * x)) := by rw [← map_mul, mul_inv_cancel_left]
    _ = _ := hS _ hy _
  have hprod (b : Finset V) (hb : Disjoint b T) :
      ψ (D.coverMap (keepLocalComponents D (b ∪ T) x)) =
        kpExceptionalSphericalFactor D T ψ (fun v => x v.1) * ∏ v ∈ b, F v (x v) := by
    induction b using Finset.induction_on with
    | empty => simp only [Finset.empty_union, Finset.prod_empty, mul_one, hφ]
    | insert v b hv ih =>
      have hvT : v ∉ T := fun hvT => (Finset.disjoint_left.mp hb) (Finset.mem_insert_self _ _) hvT
      have hbT : Disjoint b T :=
        Finset.disjoint_left.mpr fun w hw => (Finset.disjoint_left.mp hb) (Finset.mem_insert_of_mem hw)
      have hv' : v ∉ b ∪ T := by simp [hv, hvT]
      have hx' : keepLocalComponents D (b ∪ T) x v = 1 := by
        rw [keepLocalComponents_apply, ite_eq_right hv']
      rw [Finset.insert_union, coverMap_keepLocalComponents_insert D (b ∪ T) v hv',
        kp_mul_localSphericalVector D hA U H hB ω' ε v hψ hε hgen (hT v hvT).1 (hH v) (hT v hvT).2
          (hχ v hvT) (hsep v hvT) (hlevel v hvT) _ hx',
        ih hbT, Finset.prod_insert hv]
      ring
  rw [hψx, hprod s hs]
  congr 1
  symm
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := s.subtype fun v => v ∉ T)]
  · exact Finset.prod_subtype_of_mem (s := s) (p := fun v => v ∉ T) (fun v => F v (x v))
      (Finset.disjoint_left.mp hs)
  · intro v hv
    change F v.1 (x v.1) ≠ 1 at hv
    rw [Finset.mem_coe, Finset.mem_subtype]
    by_contra hv'
    have hL := hxlevel v.1 (by simp [hv', v.property])
    have he : F v.1 (x v.1) = 1 := by
      have := kpLocalSphericalVector_apply D hA v.1 (χ v.1) (hT v.1 v.property).1 (hH v.1)
        (hχ v.1 v.property) 1 1 ⟨x v.1, hL⟩
      simpa only [Subgroup.coe_one, one_mul, map_one, Units.val_one] using this
    exact hv he

end LocalLaw

end Langlands.KazhdanPatterson
