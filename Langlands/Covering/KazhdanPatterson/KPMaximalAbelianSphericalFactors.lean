import Langlands.Covering.KazhdanPatterson.KPTorusTameCentralizer
import Langlands.Covering.KazhdanPatterson.KPPureTensorSphericalFactors

/-!
# Maximal commutative families and the spherical factors on the number field cover

On the number field cover of Kazhdan and Patterson, elements over the scalar-power subgroup
commute with the whole covered torus at every place. Hence a family of local maximal commutative
subgroups of the covered tori (`IsKPLocalMaximalAbelianFamily`) contains the local power centers,
and at a tame place every element of the covered torus commuting with the integral part
`K̃_v ∩ H̃_v` lies in `H v (K̃_v ∩ H̃_v)`. This is the centralizer hypothesis of
`eq_kpLocalSphericalVector_of_pureTensor`, which therefore applies at every tame place outside a
finite set where `H v` contains `K̃_v ∩ H̃_v`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField KTheory Langlands.Global IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)
open Langlands.Covering.GenuineAutomorphic

attribute [local instance] trivialCoefficientAction

universe u

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

/-- The local pairing of the number field cover is skew-symmetric. -/
theorem kpNumberFieldPlacePairing_swap (v : NumberFieldPlace K) (a b : (placeCompletion K v)ˣ) :
    kpNumberFieldPlacePairing hζ v b a = (kpNumberFieldPlacePairing hζ v a b)⁻¹ := by
  rw [kpNumberFieldPlacePairing_apply, kpNumberFieldPlacePairing_apply]
  exact (placeSteinbergSymbol hζ v).swap b a

include hcoeff in
/-- At every place, an element over the scalar-power subgroup commutes with every element of the
covered torus. -/
theorem commute_of_mem_kpLocalPowerCenterPreimage (v : NumberFieldPlace K)
    {z x : ((D₀).localCocycle v).Extension} (hz : z ∈ kpLocalPowerCenterPreimage D₀ c v)
    (hx : x ∈ kpLocalTorusPreimage D₀ v) : Commute z x := by
  obtain ⟨t, ht, hzt⟩ := hz
  obtain ⟨w, hxw⟩ := hx
  have hd (u : Fin r → (placeCompletion K v)ˣ) :
      GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K v) u = diagonalUnits u :=
    Units.ext rfl
  have hpow (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity _ _).mp a.property)
  have hrad := torusScalarPowerSubgroup_le_torusRadical (kpNumberFieldPlacePairing hζ v)
    (kpNumberFieldPlacePairing_swap hζ v) c n hpow ht
  rw [hd] at hzt hxw
  exact (kpNumberFieldLocalDiagonal_commute_iff hζ c hc ρ hJ s hs hcoeff v hzt.symm
    hxw.symm).mpr ((mem_torusRadical_iff _ c t).mp hrad w)

include hcoeff in
/-- A family of local maximal commutative subgroups of the covered tori contains the local
preimages of the scalar-power subgroup. -/
theorem kpLocalPowerCenterPreimage_le_of_isKPLocalMaximalAbelianFamily
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension}
    (hH : IsKPLocalMaximalAbelianFamily D₀ H) (v : NumberFieldPlace K) :
    kpLocalPowerCenterPreimage D₀ c v ≤ H v := by
  let X : Set ((D₀).localCocycle v).Extension :=
    (H v : Set ((D₀).localCocycle v).Extension) ∪ kpLocalPowerCenterPreimage D₀ c v
  have hT : ∀ x ∈ X, x ∈ kpLocalTorusPreimage D₀ v := by
    rintro x (hx | hx)
    · exact hH.1 v hx
    · exact kpLocalPowerCenterPreimage_le_kpLocalTorusPreimage _ c v hx
  have hcomm : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x := by
    intro x hx y hy
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · exact hH.2.1 v x hx y hy
      · exact (commute_of_mem_kpLocalPowerCenterPreimage hζ c hc ρ hJ s hs hcoeff v hy
          (hH.1 v hx)).symm
    · exact commute_of_mem_kpLocalPowerCenterPreimage hζ c hc ρ hJ s hs hcoeff v hx (hT y hy)
  have hle : H v ≤ Subgroup.closure X := fun x hx => Subgroup.subset_closure (Or.inl hx)
  have hT' : Subgroup.closure X ≤ kpLocalTorusPreimage D₀ v := (Subgroup.closure_le _).mpr hT
  have hX : Subgroup.closure X ≤
      Subgroup.centralizer (Subgroup.closure X : Set ((D₀).localCocycle v).Extension) := by
    rw [Subgroup.centralizer_closure]
    exact (Subgroup.closure_le _).mpr fun x hx =>
      Subgroup.mem_centralizer_iff.mpr fun y hy => (hcomm x hx y hy).symm
  have hc' : ∀ x ∈ Subgroup.closure X, ∀ y ∈ Subgroup.closure X, x * y = y * x :=
    fun x hx y hy => (Subgroup.mem_centralizer_iff.mp (hX hx) y hy).symm
  intro z hz
  exact hH.2.2.1 v _ hle hT' hc' (Subgroup.subset_closure (Or.inr hz))

include hcoeff in
/-- **The centralizer condition.** At a tame place, an element of the covered torus commuting with
`K̃_v ∩ H̃_v` is a product of an element of `H v` and an element of `K̃_v ∩ H̃_v`, for every family
`H` of local maximal commutative subgroups of the covered tori. -/
theorem exists_mul_of_commute_of_isKPLocalMaximalAbelianFamily
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension}
    (hH : IsKPLocalMaximalAbelianFamily D₀ H) (v : NumberFieldPlace K)
    (hv : v ∈ kpNumberFieldTamePlaces (K := K) n) :
    ∀ x ∈ kpLocalTorusPreimage D₀ v,
      (∀ y ∈ (D₀).liftedLevel v ⊓ kpLocalTorusPreimage D₀ v, Commute x y) →
      ∃ h ∈ H v, ∃ k ∈ (D₀).liftedLevel v ⊓ kpLocalTorusPreimage D₀ v, x = h * k := by
  rcases v with v | w
  · intro x hx hcomm
    obtain ⟨z, hz, k, hk, rfl⟩ :=
      kpLocalTameTorus_decomposition_of_commutes hζ c hc ρ hJ s hs hcoeff v hv hx hcomm
    exact ⟨z, kpLocalPowerCenterPreimage_le_of_isKPLocalMaximalAbelianFamily hζ c hc ρ hJ s hs
      hcoeff hH (.inl v) hz, k, hk, rfl⟩
  · exact (hv : False).elim

include hcoeff in
/-- **Spherical factors on the number field cover.** For a family `H` of local maximal commutative
subgroups of the covered tori, the factor `F v` of a nonzero induced pure tensor at a tame place
`v ∉ S` with `K̃_v ∩ H̃_v ≤ H v` is the normalized local spherical vector of
`kpLocalSphericalCharacter`. -/
theorem kpNumberField_eq_kpLocalSphericalVector_of_pureTensor
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    (H : ∀ v, Subgroup ((D₀).localCocycle v).Extension)
    (hH : IsKPLocalMaximalAbelianFamily D₀ H)
    (hB : kpAdelicLocalProduct D₀ H ≤ borelPreimage (kpNumberFieldAdelicProjection D₀))
    (ω' : kpAdelicLocalProduct D₀ H →* ℂˣ) (ε : rootsOfUnity n K →* ℂˣ)
    (hε : Function.Injective ε)
    (L : ∀ {a b : ℕ}, a + b = r → (AdelicBlockUnipotent K a b →* (D₀).cocycle.Extension))
    (hL : ∀ {a b : ℕ} (hab : a + b = r),
      IsUnipotentLift (kpNumberFieldAdelicProjection D₀) hab (L hab))
    (f : (D₀).cocycle.Extension → ℂ) (F : ∀ v, ((D₀).localCocycle v).Extension → ℂ)
    (S : Set (NumberFieldPlace K)) (hS : S.Finite)
    (hF : ∀ v ∉ S, ∀ k ∈ (D₀).liftedLevel v, F v k = 1)
    (hf : ∀ x : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x) = ∏ᶠ v, F v (x v))
    (hne : ∃ x₀ : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x₀) ≠ 0)
    (hlaw : ∀ (m : kpAdelicLocalProduct D₀ H) (e : (D₀).cocycle.Extension),
      f (m * e) = (ω' m : ℂ) *
        (borelHalfModulus (kpNumberFieldAdelicProjection D₀) ⟨m, hB m.2⟩ : ℂ) * f e)
    (hU : ∀ {a b : ℕ} (hab : a + b = r) (X : AdelicBlockUnipotent K a b)
      (e : (D₀).cocycle.Extension), f (L hab X * e) = f e)
    (hgen : ∀ (a : rootsOfUnity n K) (e : (D₀).cocycle.Extension),
      f (inl (D₀).cocycle a * e) = (ε a : ℂ) * f e)
    (hlevel : ∀ y ∈ (D₀).liftedLevelAway S, ∀ g, f (g * y) = f g)
    (v : NumberFieldPlace K) (hv : v ∈ kpNumberFieldTamePlaces n) (hvS : v ∉ S)
    (hLH : (D₀).liftedLevel v ⊓ kpLocalTorusPreimage D₀ v ≤ H v) :
    F v = kpLocalSphericalVector D₀ hA v (H v) (kpLocalSphericalCharacter D₀ H hB ω' v) :=
  eq_kpLocalSphericalVector_of_pureTensor D₀ hA H hB ω' ε hε L hL f F S hS hF hf hne hlaw hU
    hgen hlevel v hv hvS (hH.1 v) hLH
    (exists_mul_of_commute_of_isKPLocalMaximalAbelianFamily hζ c hc ρ hJ s hs hcoeff hH v hv)

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
