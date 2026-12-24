import Langlands.Stabilization.Global.HeckeClass
import Langlands.TraceFormula.TwistedDiscrete.LabelOrthogonality
import Langlands.Global.AdelicLocalInclusion

/-! # Spherical eigenvalues at one place of an outside product -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {S : Finset (FinitePlace F)} {p : FinitePlace F}

local notation "A" => AdelicGroupPoints F G
local notation "Ap" => PlaceGroupPoints F G (Sum.inr p)
local notation "ins" => ofPlace F G (Sum.inr p)

theorem atOnePlace_eq_ofPlace (x : Ap) : atOnePlace F G p x = ins x := by
  apply ext_atPlace F G
  intro i
  unfold atOnePlace
  by_cases h : i = Sum.inr p
  · subst i
    rw [atPlace_finiteSetInsertion_of_mem _ _ _ _ (Finset.mem_singleton_self _),
      atPlace_ofPlace_same]
    simp
  · rw [atPlace_finiteSetInsertion_of_not_mem _ _ _ _ (by simpa using h),
      atPlace_ofPlace_of_ne _ _ _ _ h]

theorem ofPlace_mem_away (hp : p ∉ S) (x : Ap) : ins x ∈ awayPoints F G S := by
  constructor
  · apply (InfiniteAdelicGroupPoints.completions F G).injective
    rw [map_one]
    funext w
    rw [InfiniteAdelicGroupPoints.completions_apply, ← atInfinitePlace_eq_atPlace_infinite]
    exact atPlace_ofPlace_of_ne F G (.inr p) (.inl w) (by simp) _
  · intro q hq
    exact atPlace_ofPlace_of_ne _ _ _ _ (by simpa using ne_of_mem_of_not_mem hq hp) _

theorem ofPlace_mem_center (z : Subgroup.center Ap) : ins z.val ∈ Subgroup.center A := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply ext_atPlace F G
  intro i
  rw [map_mul, map_mul]
  by_cases h : i = Sum.inr p
  · subst i
    rw [atPlace_ofPlace_same]
    exact Subgroup.mem_center_iff.mp z.property _
  · rw [atPlace_ofPlace_of_ne _ _ _ _ h, mul_one, one_mul]

namespace HeckeSpectrum

variable (U : HeckeSpectrum F G)
local notation "K₀" => CanonicalSelectedTrace.outside (G := G) U.K S
local notation "Kp" => OpenSubgroup.toSubgroup (U.K p)

theorem ofPlace_mem_outside (hp : p ∉ S) {k : Ap} (hk : k ∈ Kp) : ins k ∈ K₀ := by
  have ha := ofPlace_mem_away hp k
  refine ⟨ha.1, ha.2, fun q _ => ?_⟩
  by_cases h : q = p
  · subst q
    rw [atPlace_ofPlace_same]
    exact hk
  · rw [atPlace_ofPlace_of_ne _ _ _ _ (by simpa using h)]
    exact (U.K q).one_mem

private theorem coset_iff (hp : p ∉ S) (x g : Ap) {a b : A} (ha : a ∈ K₀) (hb : b ∈ K₀) :
    (ins x)⁻¹ * (a * ins g * b) ∈ K₀ ↔
      x⁻¹ * (atPlace F G (.inr p) a * g * atPlace F G (.inr p) b) ∈ Kp := by
  constructor
  · intro h
    have hm := h.2.2 p hp
    rw [map_mul, map_inv, map_mul, map_mul, atPlace_ofPlace_same, atPlace_ofPlace_same] at hm
    exact hm
  · intro h
    have hd := outside_le_awayPoints F G U.K S
    have he := (awayPoints F G S).mul_mem ((awayPoints F G S).inv_mem (ofPlace_mem_away hp x))
      ((awayPoints F G S).mul_mem ((awayPoints F G S).mul_mem (hd ha) (ofPlace_mem_away hp g)) (hd hb))
    refine ⟨he.1, he.2, fun q hq => ?_⟩
    rw [map_mul, map_inv, map_mul, map_mul]
    by_cases hqp : q = p
    · subst q
      rw [atPlace_ofPlace_same, atPlace_ofPlace_same]
      exact h
    · have hn : (Sum.inr q : Place F) ≠ Sum.inr p := by simpa using hqp
      rw [atPlace_ofPlace_of_ne _ _ _ _ hn, atPlace_ofPlace_of_ne _ _ _ _ hn,
        inv_one, one_mul, mul_one]
      exact (U.K q).mul_mem (ha.2.2 q hq) (hb.2.2 q hq)

/-- A local transversal maps to a transversal for the corresponding outside
double coset. The other coordinates stay in the level. -/
theorem transversal_ofPlace (hp : p ∉ S) {g : Ap} {s : Finset Ap}
    (hs : IsDoubleCosetTransversal Kp g s) :
    IsDoubleCosetTransversal K₀ (ins g) (s.image ins) := by
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a, ha, b, hb, rfl⟩ := hs.1 x hx
    exact ⟨_, U.ofPlace_mem_outside hp ha, _, U.ofPlace_mem_outside hp hb,
      by rw [map_mul, map_mul]⟩
  · intro a ha b hb
    obtain ⟨x, ⟨hx, he⟩, hu⟩ := hs.2 _ (ha.2.2 p hp) _ (hb.2.2 p hp)
    refine ⟨ins x, ⟨Finset.mem_image_of_mem _ hx, (U.coset_iff hp x g ha hb).mpr he⟩, ?_⟩
    rintro y ⟨hy, hk⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg ins (hu z ⟨hz, (U.coset_iff hp z g ha hb).mp hk⟩)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (ρ : _root_.Representation ℂ (AdelicGroupPoints F G) H) {V : Submodule ℂ H}
  {c : AdelicGroupPoints F G → ℂ}

/-- Restrict the outside eigenvalue equation using the normalized coefficient
of a nonzero fixed vector. -/
theorem local_spherical (hu : ∀ (g : A) (x : H), ‖ρ g x‖ = ‖x‖)
    (hc : HasSphericalCharacter ρ K₀ (awayPoints F G S) c V)
    {x : H} (hx : x ∈ V) (hne : x ≠ 0) (hf : ∀ k ∈ K₀, ρ k x = x) (hp : p ∉ S) :
    IsSphericalCharacter Kp (fun g => c (atOnePlace F G p g)) := by
  let φ (g : Ap) := ⟪x, ρ (ins g) x⟫_ℂ / ⟪x, x⟫_ℂ
  refine ⟨fun g => exists_isDoubleCosetTransversal Kp ⊤ Kp (U.compact p)
    (U.K p).isOpen (by rw [top_inf_eq]) (Subgroup.mem_top g), φ, ?_, ?_, ?_⟩
  · simp only [φ, map_one, Module.End.one_apply]
    exact div_self (inner_self_ne_zero.mpr hne)
  · intro g k hk l hl
    have hkl := hf _ (U.ofPlace_mem_outside hp hk)
    let B : H →ₗᵢ[ℂ] H := ⟨ρ (ins k), hu _⟩
    have hi := B.inner_map_map x (ρ (ins g) x)
    change ⟪ρ (ins k) x, ρ (ins k) (ρ (ins g) x)⟫_ℂ = _ at hi
    rw [hkl] at hi
    simp only [φ, map_mul, Module.End.mul_apply, hf _ (U.ofPlace_mem_outside hp hl), hi]
  · intro g s hs y
    have h := hc _ (ofPlace_mem_away hp g) _ (U.transversal_ofPlace hp hs) x hx hf
    have hinj : Function.Injective ins := by
      intro a b h
      simpa only [atPlace_ofPlace_same] using congrArg (atPlace F G (.inr p)) h
    rw [Finset.sum_image hinj.injOn] at h
    simp only [φ, map_mul, Module.End.mul_apply, ← Finset.sum_div, ← inner_sum, ← map_sum, h,
      map_smul, inner_smul_right, atOnePlace_eq_ofPlace, mul_div_assoc]

/-- The local converse to `HeckeSpectrum.character` away from the bad places. -/
def SatakeSurjective : Prop :=
  ∀ v ∉ U.bad, ∀ f, IsSphericalCharacter (U.K v).toSubgroup f →
    ∃ a, U.eval v a = f

private theorem central_transversal {J : Type*} [Group J] (K : Subgroup J)
    (z : Subgroup.center J) : IsDoubleCosetTransversal K z.val {z.val} := by
  constructor
  · intro x hx
    exact ⟨1, K.one_mem, 1, K.one_mem, by simpa using Finset.mem_singleton.mp hx⟩
  · intro k hk l hl
    refine ⟨z.val, ⟨Finset.mem_singleton_self _, ?_⟩, fun y hy => Finset.mem_singleton.mp hy.1⟩
    rw [Subgroup.mem_center_iff.mp z.property k, mul_assoc, inv_mul_cancel_left]
    exact K.mul_mem hk hl

/-- The outside eigenvalue of an inserted central element is the scalar of
the adelic central action, with no index factor. -/
theorem central_value (hc : HasSphericalCharacter ρ K₀ (awayPoints F G S) c V)
    {x : H} (hx : x ∈ V) (hne : x ≠ 0) (hf : ∀ k ∈ K₀, ρ k x = x)
    (hp : p ∉ S) (z : Subgroup.center Ap) {r : ℂ} (hr : ρ (ins z.val) x = r • x) :
    r = c (atOnePlace F G p z.val) := by
  rw [atOnePlace_eq_ofPlace]
  have he := hc _ (ofPlace_mem_away hp z.val) _
    (central_transversal K₀ ⟨_, ofPlace_mem_center z⟩) x hx hf
  rw [Finset.sum_singleton] at he
  exact smul_left_injective ℂ hne (hr.symm.trans he)

/-- Realize the local values by one compatible family, using a continuous
central character on the given vector. -/
theorem exists_compatible_family (hs : U.SatakeSurjective) (hg : U.bad ⊆ S)
    (hu : ∀ (g : A) (x : H), ‖ρ g x‖ = ‖x‖)
    (hc : HasSphericalCharacter ρ K₀ (awayPoints F G S) c V)
    {x : H} (hx : x ∈ V) (hne : x ≠ 0) (hf : ∀ k ∈ K₀, ρ k x = x)
    (D : HeckeData F G) (ζ : Subgroup.center A →ₜ* ℂˣ)
    (hrat : ∀ z : Subgroup.center A, z.val ∈ rationalSubgroup F G → ζ z = 1)
    (hext : ∀ z : D.X, ζ ⟨z.val, D.central z.property⟩ = D.χ z)
    (hact : ∀ z : Subgroup.center A, ρ z.val x = (ζ z : ℂ) • x) :
    ∃ d : U.CAAt D S, ∀ v (hv : v ∉ S) g,
      c (atOnePlace F G v g) = U.eval v (d.val.value v hv) g := by
  have loc := fun v (hv : v ∉ S) =>
    hs v (fun h => hv (hg h)) _ (U.local_spherical ρ hu hc hx hne hf hv)
  choose a ha using loc
  let d : U.Family S := ⟨hg, a⟩
  have eq (v) (hv : v ∉ S) (g) :
      c (atOnePlace F G v g) = U.eval v (d.value v hv) g :=
    (congrFun (ha v hv) g).symm
  refine ⟨⟨d, ζ, hrat, hext, Filter.Eventually.of_forall ?_⟩, eq⟩
  intro v hv z
  let w : Subgroup.center A := ⟨_, ofPlace_mem_center z⟩
  exact ⟨w, (atOnePlace_eq_ofPlace z.val).symm,
    (U.central_value ρ hc hx hne hf hv z (hact w)).trans (eq v hv z.val)⟩

end HeckeSpectrum
end Langlands.Stabilization.Global
