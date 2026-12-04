import Langlands.Covering.BrylinskiDeligne.SL2SteinbergLift
import Langlands.KTheory.MilnorK2Laws
import Langlands.Covering.KazhdanPatterson.PushoutComparison

/-! # Kubota's cocycle on `SL(2, F)`

For any field `F`, commutative group `A` and Steinberg symbol `s : SteinbergSymbol F A`
(bimultiplicative, with `s(a, 1 - a) = 1`), Kubota's factor set on `SL(2, F)` is

`a(σ, τ) = s(x(σ), x(τ)) · s(-x(σ)⁻¹ x(τ), x(στ))`,

where `x(σ)` is the lower left entry of `σ` when it is nonzero and the lower right entry
otherwise (`sl2BruhatUnit`). This is formula (2) of T. Kubota, *Topological covering of SL(2)
over a local field* (1967), printed p. 114, where `F` is a local field and `s` is the Hilbert
symbol of degree `m`. The topology of the cover and its non-triviality are not treated here.

* `kubotaSteinbergCocycle s`: the Steinberg cocycle `(a, b) ↦ s(a, b)⁻¹`, which satisfies
  Matsumoto's relations (S1)–(S3).
* `kubotaFactor s` and `kubotaFactor_eq_sl2Factor`: Kubota's factor set is Matsumoto's factor
  `c.sl2Factor` (Matsumoto 1969, Corollary 5.12(a)) of the cocycle
  `c = kubotaSteinbergCocycle s`; hence `kubotaFactor_cocycle`, Kubota's factor set relation (3).
* `kubotaCocycle s`, `KubotaCover s` and `kubotaGroupExtension s`: the normalized central
  two-cocycle and the central extension of `SL(2, F)` by `A` that it defines.
* `kubotaSteinbergLift s`: the homomorphism from the Steinberg group of `SL₂` lying over the
  matrix projection; it sends the torus defect `h(a) h(b) h(ab)⁻¹` at the upper root to
  `s(a, b)⁻¹` (`kubotaSteinbergLift_torusDefect`).
* `kubotaCoverMap`: the homomorphism of Kubota covers induced by a homomorphism `f : A →* B` of
  coefficient groups for symbols with `t = f ∘ s`. It is onto when `f` is
  (`kubotaCoverMap_surjective`) and its kernel is the image of `ker f`
  (`ker_kubotaCoverMap`), so for onto `f` the cover for `t` is the quotient of the cover for `s`
  by the image of `ker f`, that is, its push-out along `f`. `kubotaMilnorMap s` is the case of
  the Milnor symbol and `f = MilnorK2.lift s`.
-/

noncomputable section

universe u v w

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.KTheory Langlands.KazhdanPatterson
open Langlands.NormalizedTwoCocycle.Extension
open scoped MatrixGroups

attribute [local instance] Langlands.trivialCoefficientAction

set_option autoImplicit false

variable {F : Type u} [Field F] {A : Type v} [CommGroup A] {B : Type w} [CommGroup B]

local notation "χ" => sl2BruhatUnit

private theorem symbol_one_left (s : SteinbergSymbol F A) (b : Fˣ) : s 1 b = 1 := by
  have h := s.map_mul_left 1 1 b
  rw [one_mul] at h
  exact (mul_left_cancel (a := s 1 b) (by rw [mul_one]; exact h)).symm

private theorem symbol_one_right (s : SteinbergSymbol F A) (a : Fˣ) : s a 1 = 1 := by
  have h := s.map_mul_right a 1 1
  rw [one_mul] at h
  exact (mul_left_cancel (a := s a 1) (by rw [mul_one]; exact h)).symm

private theorem symbol_inv_left (s : SteinbergSymbol F A) (a b : Fˣ) : s a⁻¹ b = (s a b)⁻¹ := by
  have h := s.map_mul_left a⁻¹ a b
  rw [inv_mul_cancel, symbol_one_left] at h
  exact eq_inv_of_mul_eq_one_left h.symm

private theorem symbol_inv_right (s : SteinbergSymbol F A) (a b : Fˣ) : s a b⁻¹ = (s a b)⁻¹ := by
  have h := s.map_mul_right a b⁻¹ b
  rw [inv_mul_cancel, symbol_one_right] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- The Steinberg cocycle `(a, b) ↦ s(a, b)⁻¹` of a Steinberg symbol `s`. Matsumoto's relations
(S1)–(S3), namely the cocycle identity, `c(1, 1) = 1` with `c(a, b) = c(a⁻¹, b⁻¹)`, and
`c(a, b) = c(a, (1 - a) b)` for `a ≠ 1`, hold because `s` is bimultiplicative and
`s(a, 1 - a) = 1` (Matsumoto 1969, Lemma 5.6). -/
def kubotaSteinbergCocycle (s : SteinbergSymbol F A) : SteinbergCocycle F A where
  toFun a b := (s a b)⁻¹
  cocycle a b d := by
    show (s a b)⁻¹ * (s (a * b) d)⁻¹ = (s a (b * d))⁻¹ * (s b d)⁻¹
    rw [s.map_mul_left, s.map_mul_right]
    simp only [mul_inv]
    ac_rfl
  one_one := by
    show (s 1 1)⁻¹ = 1
    rw [symbol_one_left, inv_one]
  inv_inv a b := by
    show (s a b)⁻¹ = (s a⁻¹ b⁻¹)⁻¹
    rw [symbol_inv_left, symbol_inv_right, inv_inv]
  one_sub_mul a b ha := by
    show (s a b)⁻¹ = (s a (oneSubUnit a ha * b))⁻¹
    have h1 : s a (oneSubUnit a ha) = 1 :=
      s.steinberg a (oneSubUnit a ha) (by show (a : F) + (1 - (a : F)) = 1; ring)
    rw [s.map_mul_right, h1, one_mul]

@[simp] theorem kubotaSteinbergCocycle_apply (s : SteinbergSymbol F A) (a b : Fˣ) :
    kubotaSteinbergCocycle s a b = (s a b)⁻¹ :=
  rfl

/-- Kubota's factor set `a(σ, τ) = s(x(σ), x(τ)) s(-x(σ)⁻¹ x(τ), x(στ))` on `SL(2, F)`, with
`x = sl2BruhatUnit` (Kubota 1967, formula (2)). -/
def kubotaFactor (s : SteinbergSymbol F A) (g h : SL(2, F)) : A :=
  s (χ g) (χ h) * s (-((χ g)⁻¹ * χ h)) (χ (g * h))

theorem kubotaFactor_apply (s : SteinbergSymbol F A) (g h : SL(2, F)) :
    kubotaFactor s g h = s (χ g) (χ h) * s (-((χ g)⁻¹ * χ h)) (χ (g * h)) :=
  rfl

/-- Kubota's factor set for `s` is Matsumoto's factor of the Steinberg cocycle `s⁻¹`. -/
theorem kubotaFactor_eq_sl2Factor (s : SteinbergSymbol F A) (g h : SL(2, F)) :
    kubotaFactor s g h = (kubotaSteinbergCocycle s).sl2Factor g h := by
  rw [SteinbergCocycle.sl2Factor_apply, kubotaSteinbergCocycle_apply,
    kubotaSteinbergCocycle_apply, inv_inv, ← SteinbergSymbol.swap]
  rfl

/-- Kubota's factor set relation `a(σ, τ) a(στ, ρ) = a(σ, τρ) a(τ, ρ)` (Kubota 1967, (3)). -/
theorem kubotaFactor_cocycle (s : SteinbergSymbol F A) (g h k : SL(2, F)) :
    kubotaFactor s g h * kubotaFactor s (g * h) k =
      kubotaFactor s g (h * k) * kubotaFactor s h k := by
  simp only [kubotaFactor_eq_sl2Factor]
  exact (kubotaSteinbergCocycle s).sl2Factor_cocycle g h k

@[simp] theorem kubotaFactor_one_one (s : SteinbergSymbol F A) :
    kubotaFactor s 1 1 = 1 := by
  rw [kubotaFactor_eq_sl2Factor, SteinbergCocycle.sl2Factor_one_one]

/-- Kubota's factor set as a normalized central two-cocycle on `SL(2, F)`. -/
def kubotaCocycle (s : SteinbergSymbol F A) : CentralTwoCocycle (SL(2, F)) A :=
  (kubotaSteinbergCocycle s).sl2CentralTwoCocycle

@[simp] theorem kubotaCocycle_apply (s : SteinbergSymbol F A) (g h : SL(2, F)) :
    kubotaCocycle s (g, h) = kubotaFactor s g h :=
  (kubotaFactor_eq_sl2Factor s g h).symm

/-- Kubota's cover: the central extension of `SL(2, F)` by `A` defined by Kubota's factor set,
with underlying set `A × SL(2, F)`. -/
abbrev KubotaCover (s : SteinbergSymbol F A) : Type _ :=
  (kubotaCocycle s).Extension

/-- Kubota's cover as a group extension of `SL(2, F)` by `A`. -/
def kubotaGroupExtension (s : SteinbergSymbol F A) :
    GroupExtension A (KubotaCover s) (SL(2, F)) :=
  (kubotaCocycle s).groupExtension

/-- The coefficient group `A` lies in the centre of Kubota's cover. -/
theorem kubotaCover_inl_mem_center (s : SteinbergSymbol F A) (a : A) :
    inl (kubotaCocycle s) a ∈ Subgroup.center (KubotaCover s) :=
  CentralTwoCocycle.inl_mem_center (kubotaCocycle s) a

/-- The Steinberg group of `SL₂` maps to Kubota's cover, each root generator going to the
section at its transvection. -/
def kubotaSteinbergLift (s : SteinbergSymbol F A) : TypeASteinbergGroup 1 F →* KubotaCover s :=
  (kubotaSteinbergCocycle s).sl2SteinbergLift

@[simp] theorem kubotaSteinbergLift_rootGenerator (s : SteinbergSymbol F A) (α : TypeARoot 2)
    (t : F) :
    kubotaSteinbergLift s (SteinbergGroup.rootGenerator (typeASteinbergData 1) α t) =
      sectionMap (kubotaCocycle s) (typeARootPoint α t) :=
  (kubotaSteinbergCocycle s).sl2SteinbergLift_rootGenerator α t

theorem projection_comp_kubotaSteinbergLift (s : SteinbergSymbol F A) :
    (projection (kubotaCocycle s)).comp (kubotaSteinbergLift s) =
      typeASteinbergProjection 1 F :=
  (kubotaSteinbergCocycle s).projection_comp_sl2SteinbergLift

/-- The torus defect `h(a) h(b) h(ab)⁻¹` at the upper root goes to `s(a, b)⁻¹`. -/
theorem kubotaSteinbergLift_torusDefect (s : SteinbergSymbol F A) (a b : Fˣ) :
    kubotaSteinbergLift s
        (SteinbergGroup.torusDefect (typeASteinbergData 1) (TypeARoot.simple (m := 1) 0) a b) =
      inl (kubotaCocycle s) (s a b)⁻¹ :=
  (kubotaSteinbergCocycle s).sl2SteinbergLift_torusDefect a b

section CoverMap

variable (s : SteinbergSymbol F A) (f : A →* B) (t : SteinbergSymbol F B)
  (hst : ∀ a b : Fˣ, t a b = f (s a b))

include hst in
/-- Kubota's factor set for `t = f ∘ s` is the image under `f` of Kubota's factor set for `s`. -/
theorem kubotaFactor_map (g h : SL(2, F)) : kubotaFactor t g h = f (kubotaFactor s g h) := by
  rw [kubotaFactor_apply, kubotaFactor_apply, hst, hst, map_mul]

/-- The homomorphism of Kubota covers `(a, g) ↦ (f a, g)` for symbols with `t = f ∘ s`. -/
def kubotaCoverMap : KubotaCover s →* KubotaCover t where
  toFun x := ⟨f x.left, x.right⟩
  map_one' := by
    apply NormalizedTwoCocycle.Extension.ext
    · exact map_one f
    · rfl
  map_mul' x y := by
    have htriv (g : SL(2, F)) (d : A) : g • d = d := rfl
    have htriv' (g : SL(2, F)) (d : B) : g • d = d := rfl
    apply NormalizedTwoCocycle.Extension.ext
    · simp only [mul_left, htriv, htriv', kubotaCocycle_apply, map_mul,
        kubotaFactor_map s f t hst]
    · rfl

@[simp] theorem kubotaCoverMap_left (x : KubotaCover s) :
    (kubotaCoverMap s f t hst x).left = f x.left :=
  rfl

@[simp] theorem kubotaCoverMap_right (x : KubotaCover s) :
    (kubotaCoverMap s f t hst x).right = x.right :=
  rfl

@[simp] theorem kubotaCoverMap_inl (a : A) :
    kubotaCoverMap s f t hst (inl (kubotaCocycle s) a) = inl (kubotaCocycle t) (f a) :=
  rfl

@[simp] theorem kubotaCoverMap_sectionMap (g : SL(2, F)) :
    kubotaCoverMap s f t hst (sectionMap (kubotaCocycle s) g) =
      sectionMap (kubotaCocycle t) g := by
  apply NormalizedTwoCocycle.Extension.ext
  · exact map_one f
  · rfl

theorem projection_kubotaCoverMap (x : KubotaCover s) :
    projection (kubotaCocycle t) (kubotaCoverMap s f t hst x) =
      projection (kubotaCocycle s) x :=
  rfl

/-- The map of covers commutes with the lifts of the Steinberg group. -/
theorem kubotaCoverMap_comp_kubotaSteinbergLift :
    (kubotaCoverMap s f t hst).comp (kubotaSteinbergLift s) = kubotaSteinbergLift t := by
  apply SteinbergGroup.hom_ext
  intro α c
  rw [MonoidHom.comp_apply, kubotaSteinbergLift_rootGenerator, kubotaSteinbergLift_rootGenerator,
    kubotaCoverMap_sectionMap]

/-- The map of covers is onto when `f` is onto. -/
theorem kubotaCoverMap_surjective (hf : Function.Surjective f) :
    Function.Surjective (kubotaCoverMap s f t hst) := by
  intro y
  obtain ⟨a, ha⟩ := hf y.left
  exact ⟨⟨a, y.right⟩, NormalizedTwoCocycle.Extension.ext ha rfl⟩

/-- The kernel of the map of covers is the image of `ker f` under the inclusion of the
coefficients. -/
theorem ker_kubotaCoverMap :
    (kubotaCoverMap s f t hst).ker = f.ker.map (inl (kubotaCocycle s)) := by
  ext x
  constructor
  · intro hx
    have hx' : kubotaCoverMap s f t hst x = 1 := hx
    have hl : f x.left = 1 := congrArg NormalizedTwoCocycle.Extension.left hx'
    have hr : x.right = 1 := congrArg NormalizedTwoCocycle.Extension.right hx'
    exact ⟨x.left, hl, NormalizedTwoCocycle.Extension.ext rfl hr.symm⟩
  · rintro ⟨a, ha, rfl⟩
    change kubotaCoverMap s f t hst (inl (kubotaCocycle s) a) = 1
    rw [kubotaCoverMap_inl]
    have ha' : f a = 1 := ha
    rw [ha', map_one]

end CoverMap

/-- The homomorphism from Kubota's cover for the Milnor symbol to Kubota's cover for a Steinberg
symbol `s`, given by `MilnorK2.lift s` on the coefficients. -/
def kubotaMilnorMap (s : SteinbergSymbol F A) : KubotaCover (MilnorK2.symbol F) →* KubotaCover s :=
  kubotaCoverMap (MilnorK2.symbol F) (MilnorK2.lift s) s
    (fun a b => (MilnorK2.lift_symbol s a b).symm)

theorem kubotaMilnorMap_inl (s : SteinbergSymbol F A) (k : MilnorK2 F) :
    kubotaMilnorMap s (inl (kubotaCocycle (MilnorK2.symbol F)) k) =
      inl (kubotaCocycle s) (MilnorK2.lift s k) :=
  rfl

theorem projection_kubotaMilnorMap (s : SteinbergSymbol F A)
    (x : KubotaCover (MilnorK2.symbol F)) :
    projection (kubotaCocycle s) (kubotaMilnorMap s x) =
      projection (kubotaCocycle (MilnorK2.symbol F)) x :=
  rfl

end Langlands.Covering.BrylinskiDeligne
