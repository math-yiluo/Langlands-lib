import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.TorusCover
import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.CommutingActions

/-!
# Matsumoto's set and its left and right operators

Given a central extension `H` of the torus with Weyl operators (`TorusCover`), this file
builds a version of the set of Matsumoto's construction (§6, printed p. 40). Matsumoto uses
pairs `[g, ñ]` with `g` in the Chevalley group and `ñ` in an extension `Ñ` of the torus
normalizer `N` lying over the `N`-component of `g`. Here `ñ` is replaced by coordinates
`(t, σ)` with `t ∈ H` and `σ` a Weyl element: `S` is the set of pairs `(g, (t, σ))` such that the
`N`-component of `g` in the Bruhat decomposition `G = U N U` is `π(t, σ) = t̄ n(σ)` (Tits's
section `n(σ)`). The coefficient group `A` acts on `S` through `H`, freely and transitively on
the fibres of `S → G`.

For a simple root `α` this file defines

* the left operators `λ(u)` (`u ∈ U`) and `λ_α`, covering left multiplication by `u` and `n_α`;
* the right operators `ρ(u)` and `ρ_α`, covering right multiplication by `u` and `n_α`.

Here `n_α = D.wn α = x_α(1) x_{-α}(-1) x_α(1)` is Matsumoto's `w_α(1)`. Matsumoto's conventions
differ: his `λ_α` covers left multiplication by `w_α(-1)` (printed p. 40), and his right
operators are the conjugates `ρ = ι λ ι` of the left ones by the inversion
`ι[g, ñ] = [g⁻¹, ñ⁻¹]` (printed pp. 43–44), so that his `ρ(u)` covers `g ↦ g u⁻¹` and his
`ρ_α` covers `g ↦ g w_α(1)`. The operators of this file are defined directly, the right ones
by the same Bruhat dichotomy as the left ones.

The operator `λ_α` acts on the `X`-coordinate `(t, σ)` by left multiplication of `t` with
`h̃_α(s)` when left multiplication by `n_α` multiplies the `N`-component by `h_α(s)` (the torus
case), and otherwise by the Weyl move `lamX`: `(t, σ) ↦ (θ_α t, s_α σ)` if `σ⁻¹ α > 0`, and
`(t, σ) ↦ (θ_α(t) h̃_α(-1), s_α σ)` if `σ⁻¹ α < 0`. The operator `ρ_α` multiplies `t` on the
right by `θ_σ(h̃_α(s))` in the torus case and otherwise acts by the Weyl move `rhoX`:
`(t, σ) ↦ (t, σ s_α)` if `σ α > 0`, and `(t, σ) ↦ (t θ_{σ s_α}(h̃_α(-1)), σ s_α)` if `σ α < 0`. All four operators commute with the action of `A` and are permutations of `S`.
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme.SplitExistence Langlands.Group RootPairing

universe u v w

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  (D : ChevalleyData P b) {K : Type u} [Field K] {A : Type v} [CommGroup A] [Finite J]
  [P.IsReduced] (T : TorusCover.{u, v, w} b K A)

omit [Finite J] [P.IsReduced] in
theorem reflectChar_eq (i : J) (χ : Multiplicative X →* Kˣ) :
    ChevalleyData.reflectChar (P := P) i χ =
      ChevalleyData.corootChar (P := P) i (rootValue P i χ)⁻¹ * χ := by
  apply MonoidHom.ext
  intro x
  change χ (Multiplicative.ofAdd (P.reflection i (Multiplicative.toAdd x))) = _
  rw [reflection_apply, ofAdd_sub, ofAdd_zsmul, map_div, map_zpow]
  simp only [MonoidHom.mul_apply, ChevalleyData.corootChar, MonoidHom.coe_mk, OneHom.coe_mk,
    rootValue, ofAdd_toAdd, inv_zpow', div_eq_mul_inv, zpow_neg]
  rw [mul_comm]
  rfl

namespace TorusCover

variable {T}

theorem torusHom_proj_refl_mul_wn (i : b.support) (z : T.H) :
    D.torusHom (T.proj (T.refl i z)) * D.wn i = D.wn i * D.torusHom (T.proj z) := by
  rw [ChevalleyData.wn_mul_torusHom, reflectChar_eq, T.proj_refl]

theorem torusHom_proj_list_mul_nword (l : List b.support) (z : T.H) :
    D.torusHom (T.proj (((l.map T.refl).prod : MulAut T.H) z)) * nword D K l =
      nword D K l * D.torusHom (T.proj z) := by
  induction l generalizing z with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, MulAut.mul_apply, nword_cons, ← mul_assoc,
      torusHom_proj_refl_mul_wn, mul_assoc, ih, mul_assoc]

/-- `θ_σ` lifts conjugation by Tits's section `n(σ)`. -/
theorem torusHom_proj_theta_mul_nsec (σ : weylPerms b) (z : T.H) :
    D.torusHom (T.proj (T.theta σ z)) * nsec D K σ = nsec D K σ * D.torusHom (T.proj z) :=
  torusHom_proj_list_mul_nword D _ z

end TorusCover

/-- The projection `π(t, σ) = t̄ n(σ)` to `N`. -/
def piX (x : T.H × weylPerms b) : GL (Fin D.n) K := D.torusHom (T.proj x.1) * nsec D K x.2

open Classical in
/-- The lift of left multiplication by `n_α` to `H × W`. -/
def lamX (i : b.support) (x : T.H × weylPerms b) : T.H × weylPerms b :=
  if b.IsPos ((x.2 : Equiv.Perm J)⁻¹ i) then (T.refl i x.1, wsimple b i * x.2)
  else (T.refl i x.1 * T.tl i, wsimple b i * x.2)

open Classical in
/-- The lift of right multiplication by `n_α` to `H × W`. -/
def rhoX (i : b.support) (x : T.H × weylPerms b) : T.H × weylPerms b :=
  if b.IsPos ((x.2 : Equiv.Perm J) i) then (x.1, x.2 * wsimple b i)
  else (x.1 * T.theta (x.2 * wsimple b i) (T.tl i), x.2 * wsimple b i)

section Lifts

variable (hspan : P.corootSpan ℤ = ⊤)
include hspan

theorem piX_lamX (i : b.support) (x : T.H × weylPerms b) :
    piX D T (lamX T i x) = D.wn i * piX D T x := by
  have := ChevalleyData.isTorsionFree_weight P
  obtain ⟨t, σ⟩ := x
  unfold lamX piX
  split_ifs with h
  · simp only
    rw [nsec_simple_mul D K hspan σ i h, ← mul_assoc,
      TorusCover.torusHom_proj_refl_mul_wn, mul_assoc]
  · simp only
    have h' : b.IsPos (((wsimple b i * σ : weylPerms b) : Equiv.Perm J)⁻¹ i) := by
      have e : ((wsimple b i * σ : weylPerms b) : Equiv.Perm J)⁻¹ (i : J) =
          ((σ⁻¹ : weylPerms b) : Equiv.Perm J) (P.reflectionPerm i i) := by
        simp [wsimple, simplePerm, Equiv.Perm.mul_apply, reflectionPerm_inv]
      rw [e, weylPerm_opp, isPos_reflectionPerm_self_iff]
      simpa using h
    have hσ : wsimple b i * (wsimple b i * σ) = σ := by
      rw [← mul_assoc, wsimple_mul_self, one_mul]
    conv_rhs => rw [← hσ, nsec_simple_mul D K hspan _ i h']
    rw [TorusCover.tl, map_mul, T.proj_lift, map_mul, ← ChevalleyData.wn_mul_self,
      ← mul_assoc (D.wn i), ← TorusCover.torusHom_proj_refl_mul_wn]
    group

theorem piX_rhoX (i : b.support) (x : T.H × weylPerms b) :
    piX D T (rhoX T i x) = piX D T x * D.wn i := by
  have := ChevalleyData.isTorsionFree_weight P
  obtain ⟨t, σ⟩ := x
  unfold rhoX piX
  split_ifs with h
  · simp only
    rw [nsec_mul_simple D K hspan σ i h, mul_assoc]
  · simp only
    have h' : b.IsPos (((σ * wsimple b i : weylPerms b) : Equiv.Perm J) i) := by
      have e : ((σ * wsimple b i : weylPerms b) : Equiv.Perm J) (i : J) =
          (σ : Equiv.Perm J) (P.reflectionPerm i i) := by
        simp [wsimple, simplePerm, Equiv.Perm.mul_apply]
      rw [e, weylPerm_opp, isPos_reflectionPerm_self_iff]
      exact h
    have hσ : σ * wsimple b i * wsimple b i = σ := by
      rw [mul_assoc, wsimple_mul_self, mul_one]
    conv_rhs => rw [← hσ, nsec_mul_simple D K hspan _ i h']
    rw [map_mul, map_mul, mul_assoc, TorusCover.torusHom_proj_theta_mul_nsec, TorusCover.tl,
      T.proj_lift, mul_assoc, mul_assoc, ChevalleyData.wn_mul_self]

end Lifts

theorem piX_mem_weylSub (x : T.H × weylPerms b) : piX D T x ∈ D.weylSub K :=
  (D.weylSub K).mul_mem (D.torusSub_le_weylSub (ChevalleyData.torusHom_mem_torusSub _))
    (nsec_mem D K x.2)

theorem weylPart_piX (x : T.H × weylPerms b) : weylPart D K (piX D T x) = x.2 := by
  rw [piX, weylPart_mul D K (D.torusSub_le_weylSub (ChevalleyData.torusHom_mem_torusSub _))
    (nsec_mem D K x.2), weylPart_torusHom, one_mul, weylPart_nsec]

theorem piX_incl_mul (a : A) (x : T.H × weylPerms b) :
    piX D T (T.incl a * x.1, x.2) = piX D T x := by
  simp only [piX, map_mul, T.proj_incl, map_one, one_mul]

theorem piX_lift_mul (i : b.support) (s : Kˣ) (x : T.H × weylPerms b) :
    piX D T (T.lift i s * x.1, x.2) =
      D.torusHom (ChevalleyData.corootChar (P := P) (i : J) s) * piX D T x := by
  simp only [piX, map_mul, T.proj_lift, mul_assoc]

theorem piX_mul_theta_lift (i : b.support) (s : Kˣ) (x : T.H × weylPerms b) :
    piX D T (x.1 * T.theta x.2 (T.lift i s), x.2) =
      piX D T x * D.torusHom (ChevalleyData.corootChar (P := P) (i : J) s) := by
  simp only [piX, map_mul]
  rw [mul_assoc, TorusCover.torusHom_proj_theta_mul_nsec, T.proj_lift, mul_assoc]

theorem exists_incl_of_piX_eq {x y : T.H × weylPerms b} (h : piX D T x = piX D T y) :
    x.2 = y.2 ∧ ∃ a : A, T.incl a * x.1 = y.1 := by
  have h2 : x.2 = y.2 := by rw [← weylPart_piX D T x, h, weylPart_piX]
  refine ⟨h2, ?_⟩
  have h1 : T.proj x.1 = T.proj y.1 := by
    apply ChevalleyData.torusHom_injective D
    unfold piX at h
    rw [h2] at h
    exact mul_right_cancel h
  obtain ⟨a, ha⟩ := (T.proj_eq_one_iff (y.1 * x.1⁻¹)).1 (by rw [map_mul, map_inv, h1, mul_inv_cancel])
  exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩

theorem exists_piX_eq {n : GL (Fin D.n) K} (hn : n ∈ D.weylSub K) :
    ∃ x : T.H × weylPerms b, piX D T x = n := by
  obtain ⟨χ, hχ⟩ := mul_nsec_inv_mem_torusSub D K hn
  obtain ⟨t, rfl⟩ := T.proj_surjective χ
  exact ⟨(t, weylPart D K n), by rw [piX, hχ, inv_mul_cancel_right]⟩

/-- The set of the construction: points of the Chevalley group together with coordinates
`(t, σ)` lifting their `N`-component. -/
abbrev Sset : Type _ :=
  {q : GL (Fin D.n) K × (T.H × weylPerms b) // q.1 ∈ D.chevSub K ∧ bruhatN D K q.1 = piX D T q.2}

namespace Sset

variable {D T}

/-- The projection of Matsumoto's set to the Chevalley group. -/
def base (q : Sset D T) : GL (Fin D.n) K := q.1.1

instance : SMul A (Sset D T) :=
  ⟨fun a q => ⟨(q.1.1, (T.incl a * q.1.2.1, q.1.2.2)), q.2.1, by
    rw [q.2.2]; exact (piX_incl_mul D T a q.1.2).symm⟩⟩

theorem smul_val (a : A) (q : Sset D T) :
    (a • q).1 = (q.1.1, (T.incl a * q.1.2.1, q.1.2.2)) := rfl

instance : MulAction A (Sset D T) where
  one_smul q := Subtype.ext (by rw [smul_val, map_one, one_mul])
  mul_smul a a' q := Subtype.ext (by simp only [smul_val, map_mul, mul_assoc])

theorem base_smul (a : A) (q : Sset D T) : base (a • q) = base q := rfl

theorem fibreData : FibreData (A := A) (base (D := D) (T := T)) where
  map_smul a q := rfl
  exists_smul q q' h := by
    have h' : piX D T q.1.2 = piX D T q'.1.2 := by
      rw [← q.2.2, ← q'.2.2]; exact congrArg (bruhatN D K) h
    obtain ⟨h2, a, ha⟩ := exists_incl_of_piX_eq D T h'
    refine ⟨a, Subtype.ext ?_⟩
    rw [smul_val]
    exact Prod.ext h (Prod.ext ha h2)
  eq_one_of_smul_eq a q h := by
    have := congrArg (fun q : Sset D T => q.1.2.1) h
    simp only [smul_val] at this
    exact T.incl_injective (by rw [map_one]; exact mul_eq_right.mp this)

theorem exists_base_eq {g : GL (Fin D.n) K} (hg : g ∈ D.chevSub K) :
    ∃ q : Sset D T, base q = g := by
  obtain ⟨x, hx⟩ := exists_piX_eq D T (bruhatN_mem D K hg)
  exact ⟨⟨(g, x), hg, hx.symm⟩, rfl⟩

/-- A map of Matsumoto's set commuting with `A` and covering a bijection of the Chevalley
group is bijective. -/
theorem bijective_of_cover (F : Sset D T → Sset D T) (φ : GL (Fin D.n) K ≃ GL (Fin D.n) K)
    (hφ : ∀ g, g ∈ D.chevSub K → φ.symm g ∈ D.chevSub K)
    (hF : ∀ q, base (F q) = φ (base q)) (hA : ∀ (a : A) q, F (a • q) = a • F q) :
    Function.Bijective F := by
  constructor
  · intro q q' h
    have hb : base q = base q' := φ.injective (by rw [← hF, ← hF, h])
    obtain ⟨a, rfl⟩ := fibreData.exists_smul q q' hb
    rw [hA] at h
    have := fibreData.eq_one_of_smul_eq a (F q) h.symm
    rw [this, one_smul]
  · intro q'
    obtain ⟨q₀, hq₀⟩ := exists_base_eq (T := T) (hφ _ q'.2.1)
    have hb : base (F q₀) = base q' := by rw [hF, hq₀, Equiv.apply_symm_apply]; rfl
    obtain ⟨a, ha⟩ := fibreData.exists_smul (F q₀) q' hb
    exact ⟨a • q₀, by rw [hA, ha]⟩

end Sset

/-! ### The operators -/

namespace Sset

variable {D T}

theorem wn_mul_mem (i : b.support) (q : Sset D T) : D.wn i * q.1.1 ∈ D.chevSub K :=
  (D.chevSub K).mul_mem (D.weylSub_le_chevSub (ChevalleyData.wn_mem_weylSub i)) q.2.1

theorem mul_wn_mem (i : b.support) (q : Sset D T) : q.1.1 * D.wn i ∈ D.chevSub K :=
  (D.chevSub K).mul_mem q.2.1 (D.weylSub_le_chevSub (ChevalleyData.wn_mem_weylSub i))

variable (T) in
/-- Left multiplication by an element of `U`. -/
def lamUFun {u : GL (Fin D.n) K} (hu : u ∈ D.posSub K) (q : Sset D T) : Sset D T :=
  ⟨(u * q.1.1, q.1.2), (D.chevSub K).mul_mem (posSub_le_chevSub D K hu) q.2.1, by
    rw [bruhatN_pos_mul D K hu q.2.1, q.2.2]⟩

variable (T) in
/-- Right multiplication by an element of `U` (Matsumoto's `ρ(u)` covers right multiplication
by `u⁻¹`). -/
def rhoUFun {u : GL (Fin D.n) K} (hu : u ∈ D.posSub K) (q : Sset D T) : Sset D T :=
  ⟨(q.1.1 * u, q.1.2), (D.chevSub K).mul_mem q.2.1 (posSub_le_chevSub D K hu), by
    rw [bruhatN_mul_pos D K hu q.2.1, q.2.2]⟩

variable (hspan : P.corootSpan ℤ = ⊤)

open Classical in
variable (T) in
/-- The left Weyl operator `λ_α`, covering left multiplication by `n_α = w_α(1)`. (Matsumoto's
`λ_α` covers left multiplication by `w_α(-1)`.) -/
def lamWFun (i : b.support) (q : Sset D T) : Sset D T :=
  if h : ∃ s : Kˣ, bruhatN D K (D.wn i * q.1.1) =
      D.torusHom (ChevalleyData.corootChar (P := P) (i : J) s) * bruhatN D K q.1.1 then
    ⟨(D.wn i * q.1.1, (T.lift i h.choose * q.1.2.1, q.1.2.2)), wn_mul_mem i q, by
      have hc := h.choose_spec
      generalize h.choose = s at hc ⊢
      change bruhatN D K (D.wn i * q.1.1) = piX D T (T.lift i s * q.1.2.1, q.1.2.2)
      rw [hc, q.2.2, piX_lift_mul]⟩
  else
    ⟨(D.wn i * q.1.1, lamX T i q.1.2), wn_mul_mem i q, by
      rw [piX_lamX D T hspan, ← q.2.2]
      exact (bruhatN_wn_mul_cases D K i q.2.1).resolve_right h⟩

open Classical in
variable (T) in
/-- The right Weyl operator `ρ_α`, covering right multiplication by `n_α = w_α(1)`, defined
directly by the Bruhat dichotomy rather than by Matsumoto's inversion. -/
def rhoWFun (i : b.support) (q : Sset D T) : Sset D T :=
  if h : ∃ s : Kˣ, bruhatN D K (q.1.1 * D.wn i) =
      bruhatN D K q.1.1 * D.torusHom (ChevalleyData.corootChar (P := P) (i : J) s) then
    ⟨(q.1.1 * D.wn i, (q.1.2.1 * T.theta q.1.2.2 (T.lift i h.choose), q.1.2.2)), mul_wn_mem i q,
      by
      have hc := h.choose_spec
      generalize h.choose = s at hc ⊢
      change bruhatN D K (q.1.1 * D.wn i) =
        piX D T (q.1.2.1 * T.theta q.1.2.2 (T.lift i s), q.1.2.2)
      rw [hc, q.2.2, piX_mul_theta_lift]⟩
  else
    ⟨(q.1.1 * D.wn i, rhoX T i q.1.2), mul_wn_mem i q, by
      rw [piX_rhoX D T hspan, ← q.2.2]
      exact (bruhatN_mul_wn_cases D K i q.2.1).resolve_right h⟩

/-! ### Evaluating the Weyl operators -/

include hspan in
theorem lamWFun_of_torus (i : b.support) (q : Sset D T) (s : Kˣ)
    (hs : bruhatN D K (D.wn i * q.1.1) =
      D.torusHom (ChevalleyData.corootChar (P := P) (i : J) s) * bruhatN D K q.1.1) :
    (lamWFun T hspan i q).1 = (D.wn i * q.1.1, (T.lift i s * q.1.2.1, q.1.2.2)) := by
  have h : ∃ s : Kˣ, bruhatN D K (D.wn i * q.1.1) =
      D.torusHom (ChevalleyData.corootChar (P := P) (i : J) s) * bruhatN D K q.1.1 := ⟨s, hs⟩
  have hc : h.choose = s := by
    have e := h.choose_spec.symm.trans hs
    exact corootChar_injective K hspan i
      (ChevalleyData.torusHom_injective D (mul_right_cancel e))
  unfold lamWFun
  rw [dite_eq_left_of_eq_true (eq_true h)]
  show (D.wn i * q.1.1, (T.lift i h.choose * q.1.2.1, q.1.2.2)) = _
  rw [hc]

theorem lamWFun_of_weyl (i : b.support) (q : Sset D T)
    (hw : bruhatN D K (D.wn i * q.1.1) = D.wn i * bruhatN D K q.1.1) :
    (lamWFun T hspan i q).1 = (D.wn i * q.1.1, lamX T i q.1.2) := by
  have h : ¬ ∃ s : Kˣ, bruhatN D K (D.wn i * q.1.1) =
      D.torusHom (ChevalleyData.corootChar (P := P) (i : J) s) * bruhatN D K q.1.1 := by
    rintro ⟨s, hs⟩
    rw [hw] at hs
    exact wn_not_mem_torusSub D K i
      (mul_right_cancel hs ▸ ChevalleyData.torusHom_mem_torusSub _)
  unfold lamWFun
  rw [dite_eq_right_of_eq_false (eq_false h)]

include hspan in
theorem rhoWFun_of_torus (i : b.support) (q : Sset D T) (s : Kˣ)
    (hs : bruhatN D K (q.1.1 * D.wn i) =
      bruhatN D K q.1.1 * D.torusHom (ChevalleyData.corootChar (P := P) (i : J) s)) :
    (rhoWFun T hspan i q).1 =
      (q.1.1 * D.wn i, (q.1.2.1 * T.theta q.1.2.2 (T.lift i s), q.1.2.2)) := by
  have h : ∃ s : Kˣ, bruhatN D K (q.1.1 * D.wn i) =
      bruhatN D K q.1.1 * D.torusHom (ChevalleyData.corootChar (P := P) (i : J) s) := ⟨s, hs⟩
  have hc : h.choose = s := by
    have e := h.choose_spec.symm.trans hs
    exact corootChar_injective K hspan i
      (ChevalleyData.torusHom_injective D (mul_left_cancel e))
  unfold rhoWFun
  rw [dite_eq_left_of_eq_true (eq_true h)]
  show (q.1.1 * D.wn i, (q.1.2.1 * T.theta q.1.2.2 (T.lift i h.choose), q.1.2.2)) = _
  rw [hc]

theorem rhoWFun_of_weyl (i : b.support) (q : Sset D T)
    (hw : bruhatN D K (q.1.1 * D.wn i) = bruhatN D K q.1.1 * D.wn i) :
    (rhoWFun T hspan i q).1 = (q.1.1 * D.wn i, rhoX T i q.1.2) := by
  have h : ¬ ∃ s : Kˣ, bruhatN D K (q.1.1 * D.wn i) =
      bruhatN D K q.1.1 * D.torusHom (ChevalleyData.corootChar (P := P) (i : J) s) := by
    rintro ⟨s, hs⟩
    rw [hw] at hs
    exact wn_not_mem_torusSub D K i
      (mul_left_cancel hs ▸ ChevalleyData.torusHom_mem_torusSub _)
  unfold rhoWFun
  rw [dite_eq_right_of_eq_false (eq_false h)]

theorem base_lamUFun {u : GL (Fin D.n) K} (hu : u ∈ D.posSub K) (q : Sset D T) :
    base (lamUFun T hu q) = u * base q := rfl

theorem base_rhoUFun {u : GL (Fin D.n) K} (hu : u ∈ D.posSub K) (q : Sset D T) :
    base (rhoUFun T hu q) = base q * u := rfl

theorem base_lamWFun (i : b.support) (q : Sset D T) :
    base (lamWFun T hspan i q) = D.wn i * base q := by
  unfold lamWFun base; split_ifs <;> rfl

theorem base_rhoWFun (i : b.support) (q : Sset D T) :
    base (rhoWFun T hspan i q) = base q * D.wn i := by
  unfold rhoWFun base; split_ifs <;> rfl

theorem lamX_incl_mul (i : b.support) (a : A) (x : T.H × weylPerms b) :
    lamX T i (T.incl a * x.1, x.2) = (T.incl a * (lamX T i x).1, (lamX T i x).2) := by
  unfold lamX
  split_ifs <;> simp [map_mul, T.refl_incl, mul_assoc]

theorem rhoX_incl_mul (i : b.support) (a : A) (x : T.H × weylPerms b) :
    rhoX T i (T.incl a * x.1, x.2) = (T.incl a * (rhoX T i x).1, (rhoX T i x).2) := by
  unfold rhoX
  split_ifs <;> simp [mul_assoc]

theorem lamUFun_smul {u : GL (Fin D.n) K} (hu : u ∈ D.posSub K) (a : A) (q : Sset D T) :
    lamUFun T hu (a • q) = a • lamUFun T hu q := rfl

theorem rhoUFun_smul {u : GL (Fin D.n) K} (hu : u ∈ D.posSub K) (a : A) (q : Sset D T) :
    rhoUFun T hu (a • q) = a • rhoUFun T hu q := rfl

theorem lamWFun_smul (i : b.support) (a : A) (q : Sset D T) :
    lamWFun T hspan i (a • q) = a • lamWFun T hspan i q := by
  apply Subtype.ext
  rw [smul_val]
  rcases bruhatN_wn_mul_cases D K i q.2.1 with hw | ⟨s, hs⟩
  · rw [lamWFun_of_weyl hspan i (a • q) hw, lamWFun_of_weyl hspan i q hw]
    exact Prod.ext rfl (lamX_incl_mul i a q.1.2)
  · rw [lamWFun_of_torus hspan i (a • q) s hs, lamWFun_of_torus hspan i q s hs, smul_val]
    simp only [← mul_assoc, ← T.incl_comm]

theorem rhoWFun_smul (i : b.support) (a : A) (q : Sset D T) :
    rhoWFun T hspan i (a • q) = a • rhoWFun T hspan i q := by
  apply Subtype.ext
  rw [smul_val]
  rcases bruhatN_mul_wn_cases D K i q.2.1 with hw | ⟨s, hs⟩
  · rw [rhoWFun_of_weyl hspan i (a • q) hw, rhoWFun_of_weyl hspan i q hw]
    exact Prod.ext rfl (rhoX_incl_mul i a q.1.2)
  · rw [rhoWFun_of_torus hspan i (a • q) s hs, rhoWFun_of_torus hspan i q s hs, smul_val]
    simp only [mul_assoc]

variable (T) in
/-- `λ(u)` as a permutation. -/
def lamU {u : GL (Fin D.n) K} (hu : u ∈ D.posSub K) : Equiv.Perm (Sset D T) :=
  Equiv.ofBijective _ (bijective_of_cover (lamUFun T hu) (Equiv.mulLeft u)
    (fun _ hg => (D.chevSub K).mul_mem ((D.chevSub K).inv_mem (posSub_le_chevSub D K hu)) hg)
    (fun _ => rfl) (fun _ _ => rfl))

variable (T) in
/-- `ρ(u)` as a permutation. -/
def rhoU {u : GL (Fin D.n) K} (hu : u ∈ D.posSub K) : Equiv.Perm (Sset D T) :=
  Equiv.ofBijective _ (bijective_of_cover (rhoUFun T hu) (Equiv.mulRight u)
    (fun _ hg => (D.chevSub K).mul_mem hg ((D.chevSub K).inv_mem (posSub_le_chevSub D K hu)))
    (fun _ => rfl) (fun _ _ => rfl))

variable (T) in
/-- `λ_α` as a permutation. -/
def lamW (i : b.support) : Equiv.Perm (Sset D T) :=
  Equiv.ofBijective _ (bijective_of_cover (lamWFun T hspan i) (Equiv.mulLeft (D.wn i))
    (fun _ hg => (D.chevSub K).mul_mem
      ((D.chevSub K).inv_mem (D.weylSub_le_chevSub (ChevalleyData.wn_mem_weylSub i))) hg)
    (base_lamWFun hspan i) (lamWFun_smul hspan i))

variable (T) in
/-- `ρ_α` as a permutation. -/
def rhoW (i : b.support) : Equiv.Perm (Sset D T) :=
  Equiv.ofBijective _ (bijective_of_cover (rhoWFun T hspan i) (Equiv.mulRight (D.wn i))
    (fun _ hg => (D.chevSub K).mul_mem hg
      ((D.chevSub K).inv_mem (D.weylSub_le_chevSub (ChevalleyData.wn_mem_weylSub i))))
    (base_rhoWFun hspan i) (rhoWFun_smul hspan i))

theorem lamU_apply {u : GL (Fin D.n) K} (hu : u ∈ D.posSub K) (q : Sset D T) :
    lamU T hu q = lamUFun T hu q := rfl

theorem rhoU_apply {u : GL (Fin D.n) K} (hu : u ∈ D.posSub K) (q : Sset D T) :
    rhoU T hu q = rhoUFun T hu q := rfl

theorem lamW_apply (i : b.support) (q : Sset D T) : lamW T hspan i q = lamWFun T hspan i q := rfl

theorem rhoW_apply (i : b.support) (q : Sset D T) : rhoW T hspan i q = rhoWFun T hspan i q := rfl

end Sset

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
