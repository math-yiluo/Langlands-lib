import Langlands.AlgebraicGeometry.Modules.PowerContraction
import Langlands.AlgebraicGeometry.Modules.CechResolution.Basic
import Langlands.AlgebraicGeometry.Modules.DerivedSections
import Langlands.Cohomology.RightDerivedSequence
import Langlands.Cohomology.RightDerivedAdditive
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Koszul exactness for contractions by two relatively prime maps

Let `P` be a module sheaf on a scheme `X` with a frame around every point (for example the
inverse of a line bundle), and let `g : Pᵃ ⟶ 𝒪_X`, `g' : Pᵇ ⟶ 𝒪_X`. If at every point the
germs of the local coefficients `g(eᵃ)`, `g'(eᵇ)` of a frame `e` are relatively prime in the
(factorial) stalk, the Koszul complex

`0 ⟶ Pⁿ ⟶ P^m₁ ⊞ P^m₂ ⟶ Pᵏ`  (`n = a + m₁ = b + m₂`, `m₁ = b + k`, `m₂ = a + k`)

with maps `(g, g')` and `(g', -g)` is exact. Consequently, if `Γ(X, Pᵏ) = 0`, the induced
map `H¹(X, Pⁿ) ⟶ H¹(X, P^m₁) × H¹(X, P^m₂)` is injective
(`relativeCohomology_one_eq_zero_of_contract`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.Modules.DerivedSections
open Langlands.Cohomology.DerivedPlus

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Modules.PowerContraction

section Algebra

variable {R : Type*} [CommRing R] [UniqueFactorizationMonoid R] [Nontrivial R]

omit [Nontrivial R] in
/-- In a factorial ring, `c₁ H = c₂ G` with `G, H` relatively prime forces `c₁ = t G`,
`c₂ = t H`. -/
lemma exists_eq_mul_of_isRelPrime {G H c₁ c₂ : R} (hGH : IsRelPrime G H)
    (h : c₁ * H = c₂ * G) : ∃ t, c₁ = t * G ∧ c₂ = t * H := by
  by_cases hG : G = 0
  · subst hG
    obtain ⟨u, rfl⟩ := isRelPrime_zero_left.1 hGH
    refine ⟨c₂ * ↑u⁻¹, ?_, by rw [mul_assoc, Units.inv_mul, mul_one]⟩
    rw [mul_zero]
    have h' : c₁ * ↑u = 0 := by rw [h, mul_zero]
    simpa using congrArg (· * (↑u⁻¹ : R)) h'
  · obtain ⟨t, ht⟩ := hGH.dvd_of_dvd_mul_right (show G ∣ c₁ * H from ⟨c₂, by rw [h, mul_comm]⟩)
    refine ⟨t, by rw [ht, mul_comm], ?_⟩
    apply mul_left_cancel₀ hG
    rw [← mul_assoc, ← ht, h, mul_comm]

/-- In a factorial ring, an element killed by two relatively prime elements is zero. -/
lemma eq_zero_of_isRelPrime {G H c : R} (hGH : IsRelPrime G H) (h₁ : c * G = 0)
    (h₂ : c * H = 0) : c = 0 := by
  by_contra hc
  have hG : G = 0 := mul_left_cancel₀ hc (h₁.trans (mul_zero c).symm)
  have hH : H = 0 := mul_left_cancel₀ hc (h₂.trans (mul_zero c).symm)
  subst hG hH
  exact not_isUnit_zero (isRelPrime_zero_left.1 hGH)

end Algebra

variable {X : Scheme.{u}}

section Restriction

lemma res_res (M : X.Modules) {W₁ W₂ W₃ : X.Opens} (h₁ : W₂ ≤ W₁) (h₂ : W₃ ≤ W₂)
    (s : Γ(M, W₁)) :
    M.presheaf.map (homOfLE h₂).op (M.presheaf.map (homOfLE h₁).op s) =
      M.presheaf.map (homOfLE (h₂.trans h₁)).op s := by
  rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
  rfl

lemma ores_res {W₁ W₂ W₃ : X.Opens} (h₁ : W₂ ≤ W₁) (h₂ : W₃ ≤ W₂) (s : Γ(X, W₁)) :
    X.presheaf.map (homOfLE h₂).op (X.presheaf.map (homOfLE h₁).op s) =
      X.presheaf.map (homOfLE (h₂.trans h₁)).op s := by
  rw [← CategoryTheory.comp_apply, ← X.presheaf.map_comp]
  rfl

lemma app_res {M N : X.Modules} (φ : M ⟶ N) {W W' : X.Opens} (h : W' ≤ W) (s : Γ(M, W)) :
    φ.app W' (M.presheaf.map (homOfLE h).op s) = N.presheaf.map (homOfLE h).op (φ.app W s) := by
  have := ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) s
  simp only [ConcreteCategory.comp_apply, Scheme.Modules.mapPresheaf_app] at this
  exact this

/-- Two sections of a module sheaf agreeing locally agree. -/
lemma eq_of_locally_eq (M : X.Modules) {V : X.Opens} (s t : Γ(M, V))
    (h : ∀ x ∈ V, ∃ (W : X.Opens) (hW : W ≤ V), x ∈ W ∧
      M.presheaf.map (homOfLE hW).op s = M.presheaf.map (homOfLE hW).op t) : s = t := by
  choose W hW hxW he using h
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩
    (fun x : V => W x.1 x.2) V (fun x => homOfLE (hW x.1 x.2)) ?_ _ _ fun x => he x.1 x.2
  intro x hx
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW x hx⟩

/-- A frame restricts to a frame. -/
lemma isFrameOn_res {M : X.Modules} {W W' : X.Opens} {e : Γ(M, W)}
    (he : Scheme.Modules.IsFrameOn e W) (h : W' ≤ W) :
    Scheme.Modules.IsFrameOn (M.presheaf.map (homOfLE h).op e) W' :=
  (he.map (homOfLE h)).mono h

lemma isFrameOn_bijective {M : X.Modules} {W : X.Opens} {e : Γ(M, W)}
    (he : Scheme.Modules.IsFrameOn e W) : Function.Bijective fun c : Γ(X, W) => c • e := by
  have h := he (le_refl W) (le_refl W)
  have hid : M.presheaf.map (homOfLE (le_refl W)).op e = e := by
    rw [show (homOfLE (le_refl W)).op = 𝟙 (op W) from rfl, M.presheaf.map_id]
    rfl
  rwa [hid] at h

end Restriction

section Local

variable (hUFD : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
include hUFD

omit hUFD in
/-- Two equalities of germs at `x` hold on a common neighbourhood of `x`. -/
lemma exists_res_eq₂ {W : X.Opens} {x : X} (hx : x ∈ W) {s₁ t₁ s₂ t₂ : Γ(X, W)}
    (e₁ : X.presheaf.germ W x hx s₁ = X.presheaf.germ W x hx t₁)
    (e₂ : X.presheaf.germ W x hx s₂ = X.presheaf.germ W x hx t₂) :
    ∃ (W' : X.Opens) (hW' : W' ≤ W), x ∈ W' ∧
      X.presheaf.map (homOfLE hW').op s₁ = X.presheaf.map (homOfLE hW').op t₁ ∧
      X.presheaf.map (homOfLE hW').op s₂ = X.presheaf.map (homOfLE hW').op t₂ := by
  obtain ⟨W₁, hxW₁, i₁, j₁, f₁⟩ := X.presheaf.germ_eq x hx hx s₁ t₁ e₁
  obtain ⟨W₂, hxW₂, i₂, j₂, f₂⟩ := X.presheaf.germ_eq x hx hx s₂ t₂ e₂
  rw [Subsingleton.elim j₁ i₁] at f₁
  rw [Subsingleton.elim j₂ i₂] at f₂
  refine ⟨W₁ ⊓ W₂, inf_le_left.trans i₁.le, ⟨hxW₁, hxW₂⟩, ?_, ?_⟩
  · have := congrArg (X.presheaf.map (homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).op) f₁
    rwa [show i₁ = homOfLE i₁.le from rfl, ores_res, ores_res] at this
  · have := congrArg (X.presheaf.map (homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).op) f₂
    rwa [show i₂ = homOfLE i₂.le from rfl, ores_res, ores_res] at this

/-- Local Koszul exactness on the structure sheaf: if the germs of `G` and `H` at `x` are
relatively prime and `c₁ H = c₂ G`, then near `x`, `c₁ = t G` and `c₂ = t H`. -/
lemma exists_local_mul {W : X.Opens} (G H c₁ c₂ : Γ(X, W)) {x : X} (hx : x ∈ W)
    (hGH : IsRelPrime (X.presheaf.germ W x hx G) (X.presheaf.germ W x hx H))
    (h : c₁ * H = c₂ * G) :
    ∃ (W' : X.Opens) (hW' : W' ≤ W), x ∈ W' ∧ ∃ t : Γ(X, W'),
      X.presheaf.map (homOfLE hW').op c₁ = t * X.presheaf.map (homOfLE hW').op G ∧
      X.presheaf.map (homOfLE hW').op c₂ = t * X.presheaf.map (homOfLE hW').op H := by
  have := hUFD x
  have h' : X.presheaf.germ W x hx c₁ * X.presheaf.germ W x hx H =
      X.presheaf.germ W x hx c₂ * X.presheaf.germ W x hx G := by
    rw [← map_mul, ← map_mul, h]
  obtain ⟨t, ht₁, ht₂⟩ := exists_eq_mul_of_isRelPrime hGH h'
  obtain ⟨W₁, hW₁, hxW₁, t', rfl⟩ := X.presheaf.exists_le_germ_eq t hx
  have e₁ : X.presheaf.germ W₁ x hxW₁ (X.presheaf.map (homOfLE hW₁).op c₁) =
      X.presheaf.germ W₁ x hxW₁ (t' * X.presheaf.map (homOfLE hW₁).op G) := by
    rw [map_mul, X.presheaf.germ_res_apply, X.presheaf.germ_res_apply]
    exact ht₁
  have e₂ : X.presheaf.germ W₁ x hxW₁ (X.presheaf.map (homOfLE hW₁).op c₂) =
      X.presheaf.germ W₁ x hxW₁ (t' * X.presheaf.map (homOfLE hW₁).op H) := by
    rw [map_mul, X.presheaf.germ_res_apply, X.presheaf.germ_res_apply]
    exact ht₂
  obtain ⟨W₂, hW₂, hxW₂, f₁, f₂⟩ := exists_res_eq₂ hxW₁ e₁ e₂
  refine ⟨W₂, hW₂.trans hW₁, hxW₂, X.presheaf.map (homOfLE hW₂).op t', ?_, ?_⟩
  · rw [← ores_res hW₁ hW₂, f₁, map_mul, ores_res]
  · rw [← ores_res hW₁ hW₂, f₂, map_mul, ores_res]

/-- A function killed by two functions with relatively prime germs everywhere is zero. -/
lemma eq_zero_of_mul_eq_zero {W : X.Opens} (G H c : Γ(X, W))
    (hGH : ∀ (y : X) (hy : y ∈ W),
      IsRelPrime (X.presheaf.germ W y hy G) (X.presheaf.germ W y hy H))
    (h₁ : c * G = 0) (h₂ : c * H = 0) : c = 0 := by
  refine TopCat.Presheaf.section_ext X.sheaf W c 0 fun y hy => ?_
  have := hUFD y
  change X.presheaf.germ W y hy c = X.presheaf.germ W y hy 0
  rw [map_zero]
  refine eq_zero_of_isRelPrime (hGH y hy) ?_ ?_
  · rw [← map_mul, h₁, map_zero]
  · rw [← map_mul, h₂, map_zero]

end Local

variable {P : X.Modules}

/-- Coefficients commute with restriction of the frame. -/
lemma coeff_res {a : ℕ} (g : tensorPow P a ⟶ structureSheaf X) {W W' : X.Opens} (h : W' ≤ W)
    (e : Γ(P, W)) :
    coeff g (P.presheaf.map (homOfLE h).op e) = X.presheaf.map (homOfLE h).op (coeff g e) := by
  rw [coeff, ← powSection_restrict, app_res]
  rfl

lemma contractTo_app_smul_powSection {a : ℕ} (g : tensorPow P a ⟶ structureSheaf X)
    (n m : ℕ) (h : n = a + m) {W : X.Opens} (e : Γ(P, W)) (c : Γ(X, W)) :
    (contractTo g n m h).app W (c • powSection e n) = (c * coeff g e) • powSection e m := by
  rw [Scheme.Modules.Hom.app_smul, contractTo_app_powSection, smul_smul]

section Biprod

variable {M N : X.Modules}

lemma biprod_eq_app (V : X.Opens) (x : Γ(M ⊞ N, V)) :
    x = (biprod.inl : M ⟶ M ⊞ N).app V ((biprod.fst : M ⊞ N ⟶ M).app V x) +
      (biprod.inr : N ⟶ M ⊞ N).app V ((biprod.snd : M ⊞ N ⟶ N).app V x) := by
  have h := congr_arg (fun φ : M ⊞ N ⟶ M ⊞ N => φ.app V x) (biprod.total (X := M) (Y := N))
  exact h.symm

lemma biprod_ext_app {V : X.Opens} {x y : Γ(M ⊞ N, V)}
    (h₁ : (biprod.fst : M ⊞ N ⟶ M).app V x = (biprod.fst : M ⊞ N ⟶ M).app V y)
    (h₂ : (biprod.snd : M ⊞ N ⟶ N).app V x = (biprod.snd : M ⊞ N ⟶ N).app V y) : x = y := by
  rw [biprod_eq_app V x, biprod_eq_app V y, h₁, h₂]

end Biprod

section Koszul

variable {a b : ℕ} (g : tensorPow P a ⟶ structureSheaf X) (g' : tensorPow P b ⟶ structureSheaf X)
  {n m₁ m₂ k : ℕ} (h₁ : n = a + m₁) (h₂ : m₁ = b + k) (h₃ : n = b + m₂) (h₄ : m₂ = a + k)

/-- The first Koszul map `Pⁿ ⟶ P^m₁ ⊞ P^m₂`, `s ↦ (g s, g' s)`. -/
def koszulLeft : tensorPow P n ⟶ tensorPow P m₁ ⊞ tensorPow P m₂ :=
  biprod.lift (contractTo g n m₁ h₁) (contractTo g' n m₂ h₃)

/-- The second Koszul map `P^m₁ ⊞ P^m₂ ⟶ Pᵏ`, `(y, z) ↦ g' y - g z`. -/
def koszulRight : tensorPow P m₁ ⊞ tensorPow P m₂ ⟶ tensorPow P k :=
  biprod.desc (contractTo g' m₁ k h₂) (-contractTo g m₂ k h₄)

variable (hP : ∀ x : X, ∃ (W : X.Opens) (e : Γ(P, W)), x ∈ W ∧ Scheme.Modules.IsFrameOn e W)

include hP in
lemma koszulLeft_comp_koszulRight :
    koszulLeft g g' h₁ h₃ ≫ koszulRight g g' h₂ h₄ = 0 := by
  rw [koszulLeft, koszulRight, biprod.lift_desc, Preadditive.comp_neg,
    contractTo_comm hP g g' n m₁ m₂ k h₁ h₂ h₃ h₄, add_neg_cancel]

/-- The Koszul complex as a short complex. -/
def koszulComplex : ShortComplex X.Modules :=
  ShortComplex.mk _ _ (koszulLeft_comp_koszulRight g g' h₁ h₂ h₃ h₄ hP)

variable (hUFD : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
  (hrel : ∀ (W : X.Opens) (e : Γ(P, W)), Scheme.Modules.IsFrameOn e W →
    ∀ (x : X) (hx : x ∈ W),
      IsRelPrime (X.presheaf.germ W x hx (coeff g e)) (X.presheaf.germ W x hx (coeff g' e)))

include hP hUFD hrel in
/-- The first Koszul map is a monomorphism. -/
lemma mono_koszulLeft : Mono (koszulLeft g g' h₁ h₃) := by
  refine CechResolution.mono_of_app_injective _ fun V => ?_
  rw [injective_iff_map_eq_zero]
  intro s hs
  have hα : (contractTo g n m₁ h₁).app V s = 0 := by
    have := congrArg ((biprod.fst : tensorPow P m₁ ⊞ tensorPow P m₂ ⟶ _).app V) hs
    rwa [← CechResolution.comp_app_apply, koszulLeft, biprod.lift_fst, map_zero] at this
  have hβ : (contractTo g' n m₂ h₃).app V s = 0 := by
    have := congrArg ((biprod.snd : tensorPow P m₁ ⊞ tensorPow P m₂ ⟶ _).app V) hs
    rwa [← CechResolution.comp_app_apply, koszulLeft, biprod.lift_snd, map_zero] at this
  refine eq_of_locally_eq _ s 0 fun x hx => ?_
  obtain ⟨W, e, hxW, he⟩ := hP x
  refine ⟨V ⊓ W, inf_le_left, ⟨hx, hxW⟩, ?_⟩
  set e' := P.presheaf.map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op e
  have he' : Scheme.Modules.IsFrameOn e' (V ⊓ W) := isFrameOn_res he inf_le_right
  obtain ⟨c, hc⟩ := (isFrameOn_bijective (isFrameOn_powSection he' n)).2
    ((tensorPow P n).presheaf.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op s)
  simp only at hc
  rw [← hc, map_zero]
  have hcG : c * coeff g e' = 0 := by
    have key : (c * coeff g e') • powSection e' m₁ = (0 : Γ(X, V ⊓ W)) • powSection e' m₁ := by
      rw [zero_smul, ← contractTo_app_smul_powSection g n m₁ h₁, hc, app_res, hα, map_zero]
    exact (isFrameOn_bijective (isFrameOn_powSection he' m₁)).1 key
  have hcH : c * coeff g' e' = 0 := by
    have key : (c * coeff g' e') • powSection e' m₂ = (0 : Γ(X, V ⊓ W)) • powSection e' m₂ := by
      rw [zero_smul, ← contractTo_app_smul_powSection g' n m₂ h₃, hc, app_res, hβ, map_zero]
    exact (isFrameOn_bijective (isFrameOn_powSection he' m₂)).1 key
  rw [eq_zero_of_mul_eq_zero hUFD _ _ c (hrel _ e' he') hcG hcH, zero_smul]

include hP hUFD hrel in
/-- The Koszul complex is exact. -/
lemma koszulComplex_exact : (koszulComplex g g' h₁ h₂ h₃ h₄ hP).Exact := by
  refine CechResolution.exact_of_locally _ fun V c hc x hx => ?_
  change ∃ (W : X.Opens) (hW : W ≤ V), x ∈ W ∧ ∃ b : Γ(tensorPow P n, W),
    (koszulLeft g g' h₁ h₃).app W b = (tensorPow P m₁ ⊞ tensorPow P m₂).presheaf.map (homOfLE hW).op c
  set y := (biprod.fst : tensorPow P m₁ ⊞ tensorPow P m₂ ⟶ _).app V c with hy
  set z := (biprod.snd : tensorPow P m₁ ⊞ tensorPow P m₂ ⟶ _).app V c with hz
  have hyz : (contractTo g' m₁ k h₂).app V y = (contractTo g m₂ k h₄).app V z := by
    have e : koszulRight g g' h₂ h₄ = biprod.fst ≫ contractTo g' m₁ k h₂ -
        biprod.snd ≫ contractTo g m₂ k h₄ := by
      rw [koszulRight, biprod.desc_eq, Preadditive.comp_neg, sub_eq_add_neg]
    have hc' : (koszulRight g g' h₂ h₄).app V c = 0 := hc
    rw [e] at hc'
    have := map_sub (CechResolution.evalApp V c) (biprod.fst ≫ contractTo g' m₁ k h₂)
      (biprod.snd ≫ contractTo g m₂ k h₄)
    exact sub_eq_zero.1 (this.symm.trans hc')
  obtain ⟨W, e, hxW, he⟩ := hP x
  set e' := P.presheaf.map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op e
  have he' : Scheme.Modules.IsFrameOn e' (V ⊓ W) := isFrameOn_res he inf_le_right
  obtain ⟨cy, hcy⟩ := (isFrameOn_bijective (isFrameOn_powSection he' m₁)).2
    ((tensorPow P m₁).presheaf.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op y)
  obtain ⟨cz, hcz⟩ := (isFrameOn_bijective (isFrameOn_powSection he' m₂)).2
    ((tensorPow P m₂).presheaf.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op z)
  simp only at hcy hcz
  have hcyz : cy * coeff g' e' = cz * coeff g e' := by
    apply (isFrameOn_bijective (isFrameOn_powSection he' k)).1
    simp only
    rw [← contractTo_app_smul_powSection g' m₁ k h₂, ← contractTo_app_smul_powSection g m₂ k h₄,
      hcy, hcz, app_res, app_res, hyz]
  obtain ⟨W'', hW'', hxW'', t, ht₁, ht₂⟩ :=
    exists_local_mul hUFD (coeff g e') (coeff g' e') cy cz ⟨hx, hxW⟩
      (hrel _ e' he' x ⟨hx, hxW⟩) hcyz
  refine ⟨W'', hW''.trans inf_le_left, hxW'',
    t • powSection (P.presheaf.map (homOfLE hW'').op e') n, ?_⟩
  apply biprod_ext_app
  · change (koszulLeft g g' h₁ h₃ ≫ biprod.fst).app W'' _ = _
    rw [koszulLeft, biprod.lift_fst, app_res, contractTo_app_smul_powSection, coeff_res, ← ht₁,
      ← powSection_restrict, ← Scheme.Modules.map_smul, hcy, res_res]
  · change (koszulLeft g g' h₁ h₃ ≫ biprod.snd).app W'' _ = _
    rw [koszulLeft, biprod.lift_snd, app_res, contractTo_app_smul_powSection, coeff_res, ← ht₂,
      ← powSection_restrict, ← Scheme.Modules.map_smul, hcz, res_res]

variable {R : CommRingCat.{u}} (f : X ⟶ Spec R)

include hP hUFD hrel h₂ h₄ in
/-- **Koszul injectivity on `H¹`.** If `Γ(X, Pᵏ) = 0`, a class in `H¹(X, Pⁿ)` killed by
the contractions with `g` and with `g'` is zero. -/
theorem relativeCohomology_one_eq_zero_of_contract
    (hk : IsZero ((relativeGlobalSections f).obj (tensorPow P k)))
    (x : (relativeCohomology f 1).obj (tensorPow P n))
    (hx₁ : (relativeCohomology f 1).map (contractTo g n m₁ h₁) x = 0)
    (hx₂ : (relativeCohomology f 1).map (contractTo g' n m₂ h₃) x = 0) : x = 0 := by
  let := HasDerivedCategory.standard X.Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  let F := relativeGlobalSections f
  let κ := koszulLeft g g' h₁ h₃
  have : Mono κ := mono_koszulLeft g g' h₁ h₃ hP hUFD hrel
  let S := ShortComplex.mk κ (cokernel.π κ) (cokernel.condition κ)
  have hS : S.ShortExact := { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel κ) }
  have hT := koszulComplex_exact g g' h₁ h₂ h₃ h₄ hP hUFD hrel
  have hmono : Mono (cokernel.desc κ (koszulRight g g' h₂ h₄)
      (koszulLeft_comp_koszulRight g g' h₁ h₂ h₃ h₄ hP)) := hT.mono_cokernelDesc
  have hQ : IsZero (F.obj (cokernel κ)) := IsZero.of_mono (F.map (cokernel.desc κ (koszulRight g g' h₂ h₄)
    (koszulLeft_comp_koszulRight g g' h₁ h₂ h₃ h₄ hP))) hk
  have hQ0 : IsZero ((F.rightDerived 0).obj S.X₃) := hQ.of_iso (F.rightDerivedZeroIsoSelf.app _)
  have hm : Mono ((F.rightDerived 1).map κ) :=
    (rightDerived_exact₁ F hS 0 1 rfl).mono_g (hQ0.eq_of_src _ _)
  apply (ModuleCat.mono_iff_injective _).1 hm
  rw [map_zero]
  change (F.rightDerived 1).map (contractTo g n m₁ h₁) x = 0 at hx₁
  change (F.rightDerived 1).map (contractTo g' n m₂ h₃) x = 0 at hx₂
  set y := (F.rightDerived 1).map κ x
  have hfst : (F.rightDerived 1).map biprod.fst y = 0 := by
    rw [← hx₁, ← biprod.lift_fst (contractTo g n m₁ h₁) (contractTo g' n m₂ h₃),
      Functor.map_comp]
    rfl
  have hsnd : (F.rightDerived 1).map biprod.snd y = 0 := by
    rw [← hx₂, ← biprod.lift_snd (contractTo g n m₁ h₁) (contractTo g' n m₂ h₃),
      Functor.map_comp]
    rfl
  have htot := congrArg (fun φ => ((F.rightDerived 1).map φ) y)
    (biprod.total (X := tensorPow P m₁) (Y := tensorPow P m₂))
  simp only [Functor.map_add, Functor.map_comp, ModuleCat.hom_add,
    LinearMap.add_apply, ModuleCat.comp_apply, hfst, hsnd, map_zero, add_zero] at htot
  have hid : (F.rightDerived 1).map (𝟙 (tensorPow P m₁ ⊞ tensorPow P m₂)) y = y := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [hid] at htot
  exact htot.symm

end Koszul

end Langlands.AlgebraicGeometry.Modules.PowerContraction
