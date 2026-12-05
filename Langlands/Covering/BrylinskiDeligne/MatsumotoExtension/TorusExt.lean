import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.Extension

/-!
# Central extensions of the torus with lifted coroots

A `TorusExt` is a central extension `H` of the group of characters `Hom(X, Kˣ)` by `A`
with lifts `h̃_α(u)` of the simple coroot elements, governed by Steinberg cocycles and by the
commutation rule `z h̃_α(v) z⁻¹ = h̃_α(α(z)⁻¹)⁻¹ h̃_α(v α(z)⁻¹)`. These data alone determine
the operators `θ_α(z) = h̃_α(α(z)⁻¹) z`, which are automorphisms of `H` (`TorusExt.reflAut`).
They play the role of the inverses of Matsumoto's operators of §6 (Lemma 6.5(a), printed
p. 38: `θ_α⁻¹(h̃_β(t)) = h̃_β(t) h̃_α(t^{-⟨α, β^∨⟩})`), with the correction factor on the left
instead of the right; the two differ by a central factor. A `TorusCover` is obtained once the
braid relations and the torus part of Matsumoto's Lemma 7.2(b) (printed p. 45),
`θ_σ(h̃_β(u)) = h̃_α(u)` when `σ β = α` for simple roots `α, β`, are known
(`TorusExt.toTorusCover`).

This file also proves two criteria used for the concrete models:

* when the simple coroots span the cocharacter lattice (`hspan`), the braid relations hold as
  soon as the two alternating products agree on the lifts `h̃_γ(u)`, since then `A` and the
  lifts generate `H` (`TorusExt.eq_of_eq_on_lift`, `TorusExt.satisfiesBraidRelations_of_lift`);
  without `hspan` the lifts need not generate `H`, for instance when the torus has central
  directions not spanned by the coroots;
* when the operators satisfy the braid relations, the torus part of Lemma 7.2(b) for a simple
  root `β` holds as soon as `β` has an odd pairing with some simple coroot, so that `β` takes
  every value on the torus (`TorusExt.braidSection_lift_of_odd`, whose hypothesis `hbraid` is
  the braid relations).
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme.SplitExistence Langlands.Group RootPairing

universe u v w

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}

section Characters

variable {K : Type u} [Field K]

theorem rootValue_reflectChar (i j : J) (χ : Multiplicative X →* Kˣ) :
    rootValue P j (ChevalleyData.reflectChar (P := P) i χ) =
      rootValue P (P.reflectionPerm i j) χ := by
  change χ (Multiplicative.ofAdd (P.reflection i (P.root j))) =
    χ (Multiplicative.ofAdd (P.root (P.reflectionPerm i j)))
  rw [root_reflectionPerm]

theorem reflectChar_corootChar (i j : J) (t : Kˣ) :
    ChevalleyData.reflectChar (P := P) i (ChevalleyData.corootChar (P := P) j t) =
      ChevalleyData.corootChar (P := P) (P.reflectionPerm i j) t := by
  apply MonoidHom.ext
  intro x
  change t ^ P.toLinearMap (P.reflection i (Multiplicative.toAdd x)) (P.coroot j) =
    t ^ P.toLinearMap (Multiplicative.toAdd x) (P.coroot (P.reflectionPerm i j))
  congr 1
  exact P.coroot'_reflection (Multiplicative.toAdd x)

theorem rootValue_prod_corootChar [Fintype b.support] (i : J) (t : b.support → Kˣ) :
    rootValue P i (∏ d : b.support, ChevalleyData.corootChar (P := P) (d : J) (t d)) =
      ∏ d : b.support, t d ^ P.pairing i d := by
  rw [rootValue, MonoidHom.finsetProd_apply]
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [← rootValue, rootValue_corootChar]

end Characters

variable (b) (K : Type u) [Field K] (A : Type v) [CommGroup A]

/-- A central extension of the split torus by `A` with lifts of the simple coroots. -/
structure TorusExt where
  /-- The extension group. -/
  H : Type w
  [instGroup : Group H]
  /-- The inclusion of the coefficients. -/
  incl : A →* H
  incl_injective : Function.Injective incl
  incl_comm : ∀ a z, incl a * z = z * incl a
  /-- The projection to the characters of `X`. -/
  proj : H →* (Multiplicative X →* Kˣ)
  proj_surjective : Function.Surjective proj
  proj_eq_one_iff : ∀ z, proj z = 1 ↔ z ∈ incl.range
  /-- The lifts `h̃_α(u)` of the coroot elements of the simple roots. -/
  lift : b.support → Kˣ → H
  proj_lift : ∀ i u, proj (lift i u) = ChevalleyData.corootChar (P := P) (i : J) u
  /-- The Steinberg cocycle of the lifts of a simple root. -/
  cocycle : b.support → SteinbergCocycle K A
  lift_mul : ∀ i u v, lift i u * lift i v = incl (cocycle i u v) * lift i (u * v)
  lift_comm : ∀ i z v, z * lift i v * z⁻¹ =
    (lift i (rootValue P (i : J) (proj z))⁻¹)⁻¹ * lift i (v * (rootValue P (i : J) (proj z))⁻¹)

attribute [instance] TorusExt.instGroup

namespace TorusExt

variable {b K A}
variable (E : TorusExt.{u, v, w} b K A)

theorem lift_one (i : b.support) : E.lift i 1 = 1 :=
  MatsumotoExtension.lift_one (E.cocycle i) E.incl (E.lift i) (E.lift_mul i)

theorem proj_incl (a : A) : E.proj (E.incl a) = 1 :=
  (E.proj_eq_one_iff _).2 ⟨a, rfl⟩

/-- Conjugation by `z` on the lifts, solved for the product `z h̃_α(v)`. -/
theorem mul_lift (i : b.support) (z : E.H) (v : Kˣ) :
    z * E.lift i v = (E.lift i (rootValue P (i : J) (E.proj z))⁻¹)⁻¹ *
      E.lift i (v * (rootValue P (i : J) (E.proj z))⁻¹) * z := by
  rw [← E.lift_comm, inv_mul_cancel_right]

/-- The underlying function of the operator `θ_α(z) = h̃_α(α(z)⁻¹) z`. -/
def reflFun (i : b.support) (z : E.H) : E.H :=
  E.lift i (rootValue P (i : J) (E.proj z))⁻¹ * z

theorem reflFun_mul (i : b.support) (z z' : E.H) :
    E.reflFun i (z * z') = E.reflFun i z * E.reflFun i z' := by
  simp only [reflFun]
  rw [mul_assoc (E.lift i _) z, ← mul_assoc z, E.mul_lift, map_mul, rootValue_mul]
  simp only [← mul_assoc, mul_inv_cancel, one_mul]
  congr 3

/-- `θ_α` as a monoid homomorphism. -/
def reflHom (i : b.support) : E.H →* E.H where
  toFun := E.reflFun i
  map_one' := by
    rw [reflFun, map_one, rootValue_one, inv_one, E.lift_one, one_mul]
  map_mul' := E.reflFun_mul i

theorem reflHom_bijective (i : b.support) : Function.Bijective (E.reflHom i) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro z hz
    change E.lift i (rootValue P (i : J) (E.proj z))⁻¹ * z = 1 at hz
    set m := rootValue P (i : J) (E.proj z) with hm
    have hz' : z = (E.lift i m⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right hz
    have hm2 : m = m ^ 2 := by
      conv_lhs => rw [hm, hz', map_inv, E.proj_lift, rootValue_inv, rootValue_corootChar_self,
        inv_pow, inv_inv]
    have hm1 : m = 1 := by
      have : m * m = m * 1 := by rw [mul_one, ← pow_two, ← hm2]
      exact mul_left_cancel this
    rw [hz', hm1, inv_one, E.lift_one, inv_one]
  · intro w
    set m := rootValue P (i : J) (E.proj w)
    refine ⟨(E.incl (E.cocycle i m m⁻¹))⁻¹ * E.lift i m⁻¹ * w, ?_⟩
    have hr : rootValue P (i : J) (E.proj ((E.incl (E.cocycle i m m⁻¹))⁻¹ * E.lift i m⁻¹ * w)) =
        m⁻¹ := by
      rw [map_mul, map_mul, map_inv, E.proj_incl, rootValue_mul, rootValue_mul, rootValue_inv,
        rootValue_one, inv_one, one_mul, E.proj_lift, rootValue_corootChar_self]
      change _ * m = _
      group
    change E.lift i _ * _ = w
    rw [hr, inv_inv, show (E.incl (E.cocycle i m m⁻¹))⁻¹ = E.incl (E.cocycle i m m⁻¹)⁻¹ from
      (map_inv _ _).symm, ← mul_assoc, ← mul_assoc, ← E.incl_comm, mul_assoc (E.incl _),
      E.lift_mul, mul_inv_cancel, E.lift_one, mul_one, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- The operator `θ_α(z) = h̃_α(α(z)⁻¹) z`, an automorphism of the extension. -/
def reflAut (i : b.support) : MulAut E.H :=
  MulEquiv.ofBijective (E.reflHom i) (E.reflHom_bijective i)

theorem reflAut_apply (i : b.support) (z : E.H) :
    E.reflAut i z = E.lift i (rootValue P (i : J) (E.proj z))⁻¹ * z := rfl

theorem reflAut_incl (i : b.support) (a : A) : E.reflAut i (E.incl a) = E.incl a := by
  rw [reflAut_apply, E.proj_incl, rootValue_one, inv_one, E.lift_one, one_mul]

theorem proj_reflAut (i : b.support) (z : E.H) :
    E.proj (E.reflAut i z) = ChevalleyData.reflectChar (P := P) (i : J) (E.proj z) := by
  rw [reflAut_apply, map_mul, E.proj_lift, reflectChar_eq]

/-! ### Words in the operators -/

/-- The product of the operators along a word. -/
def wordAut (l : List b.support) : MulAut E.H := (l.map E.reflAut).prod

theorem wordAut_nil : E.wordAut [] = 1 := rfl

theorem wordAut_cons (i : b.support) (l : List b.support) (z : E.H) :
    E.wordAut (i :: l) z = E.reflAut i (E.wordAut l z) := rfl

theorem wordAut_incl (l : List b.support) (a : A) : E.wordAut l (E.incl a) = E.incl a := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [wordAut_cons, ih, reflAut_incl]

theorem rootValue_proj_wordAut (l : List b.support) (j : J) (z : E.H) :
    rootValue P j (E.proj (E.wordAut l z)) =
      rootValue P ((wordPerm b l)⁻¹ j) (E.proj z) := by
  induction l generalizing j with
  | nil => rfl
  | cons i l ih =>
    rw [wordAut_cons, proj_reflAut, rootValue_reflectChar, ih, wordPerm_cons, mul_inv_rev,
      Equiv.Perm.mul_apply, simplePerm, reflectionPerm_inv]

theorem proj_wordAut_lift (l : List b.support) (j : b.support) (v : Kˣ) :
    E.proj (E.wordAut l (E.lift j v)) =
      ChevalleyData.corootChar (P := P) (wordPerm b l j) v := by
  induction l with
  | nil => rw [wordAut_nil, MulAut.one_apply, E.proj_lift]; rfl
  | cons i l ih =>
    rw [wordAut_cons, proj_reflAut, ih, reflectChar_corootChar, wordPerm_cons,
      Equiv.Perm.mul_apply]

/-! ### Generation by the coefficients and the lifts -/

variable [Finite J] [P.IsReduced]

theorem braidSection_eq_wordAut (σ : weylPerms b) :
    braidSection b E.reflAut σ = E.wordAut (reducedWord b σ) := rfl

omit [P.IsReduced] in
theorem eq_of_eq_on_lift (hspan : P.corootSpan ℤ = ⊤) {φ ψ : E.H →* E.H}
    (hA : ∀ a, φ (E.incl a) = ψ (E.incl a))
    (hL : ∀ i u, φ (E.lift i u) = ψ (E.lift i u)) : φ = ψ := by
  classical
  have : Fintype b.support := Fintype.ofFinite _
  set S := MonoidHom.eqLocus φ ψ
  have hS : ∀ χ, χ ∈ S.map E.proj := by
    intro χ
    rw [char_eq_prod_corootChar K hspan χ]
    refine Subgroup.prod_mem _ fun i _ => ⟨E.lift i _, hL i _, E.proj_lift i _⟩
  ext z
  obtain ⟨w, hw, hwz⟩ := hS (E.proj z)
  obtain ⟨a, ha⟩ := (E.proj_eq_one_iff (w⁻¹ * z)).1 (by rw [map_mul, map_inv, hwz, inv_mul_cancel])
  have hz : z = w * E.incl a := by rw [ha, mul_inv_cancel_left]
  have hw' : φ w = ψ w := hw
  rw [hz, map_mul, map_mul, hw', hA]

/-- The braid relations of the operators follow from their values on the lifts. -/
theorem satisfiesBraidRelations_of_lift (hspan : P.corootSpan ℤ = ⊤)
    (h : ∀ a c : b.support, a ≠ c → ∀ (γ : b.support) (u : Kˣ),
      E.wordAut (CoxeterSystem.alternatingWord a c (braidLen b a c)) (E.lift γ u) =
        E.wordAut (CoxeterSystem.alternatingWord c a (braidLen b a c)) (E.lift γ u)) :
    SatisfiesBraidRelations (wsimple b) E.reflAut := by
  have := ChevalleyData.isTorsionFree_weight P
  apply satisfiesBraidRelations_of
  intro a c hac
  have key := E.eq_of_eq_on_lift hspan
    (φ := (E.wordAut (CoxeterSystem.alternatingWord a c (braidLen b a c))).toMonoidHom)
    (ψ := (E.wordAut (CoxeterSystem.alternatingWord c a (braidLen b a c))).toMonoidHom)
    (fun x => by
      change E.wordAut _ (E.incl x) = E.wordAut _ (E.incl x)
      rw [wordAut_incl, wordAut_incl])
    (fun γ u => h a c hac γ u)
  exact MulEquiv.ext fun z => DFunLike.congr_fun key z

/-! ### The torus part of Lemma 7.2(b) from an odd pairing -/

omit [Finite J] [P.IsReduced] in
theorem isPos_simple (i : b.support) : b.IsPos (i : J) :=
  RootPairing.Base.isPos_of_mem_support i.2

/-- If `σ β = α` for simple roots, then `θ_σ θ_β = θ_α θ_σ`. -/
theorem braidSection_mul_reflAut (hbraid : SatisfiesBraidRelations (wsimple b) E.reflAut)
    (σ : weylPerms b) {i j : b.support} (h : (σ : Equiv.Perm J) (j : J) = i) (z : E.H) :
    braidSection b E.reflAut σ (E.reflAut j z) = E.reflAut i (braidSection b E.reflAut σ z) := by
  have := ChevalleyData.isTorsionFree_weight P
  have hconj : σ * wsimple b j = wsimple b i * σ := by
    apply Subtype.ext
    have hW := (isWeylLike_of_mem b σ.2).conj (j : J)
    rw [h] at hW
    change (σ : Equiv.Perm J) * P.reflectionPerm (j : J) = P.reflectionPerm (i : J) * σ
    rw [← hW, inv_mul_cancel_right]
  have h1 := braidSection_mul_simple b hbraid σ j (by rw [h]; exact isPos_simple i)
  have h2 := braidSection_simple_mul b hbraid σ i (by
    rw [← h, Equiv.Perm.inv_def, Equiv.symm_apply_apply]; exact isPos_simple j)
  rw [hconj, h2] at h1
  have := congrArg (fun φ : MulAut E.H => φ z) h1
  simpa only [MulAut.mul_apply] using this.symm

/-- **The torus part of Matsumoto's Lemma 7.2(b)**: if the operators satisfy the braid
relations and the simple root `j` has an odd pairing with some simple coroot, then
`θ_σ(h̃_j(u)) = h̃_i(u)` whenever `σ j = i`. -/
theorem braidSection_lift_of_odd (hbraid : SatisfiesBraidRelations (wsimple b) E.reflAut)
    (σ : weylPerms b) {i j : b.support} (h : (σ : Equiv.Perm J) (j : J) = i)
    (hodd : ∃ d : b.support, Odd (P.pairing j d)) (u : Kˣ) :
    braidSection b E.reflAut σ (E.lift j u) = E.lift i u := by
  obtain ⟨d, k, hk⟩ := hodd
  obtain ⟨z, hz⟩ := E.proj_surjective
    (ChevalleyData.corootChar (P := P) (d : J) u⁻¹ *
      ChevalleyData.corootChar (P := P) (j : J) u⁻¹ ^ (-k))
  have hm : rootValue P (j : J) (E.proj z) = u⁻¹ := by
    rw [hz, rootValue_mul, rootValue_corootChar, hk, rootValue, MonoidHom.zpow_apply, ← rootValue,
      rootValue_corootChar, pairing_same, ← zpow_mul, ← zpow_add]
    have : (2 * k + 1 + 2 * -k : ℤ) = 1 := by ring
    rw [this, zpow_one]
  have key := E.braidSection_mul_reflAut hbraid σ h z
  have hm' : rootValue P (i : J) (E.proj (braidSection b E.reflAut σ z)) = u⁻¹ := by
    rw [braidSection_eq_wordAut, rootValue_proj_wordAut, wordPerm_reducedWord, ← h,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply, hm]
  rw [reflAut_apply, reflAut_apply, hm, hm', inv_inv, map_mul] at key
  exact mul_right_cancel key

end TorusExt

variable {b K A} in
/-- A `TorusCover` from a `TorusExt` whose operators satisfy the braid relations and the
torus part of Lemma 7.2(b). -/
def TorusExt.toTorusCover [Finite J] [P.IsReduced] (E : TorusExt.{u, v, w} b K A)
    (hbraid : SatisfiesBraidRelations (wsimple b) E.reflAut)
    (hT2 : ∀ (σ : weylPerms b) (i j : b.support), (σ : Equiv.Perm J) (j : J) = i →
      ∀ u, braidSection b E.reflAut σ (E.lift j u) = E.lift i u) :
    TorusCover.{u, v, w} b K A where
  H := E.H
  incl := E.incl
  incl_injective := E.incl_injective
  incl_comm := E.incl_comm
  proj := E.proj
  proj_surjective := E.proj_surjective
  proj_eq_one_iff := E.proj_eq_one_iff
  lift := E.lift
  proj_lift := E.proj_lift
  cocycle := E.cocycle
  lift_mul := E.lift_mul
  lift_comm := E.lift_comm
  refl := E.reflAut
  refl_apply := E.reflAut_apply
  braid := hbraid
  braidSection_lift := hT2

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
