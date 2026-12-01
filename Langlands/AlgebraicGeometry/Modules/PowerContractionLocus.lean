import Langlands.AlgebraicGeometry.Modules.PowerContractionKoszul
import Langlands.AlgebraicGeometry.Picard.PrimeDivisorEquations
import Mathlib.Topology.NoetherianSpace

/-!
# Nonvanishing loci of maps from tensor powers to the structure sheaf

Let `P` be a module sheaf on a scheme `X` and `g : Pᵃ ⟶ 𝒪_X`. For a frame `e` of `P` on an
open `W`, the germs of the coefficient `g(eᵃ)` at a point of `W` are determined up to a unit
(`associated_germ_coeff`). The nonvanishing locus `nonvanishing g` is the open set of points
where these germs are units (`mem_nonvanishing_iff`).

Let `X` be integral and let `h` have nonempty nonvanishing locus. If `X` is locally Noetherian
with factorial stalks, the local coefficients of `g` and `h` are relatively prime at every
point as soon as `g` does not vanish at any point of coheight one where `h` vanishes
(`isRelPrime_germ_coeff`). If `X` is a Noetherian space, there are only finitely many points
of coheight one where `h` vanishes (`finite_exceptional`). Both results need the nonempty
nonvanishing locus: for `h = 0` the first fails already for `g = 0` on `Spec` of a field, and
the second fails on the affine line over an algebraically closed field. The last two lemmas
compute nonvanishing loci of the pencil `g₁ - r • g₀`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Modules.PowerContraction

variable {X : Scheme.{u}} {P : X.Modules}

lemma coeff_smul {a : ℕ} (g : tensorPow P a ⟶ structureSheaf X) {W : X.Opens} (c : Γ(X, W))
    (e : Γ(P, W)) : coeff g (c • e) = c ^ a * coeff g e := by
  rw [coeff, powSection_smul, Scheme.Modules.Hom.app_smul]
  rfl

lemma coeff_sub_scalarHom {a : ℕ} (g g' : tensorPow P a ⟶ structureSheaf X) (r : Γ(X, ⊤))
    {W : X.Opens} (e : Γ(P, W)) :
    coeff (g - scalarHom r g') e = coeff g e - restrictScalar W r * coeff g' e := by
  rw [coeff, Scheme.Modules.Hom.sub_app]
  change g.app W (powSection e a) - restrictScalar W r • g'.app W (powSection e a) = _
  rfl

/-- Two frames on the same open differ by a unit. -/
lemma exists_isUnit_smul_of_isFrameOn {W : X.Opens} {e e' : Γ(P, W)}
    (he : Scheme.Modules.IsFrameOn e W) (he' : Scheme.Modules.IsFrameOn e' W) :
    ∃ c : Γ(X, W), IsUnit c ∧ e' = c • e := by
  obtain ⟨c, hc⟩ := (isFrameOn_bijective he).2 e'
  obtain ⟨c', hc'⟩ := (isFrameOn_bijective he').2 e
  simp only at hc hc'
  refine ⟨c, ?_, hc.symm⟩
  have h : (c' * c) • e = (1 : Γ(X, W)) • e := by rw [mul_smul, hc, hc', one_smul]
  have h1 : c' * c = 1 := (isFrameOn_bijective he).1 h
  exact IsUnit.of_mul_eq_one c' (by rw [mul_comm]; exact h1)

/-- The germs at a point of the coefficients of `g` on two frames are associated. -/
lemma associated_germ_coeff {a : ℕ} (g : tensorPow P a ⟶ structureSheaf X) {W W' : X.Opens}
    {e : Γ(P, W)} {e' : Γ(P, W')} (he : Scheme.Modules.IsFrameOn e W)
    (he' : Scheme.Modules.IsFrameOn e' W') {x : X} (hx : x ∈ W) (hx' : x ∈ W') :
    Associated (X.presheaf.germ W x hx (coeff g e)) (X.presheaf.germ W' x hx' (coeff g e')) := by
  have hxV : x ∈ W ⊓ W' := ⟨hx, hx'⟩
  obtain ⟨c, hc, hce⟩ := exists_isUnit_smul_of_isFrameOn
    (isFrameOn_res he (inf_le_left : W ⊓ W' ≤ W)) (isFrameOn_res he' (inf_le_right : W ⊓ W' ≤ W'))
  have h1 : X.presheaf.germ W x hx (coeff g e) = X.presheaf.germ (W ⊓ W') x hxV
      (coeff g (P.presheaf.map (homOfLE (inf_le_left : W ⊓ W' ≤ W)).op e)) := by
    rw [coeff_res, X.presheaf.germ_res_apply]
  have h2 : X.presheaf.germ W' x hx' (coeff g e') = X.presheaf.germ (W ⊓ W') x hxV
      (coeff g (P.presheaf.map (homOfLE (inf_le_right : W ⊓ W' ≤ W')).op e')) := by
    rw [coeff_res, X.presheaf.germ_res_apply]
  rw [h1, h2, hce, coeff_smul, map_mul, map_pow]
  exact (associated_unit_mul_left _ _ ((hc.map (X.presheaf.germ (W ⊓ W') x hxV).hom).pow a)).symm

/-- The nonvanishing locus of `g : Pᵃ ⟶ 𝒪_X`: the union of the basic opens of the
coefficients `g(eᵃ)` over all frames `e` of `P`. -/
def nonvanishing {a : ℕ} (g : tensorPow P a ⟶ structureSheaf X) : X.Opens :=
  ⨆ (W : X.Opens) (e : {e : Γ(P, W) // Scheme.Modules.IsFrameOn e W}), X.basicOpen (coeff g e.1)

/-- A point of the domain of a frame `e` lies in the nonvanishing locus of `g` iff the germ of
`g(eᵃ)` there is a unit. -/
lemma mem_nonvanishing_iff {a : ℕ} (g : tensorPow P a ⟶ structureSheaf X) {W : X.Opens}
    {e : Γ(P, W)} (he : Scheme.Modules.IsFrameOn e W) {x : X} (hx : x ∈ W) :
    x ∈ nonvanishing g ↔ IsUnit (X.presheaf.germ W x hx (coeff g e)) := by
  rw [← Scheme.mem_basicOpen X (coeff g e) x hx]
  constructor
  · intro h
    obtain ⟨W', h⟩ := TopologicalSpace.Opens.mem_iSup.1 h
    obtain ⟨⟨e', he'⟩, h⟩ := TopologicalSpace.Opens.mem_iSup.1 h
    have hx' : x ∈ W' := X.basicOpen_le _ h
    rw [Scheme.mem_basicOpen X _ x hx'] at h
    rw [Scheme.mem_basicOpen X _ x hx]
    exact (associated_germ_coeff g he he' hx hx').isUnit_iff.2 h
  · intro h
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨W, TopologicalSpace.Opens.mem_iSup.2 ⟨⟨e, he⟩, h⟩⟩

/-- If `g₁` does not vanish at `y` and `g₀` vanishes there, no member `g₁ - r • g₀` of the
pencil vanishes at `y`. -/
lemma mem_nonvanishing_sub_of_not_mem
    (hP : ∀ x : X, ∃ (W : X.Opens) (e : Γ(P, W)), x ∈ W ∧ Scheme.Modules.IsFrameOn e W)
    {a : ℕ} (g₀ g₁ : tensorPow P a ⟶ structureSheaf X) (r : Γ(X, ⊤)) {y : X}
    (hy₁ : y ∈ nonvanishing g₁) (hy₀ : y ∉ nonvanishing g₀) :
    y ∈ nonvanishing (g₁ - scalarHom r g₀) := by
  obtain ⟨W, e, hyW, he⟩ := hP y
  rw [mem_nonvanishing_iff _ he hyW] at hy₁ hy₀ ⊢
  rw [coeff_sub_scalarHom, map_sub, map_mul]
  by_contra hu
  have h₀ : X.presheaf.germ W y hyW (restrictScalar W r) * X.presheaf.germ W y hyW (coeff g₀ e) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk y) :=
    Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 hy₀)
  have h₁ := (IsLocalRing.maximalIdeal (X.presheaf.stalk y)).add_mem
    ((IsLocalRing.mem_maximalIdeal _).2 hu) h₀
  rw [sub_add_cancel] at h₁
  exact (IsLocalRing.mem_maximalIdeal _).1 h₁ hy₁

/-- Let `ζ ⤳ z` with `ζ` in the nonvanishing locus of `g₁` and `z` in that of `g₀` but not in
that of `g₁`. If `r` is zero or a unit, then `ζ` lies in the nonvanishing locus of
`g₁ - r • g₀`. -/
lemma mem_nonvanishing_sub_of_specializes
    (hP : ∀ x : X, ∃ (W : X.Opens) (e : Γ(P, W)), x ∈ W ∧ Scheme.Modules.IsFrameOn e W)
    {a : ℕ} (g₀ g₁ : tensorPow P a ⟶ structureSheaf X) (r : Γ(X, ⊤)) (hr : r = 0 ∨ IsUnit r)
    {ζ z : X} (hζz : ζ ⤳ z) (hζ : ζ ∈ nonvanishing g₁) (hz₁ : z ∉ nonvanishing g₁)
    (hz₀ : z ∈ nonvanishing g₀) :
    ζ ∈ nonvanishing (g₁ - scalarHom r g₀) := by
  obtain ⟨W, e, hzW, he⟩ := hP z
  have hζW : ζ ∈ W := hζz.mem_open W.isOpen hzW
  rcases hr with rfl | hr
  · rw [mem_nonvanishing_iff _ he hζW, coeff_sub_scalarHom, map_zero, zero_mul, sub_zero,
      ← mem_nonvanishing_iff _ he hζW]
    exact hζ
  · by_contra hζ'
    have hz' : z ∉ nonvanishing (g₁ - scalarHom r g₀) :=
      fun hz => hζ' (hζz.mem_open (nonvanishing _).isOpen hz)
    rw [mem_nonvanishing_iff _ he hzW, coeff_sub_scalarHom, map_sub, map_mul] at hz'
    rw [mem_nonvanishing_iff _ he hzW] at hz₁ hz₀
    have hR : IsUnit (X.presheaf.germ W z hzW (restrictScalar W r)) :=
      (hr.map (restrictScalar W)).map (X.presheaf.germ W z hzW).hom
    have h₁ := (IsLocalRing.maximalIdeal (X.presheaf.stalk z)).sub_mem
      ((IsLocalRing.mem_maximalIdeal _).2 hz₁) ((IsLocalRing.mem_maximalIdeal _).2 hz')
    rw [sub_sub_cancel] at h₁
    exact (IsLocalRing.mem_maximalIdeal _).1 h₁ (hR.mul hz₀)

section Integral

variable [IsIntegral X]

/-- On an integral scheme, a coefficient of a map with nonempty nonvanishing locus has
nonzero germs. -/
lemma germ_coeff_ne_zero {b : ℕ} (h : tensorPow P b ⟶ structureSheaf X)
    (hne : (nonvanishing h : Set X).Nonempty) {W : X.Opens} {e : Γ(P, W)}
    (he : Scheme.Modules.IsFrameOn e W) {x : X} (hx : x ∈ W) :
    X.presheaf.germ W x hx (coeff h e) ≠ 0 := by
  intro h0
  rw [← map_zero (X.presheaf.germ W x hx).hom] at h0
  have hc : coeff h e = 0 := germ_injective_of_isIntegral X x hx h0
  obtain ⟨y, hyW, hyD⟩ : ((W : Set X) ∩ nonvanishing h).Nonempty :=
    nonempty_preirreducible_inter W.isOpen (nonvanishing h).isOpen ⟨x, hx⟩ hne
  have hy := (mem_nonvanishing_iff h he hyW).1 hyD
  rw [hc, map_zero] at hy
  exact not_isUnit_zero hy

/-- **Relative primality from nonvanishing at coheight-one points.** On an integral locally
Noetherian scheme with factorial stalks, if `h` has nonempty nonvanishing locus and `g` does
not vanish at any point of coheight one at which `h` vanishes, then at every point the germs
of the local coefficients of `g` and `h` are relatively prime. -/
theorem isRelPrime_germ_coeff [IsLocallyNoetherian X]
    (hUFD : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {a b : ℕ} (g : tensorPow P a ⟶ structureSheaf X) (h : tensorPow P b ⟶ structureSheaf X)
    (hne : (nonvanishing h : Set X).Nonempty)
    (hgh : ∀ ζ : X, Order.coheight ζ = 1 → ζ ∉ nonvanishing h → ζ ∈ nonvanishing g)
    (W : X.Opens) (e : Γ(P, W)) (he : Scheme.Modules.IsFrameOn e W) (x : X) (hx : x ∈ W) :
    IsRelPrime (X.presheaf.germ W x hx (coeff g e)) (X.presheaf.germ W x hx (coeff h e)) := by
  have := hUFD x
  have hH := germ_coeff_ne_zero h hne he hx
  refine ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hH).2 fun π hπH hπG hπ => ?_).symm
  obtain ⟨ζ, hζx, hζ, hiff⟩ := Picard.PrimeDivisor.exists_primeGermPoint x π hπ
  have hζW : ζ ∈ W := hζx.mem_open W.isOpen hx
  have h1 : ζ ∉ nonvanishing h := by
    rw [mem_nonvanishing_iff h he hζW, ← Scheme.mem_basicOpen X _ ζ hζW, hiff W hx]
    exact not_not.2 hπH
  have h2 := hgh ζ hζ h1
  rw [mem_nonvanishing_iff g he hζW, ← Scheme.mem_basicOpen X _ ζ hζW, hiff W hx] at h2
  exact h2 hπG

/-- On a Noetherian integral scheme, a map with nonempty nonvanishing locus vanishes at only
finitely many points of coheight one: each of them is the generic point of an irreducible
component of the complement of the nonvanishing locus. -/
theorem finite_exceptional [NoetherianSpace X] {b : ℕ} (h : tensorPow P b ⟶ structureSheaf X)
    (hne : (nonvanishing h : Set X).Nonempty) :
    {ζ : X | Order.coheight ζ = 1 ∧ ζ ∉ nonvanishing h}.Finite := by
  classical
  obtain ⟨S, hS, hZ⟩ := NoetherianSpace.exists_finset_irreducible
    (⟨(nonvanishing h : Set X)ᶜ, (nonvanishing h).isOpen.isClosed_compl⟩ : Closeds X)
  let gp : Closeds X → X := fun k =>
    if hk : IsIrreducible (k : Set X) then hk.genericPoint else hne.some
  refine (S.finite_toSet.image gp).subset ?_
  rintro ζ ⟨hζ1, hζD⟩
  have hζZ : ζ ∈ ((S.sup id : Closeds X) : Set X) := by
    rw [← hZ]
    exact hζD
  rw [Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion, Set.mem_iUnion₂] at hζZ
  obtain ⟨k, hkS, hζk⟩ := hζZ
  have hk : IsIrreducible (k : Set X) := hS ⟨k, hkS⟩
  refine ⟨k, hkS, ?_⟩
  simp only [gp, hk, ↓reduceDIte]
  have hgen := hk.isGenericPoint_genericPoint k.isClosed
  have hspec : hk.genericPoint ⤳ ζ := hgen.specializes hζk
  have hkZ : (k : Set X) ⊆ (nonvanishing h : Set X)ᶜ := by
    have hle : k ≤ S.sup id := Finset.le_sup (f := id) hkS
    rw [← hZ] at hle
    exact hle
  by_contra hne'
  have hlt : ζ < hk.genericPoint :=
    lt_of_le_not_ge hspec fun h' => hne' (hspec.antisymm h').eq
  have hcoh := Order.coheight_add_one_le hlt
  rw [hζ1] at hcoh
  have hmax : IsMax hk.genericPoint := by
    rw [← Order.coheight_eq_zero]
    by_contra h0
    have h1 : 1 ≤ Order.coheight hk.genericPoint := Order.one_le_iff_ne_zero.2 h0
    have h2 : (1 : ℕ∞) + 1 ≤ 1 := (add_le_add h1 le_rfl).trans hcoh
    exact absurd h2 (by decide)
  have hξ : genericPoint X ⤳ hk.genericPoint := (genericPoint_spec X).specializes trivial
  have hξ' : hk.genericPoint ⤳ genericPoint X := hmax hξ
  have hmem : genericPoint X ∈ (nonvanishing h : Set X)ᶜ :=
    hξ'.mem_closed (nonvanishing h).isOpen.isClosed_compl (hkZ hgen.mem)
  exact hmem (((genericPoint_spec X).mem_open_set_iff (nonvanishing h).isOpen).2
    (by simpa using hne))

end Integral

end Langlands.AlgebraicGeometry.Modules.PowerContraction
