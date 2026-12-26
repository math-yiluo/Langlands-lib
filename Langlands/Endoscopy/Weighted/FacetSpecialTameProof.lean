import Langlands.Endoscopy.Weighted.FacetHeightLawInputs
import Langlands.Endoscopy.Weighted.FacetSplitFlat
import Langlands.Endoscopy.Weighted.FacetApartmentDescent
import Langlands.Endoscopy.Weighted.FacetDenominatorProof
import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.Endoscopy.Weighted.FacetCoordinatesProof
import Langlands.Endoscopy.Weighted.FacetSpecialReduction
import Langlands.Endoscopy.Weighted.FacetGeometricWeights
import Langlands.Endoscopy.Weighted.FacetFixer
import Langlands.Endoscopy.Weighted.JointAction
import Langlands.GroupScheme.Rational.RelativeReflectionProperties
import Langlands.GroupScheme.Rational.RelativeTitsNondegeneracy
import Langlands.GroupScheme.Rational.GenericLieWeights
import Langlands.GroupScheme.Reductive.ProductTorusRootSubgroup

/-! # Tame root values at special positions

`specialTameStatement` proves `SpecialTameStatement`: at a special position of a realized
chart, every root value has denominator prime to the residue characteristic `p`.

Outline. The image `H` of the character action is a finite group of automorphisms of the
character lattice, of order prime to `p` by the rank bound (`not_dvd_card_of_lattice`).
Averaging the position over `H` gives an invariant linear form `u` with
`|H| v₀(a) ≡ u(a)` modulo rationals with denominators prime to `p` (the shifts are such
rationals by `denominatorStatement`). An integral multiple `M • u` is the weight function of
a cocharacter in the chart apartment (`Chart.Realizes.exists_inApartment`), hence the pairing
with a cocharacter `ν₀` of the special maximal split torus
(`Chart.InApartment.exists_cocharacter`). For a relative root `α`, a relative reflection
represented by a normalizing point acts on the torus like an element `g` of the fixer of the
position. A nonzero weight vector `X` of weight `α` and its image `g • X` of weight `-α` have
the same depth at `v₀`; computing both depths in chart coordinates shows that
`2 ⟨α, ν₀⟩ / M` has denominator prime to `p`. For `p = 2` the rank is zero and the statement
is trivial.
-/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

namespace SpecialTame

/-- A rational number is `p`-tame when its product with some natural number prime to `p`
is an integer. -/
def Tame (p : ℕ) (q : ℚ) : Prop :=
  ∃ e : ℕ, ¬ p ∣ e ∧ ∃ n : ℤ, q * e = n

variable {p : ℕ}

theorem tame_intCast (hp : p.Prime) (n : ℤ) : Tame p n :=
  ⟨1, hp.not_dvd_one, n, by simp⟩

theorem tame_zero (hp : p.Prime) : Tame p 0 := by
  simpa using tame_intCast hp 0

theorem Tame.add (hp : p.Prime) {q q' : ℚ} (h : Tame p q) (h' : Tame p q') :
    Tame p (q + q') := by
  obtain ⟨e, he, n, hn⟩ := h
  obtain ⟨e', he', n', hn'⟩ := h'
  refine ⟨e * e', fun hd => (hp.dvd_mul.mp hd).elim he he', n * e' + n' * e, ?_⟩
  push_cast
  linear_combination (e' : ℚ) * hn + (e : ℚ) * hn'

theorem Tame.neg {q : ℚ} (h : Tame p q) : Tame p (-q) := by
  obtain ⟨e, he, n, hn⟩ := h
  exact ⟨e, he, -n, by push_cast; linear_combination -hn⟩

theorem Tame.sub (hp : p.Prime) {q q' : ℚ} (h : Tame p q) (h' : Tame p q') :
    Tame p (q - q') := by
  simpa [sub_eq_add_neg] using h.add hp h'.neg

theorem Tame.natCast_mul (n : ℕ) {q : ℚ} (h : Tame p q) : Tame p (n * q) := by
  obtain ⟨e, he, m, hm⟩ := h
  exact ⟨e, he, n * m, by push_cast; linear_combination (n : ℚ) * hm⟩

theorem Tame.of_natCast_mul (hp : p.Prime) {k : ℕ} (hk : ¬ p ∣ k) {q : ℚ}
    (h : Tame p (k * q)) : Tame p q := by
  obtain ⟨e, he, n, hn⟩ := h
  refine ⟨k * e, fun hd => (hp.dvd_mul.mp hd).elim hk he, n, ?_⟩
  push_cast
  linear_combination hn

theorem Tame.sum (hp : p.Prime) {J : Type*} (s : Finset J) (f : J → ℚ)
    (h : ∀ i ∈ s, Tame p (f i)) : Tame p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tame_zero hp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Tame.not_dvd_den {q : ℚ} (h : Tame p q) : ¬ p ∣ q.den := by
  obtain ⟨e, he, n, hn⟩ := h
  have he0 : e ≠ 0 := by
    rintro rfl
    exact he (dvd_zero p)
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he0
  have hq : q = ((n : ℤ) : ℚ) / ((e : ℤ) : ℚ) := by
    rw [← hn]
    push_cast
    field_simp
  have hd : (q.den : ℤ) ∣ (e : ℤ) := by
    rw [hq, ← Rat.divInt_eq_div]
    exact Rat.den_dvd n e
  intro hp'
  exact he (hp'.trans (by exact_mod_cast hd))

/-- An integral multiple of a rational linear form on a lattice is integral. -/
theorem exists_int_multiple {X : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (u : X →ₗ[ℤ] ℚ) : ∃ M : ℕ, 0 < M ∧ ∃ w : X →ₗ[ℤ] ℤ, ∀ χ, (w χ : ℚ) = M * u χ := by
  classical
  let b := Module.finBasis ℤ X
  let M : ℕ := ∏ j, (u (b j)).den
  have hM : 0 < M := Finset.prod_pos fun j _ => (u (b j)).den_pos
  have hz : ∀ j, ∃ z : ℤ, (M : ℚ) * u (b j) = z := by
    intro j
    obtain ⟨c, hc⟩ : (u (b j)).den ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    refine ⟨c * (u (b j)).num, ?_⟩
    calc (M : ℚ) * u (b j) = c * (u (b j) * (u (b j)).den) := by
          rw [hc]; push_cast; ring
      _ = _ := by rw [Rat.mul_den_eq_num]; push_cast; ring
  choose z hz using hz
  refine ⟨M, hM, b.constr ℤ z, fun χ => ?_⟩
  have hext : (Int.castAddHom ℚ).toIntLinearMap ∘ₗ b.constr ℤ z = (M : ℤ) • u := by
    refine b.ext fun j => ?_
    simp [hz j]
  have := LinearMap.congr_fun hext χ
  simpa using this

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

/-- Averaging a position over the finite image of the character action gives an invariant
linear form whose values on the roots differ from `|H|` times the root values by sums of
shifts. -/
theorem exists_average (hp : p.Prime) (t : Transport R k) {v : ToralPoint D ℚ}
    (hv : t.Position v) (H : Subgroup (D.X ≃ₗ[ℤ] D.X)) (hH : (H : Set _) = Set.range t.weight)
    [Fintype H] (hshift : ∀ τ a, Tame p (t.shift τ a)) :
    ∃ u : D.X →ₗ[ℤ] ℚ, (∀ τ χ, u (t.weight τ χ) = u χ) ∧
      ∀ a : R, Tame p (Fintype.card H * v (D.datum.root a) - u (D.datum.root a)) := by
  classical
  have hmem : ∀ τ, t.weight τ ∈ H := fun τ => by
    have : t.weight τ ∈ (H : Set _) := hH ▸ Set.mem_range_self τ
    exact this
  have hpre : ∀ h : H, ∃ τ, t.weight τ = h := fun h => by
    have : (h : D.X ≃ₗ[ℤ] D.X) ∈ Set.range t.weight := hH ▸ h.2
    exact this
  choose τ hτ using hpre
  refine ⟨∑ h : H, v ∘ₗ (h : D.X ≃ₗ[ℤ] D.X).toLinearMap, fun σ χ => ?_, fun a => ?_⟩
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine Fintype.sum_equiv (Equiv.mulRight ⟨t.weight σ, hmem σ⟩) _ _ fun h => ?_
    rfl
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hterm : ∀ h : H, v ((h : D.X ≃ₗ[ℤ] D.X) (D.datum.root a)) =
        v (D.datum.root a) - t.shift (τ h) a := by
      intro h
      rw [← hτ h, t.root, ← hv (τ h) a]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have he : (Fintype.card H : ℚ) * v (D.datum.root a) -
        ((Fintype.card H : ℚ) * v (D.datum.root a) - ∑ h : H, t.shift (τ h) a) =
          ∑ h : H, t.shift (τ h) a := by ring
    rw [he]
    exact Tame.sum hp _ _ fun h _ => hshift _ _

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F

/-- The chart coordinates of the extension of a rational Lie vector are its tame
coordinates. -/
theorem expand_symm_extend (C : Chart R P) (f : C.Coordinates) (X : RationalLie.Space C.G) :
    C.expand.symm (lieKernelMapLinear C.G (Algebra.ofId F K) X) =
      (B.geometricPoint (f.coords X).1, fun a => ((f.coords X).2 a : K)) := by
  rw [LinearEquiv.symm_apply_eq]
  exact (f.spec X).symm

/-- The rational adjoint action is the base point adjoint action. -/
theorem smul_eq_basePointAdjoint (C : Chart R P) (g : rationalPoints C.G)
    (X : RationalLie.Space C.G) :
    g • X = basePointAdjoint (g : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ C.G.X) X := by
  have hcoeff : AffineWeil.sectionsCoeffEquiv F C.G g = C.G.constantPoint g _ := by
    change (ringTestSelfIso F).hom ≫ g = _
    unfold constantPoint
    congr 1
    apply Over.OverMorphism.ext
    change 𝟙 _ = Spec.map (𝟙 (CommRingCat.of F))
    simp
  change adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G g) X = _
  rw [hcoeff]

/-- A weight vector of a torus in the chart apartment has no toral coordinates when the
weight pairs nontrivially with a cocharacter, and its root coordinates are supported on
roots whose restrictions pair with the cocharacter like the weight. -/
theorem weight_coords (C : Chart R P) (f : C.Coordinates)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    {a : T.toGrp ⟶ C.G} (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : GeometricLie.Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    {β : characterLattice T} {X : RationalLie.Space C.G} (hX : X ∈ weightSpace a β)
    (ν : cocharacterLattice T) :
    (latticePairing T β ν ≠ 0 → (f.coords X).1 = 0) ∧
      ∀ c : R, (f.coords X).2 c ≠ 0 →
        latticePairing T (C.restrict ha hs (D.datum.root c)) ν = latticePairing T β ν := by
  have hX' : X ∈ weightSpace (CommGroupScheme.groupHom ν ≫ a)
      (Gm.powerHom (Spec (CommRingCat.of F)) (latticePairing T β ν)) := by
    have := weightSpace_le_comp ν a β hX
    rwa [latticePairing_apply, Gm.powerHom_gmEndEquiv]
  obtain ⟨h1, h2⟩ := (C.inApartment_restrict ha hs ν).weight_support hX'
  rw [expand_symm_extend C f X] at h1 h2
  refine ⟨fun hn => ?_, fun c hc => ?_⟩
  · ext χ
    have h := LinearMap.congr_fun (h1 hn) χ
    change ((f.coords X).1 χ : K) = 0 at h
    rw [LinearMap.zero_apply]
    simpa using h
  · by_contra hne
    have h := h2 c hne
    change ((f.coords X).2 c : K) = 0 at h
    exact hc (by simpa using h)

/-- A nonzero rational Lie vector without toral coordinates has a depth: a root
coordinate of least shifted valuation determines the lattices containing it. -/
theorem exists_depth (C : Chart R P) (f : C.Coordinates) (v : ToralPoint D ℚ)
    {X : RationalLie.Space C.G} (hX : X ≠ 0) (h1 : (f.coords X).1 = 0) :
    ∃ c : R, (f.coords X).2 c ≠ 0 ∧ ∃ q : ℚ, P.graded.val ((f.coords X).2 c) = q ∧
      ∀ d : ℚ, X ∈ f.lattice v d ↔ d ≤ q + v (D.datum.root c) := by
  classical
  have hsupp : ({c | (f.coords X).2 c ≠ 0} : Set R).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hcon
    have h2 : ∀ c, (f.coords X).2 c = 0 := fun c => by
      by_contra hc
      exact hcon c hc
    apply hX
    apply Lie.lieKernelMapLinear_base_injective F K C.G
    rw [map_zero, ← C.expand.apply_symm_apply (lieKernelMapLinear C.G (Algebra.ofId F K) X),
      expand_symm_extend C f X, ← map_zero C.expand]
    congr 1
    refine Prod.ext ?_ (funext fun c => ?_)
    · ext χ
      simp [h1]
    · simp [h2 c]
  have hq : ∀ c : R, ∃ q : ℚ, (f.coords X).2 c ≠ 0 → P.graded.val ((f.coords X).2 c) = q := by
    intro c
    by_cases hc : (f.coords X).2 c = 0
    · exact ⟨0, fun h => (h hc).elim⟩
    · obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp ((P.graded.val.ne_top_iff).mpr hc)
      exact ⟨q, fun _ => hq.symm⟩
  choose q hq using hq
  obtain ⟨c₀, hc₀, hmin⟩ := Set.exists_min_image _ (fun c => q c + v (D.datum.root c))
    (Set.toFinite _) hsupp
  refine ⟨c₀, hc₀, q c₀, hq c₀ hc₀, fun d => ?_⟩
  rw [f.mem_lattice]
  constructor
  · rintro ⟨-, h2⟩
    have h := h2 c₀
    rw [hq c₀ hc₀, rootDepth] at h
    have h' := WithTop.coe_le_coe.mp h
    linarith
  · intro hd
    refine ⟨fun χ => by simp [h1], fun c => ?_⟩
    by_cases hc : (f.coords X).2 c = 0
    · rw [hc, AddValuation.map_zero]
      exact le_top
    · rw [hq c hc, rootDepth]
      have := hmin c hc
      exact WithTop.coe_le_coe.mpr (by linarith)

/-- **Relative roots at a special position.** Let `u` be a linear form whose values on the
roots are congruent to `L` times the root values modulo tame rationals, and such that
`M • u` is the pairing of the restricted characters with a cocharacter `ν₀` of the special
torus. Then for every relative root `α`, the rational number `⟨α, ν₀⟩ / M` is tame. -/
theorem tame_relativeRoot (hp : p.Prime) (hp2 : p ≠ 2) (C : Chart R P) (f : C.Coordinates)
    {v : ToralPoint D ℚ}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    {a : T.toGrp ⟶ C.G} (hmax : IsMaximalSplitTorus a)
    (hsub : ∀ s : GeometricLie.Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    (hnorm : ∀ n : rationalPoints C.G,
      n ∈ Subgroup.normalizer ((rationalPoints.map a).range : Set (rationalPoints C.G)) →
      ∃ g ∈ C.reflectionGroup v, C.Fixes v g ∧ ∀ s : rationalPoints T.toGrp,
        n * rationalPoints.map a s * n⁻¹ = g * rationalPoints.map a s * g⁻¹)
    (hcoord : ∀ X c (s : ℚ), P.graded.val ((f.coords X).2 c) = s → Tame p s)
    {u : D.X →ₗ[ℤ] ℚ} {L : ℕ}
    (hu : ∀ c : R, Tame p (L * v (D.datum.root c) - u (D.datum.root c)))
    {M : ℕ} (hM : 0 < M) {ν₀ : cocharacterLattice T}
    (hw : ∀ χ, (M : ℚ) * u χ = latticePairing T (C.restrict hmax hsub χ) ν₀)
    {α : characterLattice T} (hα : α ∈ relativeRoots a) :
    Tame p ((latticePairing T α ν₀ : ℚ) / M) := by
  have hsplit := hmax.isSplitSubtorus
  have : Mono a.hom.hom.left := hsplit.mono
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  have hT := hsplit.1
  obtain ⟨hN, hZ⟩ := normalizerPointsInfiniteField F C.G C.redG T a hsplit
  have hroot : HasRelativeRootSystem a := relativeRootSystem F C.G C.redG T a hmax
  obtain ⟨wr, hwr⟩ := hroot.exists_isRelativeReflection hα
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective wr
  have hnα : weylAction a n α = -α := IsRelativeReflection.weylAction_apply_self a hT n hwr
  have hnN : (n : rationalPoints C.G) ∈
      Subgroup.normalizer ((rationalPoints.map a).range : Set (rationalPoints C.G)) := by
    exact (SetLike.ext_iff.mp hN _).mp n.2
  obtain ⟨g, -, hgfix, hconj⟩ := hnorm n hnN
  have hz : (n : rationalPoints C.G)⁻¹ * g ∈ centralizerPoints a := by
    rw [hZ, Subgroup.mem_centralizer_iff]
    intro y hy
    obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp hy
    have h := hconj s
    have hs' : rationalPoints.map a s = y := hs
    rw [hs'] at h
    calc y * ((n : rationalPoints C.G)⁻¹ * g)
        = (n : rationalPoints C.G)⁻¹ *
            ((n : rationalPoints C.G) * y * (n : rationalPoints C.G)⁻¹) * g := by group
      _ = (n : rationalPoints C.G)⁻¹ * (g * y * g⁻¹) * g := by rw [h]
      _ = (n : rationalPoints C.G)⁻¹ * g * y := by group
  have hgN : g ∈ normalizerPoints a := by
    have h : g = (n : rationalPoints C.G) * ((n : rationalPoints C.G)⁻¹ * g) := by group
    rw [h]
    exact (normalizerPoints a).mul_mem n.2 (centralizerPoints_le_normalizerPoints a hz)
  let g' : normalizerPoints a := ⟨g, hgN⟩
  have hgα : weylAction a g' α = -α := by
    have h1 : weylAction a (n⁻¹ * g') = 1 :=
      weylAction_eq_one_of_mem_centralizerPoints a hz
    have h2 : weylAction a g' = weylAction a n := by
      calc weylAction a g' = weylAction a (n * (n⁻¹ * g')) := by
            rw [mul_inv_cancel_left]
        _ = weylAction a n := by rw [map_mul, h1, mul_one]
    rw [h2, hnα]
  obtain ⟨X, hXα, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mem_relativeRoots.mp hα).2
  have hYα : g • X ∈ weightSpace a (-α) := by
    rw [smul_eq_basePointAdjoint, ← hgα, ← map_weightSpace_weylAction g' α]
    exact Submodule.mem_map_of_mem hXα
  have hfix : g ∈ C.fixer v := hgfix
  have hY0 : g • X ≠ 0 := by
    intro h
    apply hX0
    have h' := congrArg (g⁻¹ • ·) h
    simp only [inv_smul_smul] at h'
    rw [h', smul_eq_basePointAdjoint, map_zero]
  obtain ⟨ν₁, hν₁⟩ : ∃ ν₁, latticePairing T α ν₁ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact (mem_relativeRoots.mp hα).1 (RelativeRoot.eq_zero_of_latticePairing_eq_zero hT
      (s := Set.univ) Submodule.span_univ fun ν _ => hcon ν)
  have hX1 := (weight_coords C f hmax hsub hXα ν₁).1 hν₁
  have hY1 := (weight_coords C f hmax hsub hYα ν₁).1 (by
    rw [map_neg, LinearMap.neg_apply, neg_ne_zero]
    exact hν₁)
  obtain ⟨c, hc, q, hq, hdepth⟩ := exists_depth C f v hX0 hX1
  obtain ⟨c', hc', q', hq', hdepth'⟩ := exists_depth C f v hY0 hY1
  have hiff : ∀ d, X ∈ f.lattice v d ↔ g • X ∈ f.lattice v d := fun d =>
    ⟨f.smul_mem_lattice hfix, fun h => by simpa using f.smul_mem_lattice (inv_mem hfix) h⟩
  have heq : q + v (D.datum.root c) = q' + v (D.datum.root c') := by
    apply le_antisymm
    · exact (hdepth' _).mp ((hiff _).mp ((hdepth _).mpr le_rfl))
    · exact (hdepth _).mp ((hiff _).mpr ((hdepth' _).mpr le_rfl))
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hu_c : u (D.datum.root c) = (latticePairing T α ν₀ : ℚ) / M := by
    rw [eq_div_iff hM', mul_comm, hw, (weight_coords C f hmax hsub hXα ν₀).2 c hc]
  have hu_c' : u (D.datum.root c') = -((latticePairing T α ν₀ : ℚ) / M) := by
    rw [neg_div', eq_div_iff hM', mul_comm, hw, (weight_coords C f hmax hsub hYα ν₀).2 c' hc',
      map_neg, LinearMap.neg_apply, Int.cast_neg]
  have t1 : Tame p (L * (q + v (D.datum.root c)) - (latticePairing T α ν₀ : ℚ) / M) := by
    have h := ((hcoord X c q hq).natCast_mul L).add hp (hu c)
    rw [hu_c] at h
    convert h using 1
    ring
  have t2 : Tame p (L * (q' + v (D.datum.root c')) + (latticePairing T α ν₀ : ℚ) / M) := by
    have h := ((hcoord _ c' q' hq').natCast_mul L).add hp (hu c')
    rw [hu_c'] at h
    convert h using 1
    ring
  rw [heq] at t1
  have t3 : Tame p ((2 : ℕ) * ((latticePairing T α ν₀ : ℚ) / M)) := by
    have h := t2.sub hp t1
    convert h using 1
    push_cast
    ring
  refine Tame.of_natCast_mul hp (fun h2 => hp2 ?_) t3
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2

end SpecialTame

open SpecialTame in
/-- **Tame root values at special positions.** At a special position `v₀` of a chart realizing
a transport, under `WaldspurgerGood N p` with `rank X ≤ N`, every root value `v₀(a)` has
denominator prime to the residue characteristic `p`. -/
theorem specialTameStatement : SpecialTameStatement.{i,x,y,r,u} := by
  intro D I R k _ _ F _ _ _ _ A B P C W t v N hgood hrank _ ht hv hspecial c
  have hp : (ringChar k).Prime := hgood.1
  by_cases hp2 : ringChar k = 2
  · have hN : N = 0 := by
      have := hgood.2.1
      omega
    have hX : Module.finrank ℤ D.X = 0 := by omega
    have : Subsingleton D.X := Module.finrank_zero_iff.mp hX
    rw [Subsingleton.elim (D.datum.root c) 0, map_zero]
    simpa using hp.not_dvd_one
  obtain ⟨f⟩ := coordinatesStatement ht
  obtain ⟨e, -, hpe, hshift, -, hcoord⟩ := denominatorStatement ht f
  have tame_shift : ∀ τ a, Tame (ringChar k) (t.shift τ a) := fun τ a => by
    obtain ⟨n, hn⟩ := hshift τ a
    exact ⟨e, hpe, n, hn⟩
  have tame_coord : ∀ X a (s : ℚ), P.graded.val ((f.coords X).2 a) = s →
      Tame (ringChar k) s := fun X a s hs => by
    obtain ⟨n, hn⟩ := hcoord X a s hs
    exact ⟨e, hpe, n, hn⟩
  obtain ⟨H, hH, hfin⟩ := weightImageStatement ht
  let _ : Fintype H := Fintype.ofFinite H
  have hcard : ¬ ringChar k ∣ Fintype.card H := by
    rw [← Nat.card_eq_fintype_card]
    exact not_dvd_card_of_lattice hp (by have := hgood.2.1; omega) H.subtype
      Subtype.val_injective
  obtain ⟨u, hu_inv, hu_root⟩ := exists_average hp t hv H hH tame_shift
  obtain ⟨M, hM, w, hw⟩ := exists_int_multiple u
  have hw_inv : ∀ τ χ, w (t.weight τ χ) = w χ := fun τ χ => by
    have h := hw (t.weight τ χ)
    rw [hu_inv, ← hw χ] at h
    exact_mod_cast h
  obtain ⟨ψ, hψ⟩ := ht.exists_inApartment w hw_inv
  obtain ⟨T, hTa, a, hmax, hsub, hnorm⟩ := hspecial
  obtain ⟨ν₀, hν₀⟩ := hψ.exists_cocharacter hmax hsub
  have hwν : ∀ χ, w χ = latticePairing T (C.restrict hmax hsub χ) ν₀ := fun χ => by
    rw [← hν₀, latticeCopairing_apply]
  have hMu : ∀ χ, (M : ℚ) * u χ = latticePairing T (C.restrict hmax hsub χ) ν₀ := fun χ => by
    rw [← hw, hwν]
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  apply Tame.not_dvd_den
  apply Tame.of_natCast_mul hp hcard
  have htw : Tame (ringChar k) (u (D.datum.root c)) := by
    have hu : u (D.datum.root c) =
        (latticePairing T (C.restrict hmax hsub (D.datum.root c)) ν₀ : ℚ) / M := by
      rw [eq_div_iff hM', mul_comm, hMu]
    rw [hu]
    by_cases h0 : C.restrict hmax hsub (D.datum.root c) = 0
    · rw [h0, map_zero, LinearMap.zero_apply]
      simpa using tame_zero hp
    · exact tame_relativeRoot hp hp2 C f hmax hsub hnorm tame_coord hu_root hM hMu
        ((C.mem_relativeRoots_iff hmax hsub _).mpr ⟨h0, c, c.2, rfl⟩)
  simpa using (hu_root c).add hp htw

end Langlands.Endoscopy.Weighted.Facet
