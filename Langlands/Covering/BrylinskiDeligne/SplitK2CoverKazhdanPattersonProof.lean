import Langlands.Covering.BrylinskiDeligne.SplitK2CoverKazhdanPatterson
import Langlands.Covering.KazhdanPatterson.KPRecognition

/-! # The push-out of a `K₂` cover of `GL_r` with a Kazhdan–Patterson form

This module proves `SplitK2Cover.KazhdanPattersonPushoutEquivStatement`: for a split pinning of
`GL_r` in diagonal coordinates, the push-out along a Steinberg symbol of a cover of `GL_r(k)` by
`K₂(k)` whose quadratic form is the Kazhdan–Patterson form `Q_c` is isomorphic to the extension
of `KazhdanPatterson.steinbergKPCocycle`. The proof checks the hypotheses of the recognition
theorem `KazhdanPatterson.exists_mulEquiv_steinbergKPCocycle` on the torus part of the cover.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open scoped CategoryTheory.MonObj commutatorElement

set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly
open KazhdanPatterson (TypeARoot typeASteinbergProjection TypeASteinbergGroup
  typeASteinbergDefect steinbergKPCocycle)
open Langlands.GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] Langlands.trivialCoefficientAction

private local instance {k : Type u} [Field k] {r : ℕ} :
    IsAffineHom (GeneralLinear.groupScheme (Fin r) (CommRingCat.of k)).X.hom :=
  GeneralLinear.isAffineHom_groupScheme (Fin r) (CommRingCat.of k)

/-- The Kazhdan–Patterson form takes the value `c` at a standard basis vector. -/
theorem kazhdanPattersonForm_single {r : ℕ} (c : ℤ) (a : Fin r) :
    Dual.kazhdanPattersonForm r c (Pi.single a 1) = c := by
  have h := Dual.two_mul_kazhdanPattersonForm (r := r) (c := c) (Pi.single a 1)
  have hs : ∑ i, (Pi.single a (1 : ℤ) : Fin r → ℤ) i = 1 := by simp
  have hq : ∑ i, (Pi.single a (1 : ℤ) : Fin r → ℤ) i ^ 2 = 1 := by
    simp [Pi.single_apply]
  rw [hs, hq] at h
  linarith

/-- The polarization of the Kazhdan–Patterson form is `-1` at `(e_a, e_a - e_b)` for `a ≠ b`. -/
theorem polarization_kazhdanPattersonForm_single_sub {r : ℕ} (c : ℤ) {a b : Fin r}
    (hab : a ≠ b) :
    polarization (Dual.kazhdanPattersonForm r c) (Pi.single a 1)
      (Pi.single a 1 - Pi.single b 1) = -1 := by
  change (Dual.kazhdanPattersonForm r c).polarBilin _ _ = _
  rw [Dual.polarBilin_kazhdanPattersonForm]
  have h1 : ∑ i, (Pi.single a (1 : ℤ) - Pi.single b 1 : Fin r → ℤ) i = 0 := by
    simp [Finset.sum_sub_distrib]
  have h2 : ∑ i, (Pi.single a (1 : ℤ) : Fin r → ℤ) i *
      (Pi.single a (1 : ℤ) - Pi.single b 1 : Fin r → ℤ) i = 1 := by
    simp [Pi.single_apply, ite_mul, hab]
  rw [h1, h2]
  ring

section Diagonal

variable {k : Type u} [Field k] {r : ℕ}
  {p : SplitPinning (GeneralLinear.groupScheme (Fin r) (CommRingCat.of k))}
  {e : cocharacterLattice p.torus ≃+ (Fin r → ℤ)}

/-- In diagonal coordinates the cocharacter point `y(x)` is `diag(x^{e(y)_i})`. -/
theorem rationalPointsEquiv_cocharacterPoint (he : GeneralLinear.IsDiagonalCoordinates p e)
    (y : cocharacterLattice p.torus) (x : kˣ) :
    GeneralLinear.rationalPointsEquiv r (CommRingCat.of k)
        (rationalPoints.map p.inclusion (TorusSymbol.cocharacterPoint y x)) =
      diagonalUnits (F := k) (fun i => x ^ e y i) := by
  apply Units.ext
  exact he.1 y x

end Diagonal

/-- A central extension of the trivial group `GL_0(k)` is its coefficient group. -/
private theorem exists_mulEquiv_steinbergKPCocycle_zero {k : Type u} [Field k] {A : Type u}
    [CommGroup A] {W : Type*} [Group W] (j₀ : A →* W) (hj₀ : Function.Injective j₀)
    (q : W →* Langlands.GeneralLinear 0 k) (hrange : j₀.range = q.ker)
    (hc : (typeASteinbergProjection 0 k).ker ≤ Subgroup.center (TypeASteinbergGroup 0 k))
    (ρ : (typeASteinbergProjection 0 k).ker →* A) (n : ℕ) (hn : (n : k) ≠ 0)
    (hA : ∀ a : A, a ^ n = 1) (H : kˣ →* kˣ →* A) (c : ℤ) :
    ∃ Φ : W ≃* (steinbergKPCocycle (r := 0) hc ρ n hn hA H c).Extension,
      (∀ a, Φ (j₀ a) = NormalizedTwoCocycle.Extension.inl _ a) ∧
        ∀ w, NormalizedTwoCocycle.Extension.projection _ (Φ w) = q w := by
  have htriv (g : Langlands.GeneralLinear 0 k) : g = 1 := Units.ext (Subsingleton.elim _ _)
  let σ := steinbergKPCocycle (r := 0) hc ρ n hn hA H c
  have hj₀bij : Function.Bijective j₀ := by
    refine ⟨hj₀, fun w => ?_⟩
    have hw : w ∈ q.ker := MonoidHom.mem_ker.mpr (htriv _)
    rw [← hrange] at hw
    exact hw
  have hinlbij : Function.Bijective (NormalizedTwoCocycle.Extension.inl σ) := by
    refine ⟨NormalizedTwoCocycle.Extension.inl_injective σ, fun z => ?_⟩
    have hz : z ∈ (NormalizedTwoCocycle.Extension.projection σ).ker :=
      MonoidHom.mem_ker.mpr (htriv _)
    rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hz
    exact hz
  refine ⟨(MulEquiv.ofBijective j₀ hj₀bij).symm.trans (MulEquiv.ofBijective _ hinlbij),
    fun a => ?_, fun w => (htriv _).trans (htriv _).symm⟩
  change NormalizedTwoCocycle.Extension.inl σ ((MulEquiv.ofBijective j₀ hj₀bij).symm
    (MulEquiv.ofBijective j₀ hj₀bij a)) = _
  rw [MulEquiv.symm_apply_apply]

section Pushout

variable {k : Type u} [Field k] {r : ℕ}
  {p : SplitPinning (GeneralLinear.groupScheme (Fin r) (CommRingCat.of k))}
  {e : cocharacterLattice p.torus ≃+ (Fin r → ℤ)}
  {D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom C.X.hom]
  {d : D ⟶ GeneralLinear.groupScheme (Fin r) (CommRingCat.of k)} {π : C ⟶ D}
  {h : IsSimplyConnectedDerivedCover d π} {q : p.DerivedCoverPinning d π h}
  {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)
  {A : Type u} [CommGroup A] (s : SteinbergSymbol k A)

/-- The lift of the cocharacter point `y(x)` to the push-out through the torus part. -/
def cocharacterLift (y : cocharacterLattice p.torus) (x : kˣ) : SplitK2CoverPushout.Cover S s :=
  SplitK2CoverPushout.torusLift S s
    (TorusSymbol.sectionMap p.isSplitTorus δ.bisector.form s.toPairing
      (TorusSymbol.cocharacterPoint y x))

theorem rightHom_cocharacterLift (he : GeneralLinear.IsDiagonalCoordinates p e)
    (y : cocharacterLattice p.torus) (x : kˣ) :
    GeneralLinear.rationalPointsEquiv r (CommRingCat.of k)
        ((SplitK2CoverPushout.extension S s).rightHom (cocharacterLift S s y x)) =
      diagonalUnits (F := k) (fun i => x ^ e y i) := by
  rw [cocharacterLift, SplitK2CoverPushout.rightHom_torusLift]
  exact rationalPointsEquiv_cocharacterPoint he y x

/-- The lifts of the points of one cocharacter multiply by the tensor symbol `s(x, x')^{D(y, y)}`. -/
theorem cocharacterLift_mul (y : cocharacterLattice p.torus) (x x' : kˣ) :
    cocharacterLift S s y x * cocharacterLift S s y x' =
      (SplitK2CoverPushout.extension S s).inl (s x x' ^ δ.bisector.form y y) *
        cocharacterLift S s y (x * x') := by
  rw [cocharacterLift, cocharacterLift, cocharacterLift, ← map_mul, TorusSymbol.sectionMap_mul,
    map_mul, SplitK2CoverPushout.torusLift_inclusion, TorusSymbol.symbol_cocharacterPoint,
    ← map_mul (TorusSymbol.cocharacterPoint y)]
  rfl

/-- The commutator of the lifts of two cocharacter points is `s(x, x')^{D(y, z) + D(z, y)}`. -/
theorem cocharacterLift_commutator (y z : cocharacterLattice p.torus) (x x' : kˣ) :
    cocharacterLift S s y x * cocharacterLift S s z x' * (cocharacterLift S s y x)⁻¹ *
        (cocharacterLift S s z x')⁻¹ =
      (SplitK2CoverPushout.extension S s).inl
        (s x x' ^ (δ.bisector.form y z + δ.bisector.form z y)) := by
  have hswap (a b : kˣ) : s.toPairing b a = (s.toPairing a b)⁻¹ :=
    eq_inv_of_mul_eq_one_left (s.mul_swap b a)
  have hc := TorusSymbol.commutator_cocharacterPoint p.isSplitTorus δ.bisector.form s.toPairing
    hswap y z x x' _ _ (TorusSymbol.projection_sectionMap _ _ _ _)
    (TorusSymbol.projection_sectionMap _ _ _ _)
  rw [cocharacterLift, cocharacterLift, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
    ← commutatorElement_def, hc, SplitK2CoverPushout.torusLift_inclusion]
  rfl

/-- The projection of the push-out to `GL_r(k)`. -/
def pushoutProjection : SplitK2CoverPushout.Cover S s →* Langlands.GeneralLinear r k :=
  (GeneralLinear.rationalPointsEquiv r (CommRingCat.of k)).toMonoidHom.comp
    (SplitK2CoverPushout.extension S s).rightHom

theorem pushoutProjection_surjective : Function.Surjective (pushoutProjection S s) :=
  (GeneralLinear.rationalPointsEquiv r (CommRingCat.of k)).surjective.comp
    (SplitK2CoverPushout.extension S s).rightHom_surjective

theorem range_inl_eq_ker_pushoutProjection :
    (SplitK2CoverPushout.extension S s).inl.range = (pushoutProjection S s).ker := by
  rw [(SplitK2CoverPushout.extension S s).range_inl_eq_ker_rightHom]
  ext w
  simp only [MonoidHom.mem_ker, pushoutProjection, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
  exact (map_eq_one_iff _ (GeneralLinear.rationalPointsEquiv r (CommRingCat.of k)).injective).symm

/-- **The push-out with a Kazhdan–Patterson form is the Kazhdan–Patterson cover.** -/
theorem exists_mulEquiv_steinbergKPCocycle_pushout (he : GeneralLinear.IsDiagonalCoordinates p e)
    (c : ℤ) (hQ : ∀ y, Q.form y = Dual.kazhdanPattersonForm r c (e y))
    (n : ℕ) (hn : (n : k) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (hc : (typeASteinbergProjection r k).ker ≤ Subgroup.center (TypeASteinbergGroup r k))
    (ρ : (typeASteinbergProjection r k).ker →* A)
    (hρ : ∀ (i : Fin r) (x y : kˣ),
      ρ (typeASteinbergDefect (TypeARoot.simple i) x y) = (s x y)⁻¹) :
    ∃ Φ : SplitK2CoverPushout.Cover S s ≃*
        (steinbergKPCocycle hc ρ n hn hA s.toPairing c).Extension,
      (∀ a : A, Φ ((SplitK2CoverPushout.extension S s).inl a) =
        NormalizedTwoCocycle.Extension.inl _ a) ∧
      ∀ z, NormalizedTwoCocycle.Extension.projection _ (Φ z) = pushoutProjection S s z := by
  obtain _ | m := r
  · exact exists_mulEquiv_steinbergKPCocycle_zero _ (SplitK2CoverPushout.extension S s).inl_injective
      _ (range_inl_eq_ker_pushoutProjection S s) hc ρ n hn hA s.toPairing c
  let y₀ : cocharacterLattice p.torus := e.symm (Pi.single 0 1)
  have he₀ : e y₀ = Pi.single 0 1 := e.apply_symm_apply _
  have hD₀ : δ.bisector.form y₀ y₀ = c := by
    rw [δ.bisector.diagonal, hQ, he₀, kazhdanPattersonForm_single]
  refine KazhdanPatterson.exists_mulEquiv_steinbergKPCocycle
    (SplitK2CoverPushout.extension S s).inl (SplitK2CoverPushout.extension S s).inl_injective
    (pushoutProjection S s) (pushoutProjection_surjective S s)
    (range_inl_eq_ker_pushoutProjection S s)
    (fun a => SplitK2CoverPushout.central S s ⟨a, rfl⟩) hc ρ n hn hA s.toPairing c hρ
    (fun x y => s.mul_swap x y) (cocharacterLift S s y₀) (fun x => ?_) (fun x y => ?_)
    (fun hm => ?_)
  · change GeneralLinear.rationalPointsEquiv _ _
      ((SplitK2CoverPushout.extension S s).rightHom _) = _
    rw [rightHom_cocharacterLift S s he, KazhdanPatterson.firstTorusLine_apply, he₀]
    congr 1
    funext i
    by_cases hi : i = 0
    · subst hi
      simp
    · simp [hi]
  · rw [cocharacterLift_mul, hD₀]
    rfl
  · obtain ⟨b, h0b⟩ : ∃ b : Fin (m + 1), (0 : Fin (m + 1)) ≠ b :=
      ⟨⟨1, by omega⟩, fun h => by simpa using congrArg Fin.val h⟩
    obtain ⟨j, hj⟩ := he.2.2 0 b h0b
    refine ⟨b, h0b, cocharacterLift S s (p.rootDatum.coroot j), fun x => ?_, fun v x => ?_⟩
    · change GeneralLinear.rationalPointsEquiv _ _
        ((SplitK2CoverPushout.extension S s).rightHom _) = _
      rw [rightHom_cocharacterLift S s he, hj]
      congr 1
      funext i
      by_cases hi0 : i = 0
      · subst hi0
        simp [h0b]
      · by_cases hib : i = b
        · subst hib
          simp [hi0]
        · simp [hi0, hib]
    · rw [cocharacterLift_commutator]
      have hpol : δ.bisector.form y₀ (p.rootDatum.coroot j) +
          δ.bisector.form (p.rootDatum.coroot j) y₀ = -1 := by
        have h1 := LinearMap.congr_fun₂ δ.bisector.polarization_eq y₀ (p.rootDatum.coroot j)
        rw [polarization_apply, hQ, hQ, hQ, map_add, he₀, hj] at h1
        rw [← polarization_kazhdanPattersonForm_single_sub c h0b, polarization_apply]
        have h2 : δ.bisector.form.flip y₀ (p.rootDatum.coroot j) =
            δ.bisector.form (p.rootDatum.coroot j) y₀ := rfl
        rw [LinearMap.add_apply, LinearMap.add_apply, h2] at h1
        exact h1.symm
      rw [hpol, zpow_neg_one, ← eq_inv_of_mul_eq_one_left (s.mul_swap x v)]
      rfl

end Pushout

/-- **Proof of `KazhdanPattersonPushoutEquivStatement`.** -/
theorem kazhdanPattersonPushoutEquiv : KazhdanPattersonPushoutEquivStatement.{u, v} := by
  intro k _ r p e he D C _ d π h q CD M Q c hQ δ E _ S A _ s n hn hA hc ρ hρ
  exact exists_mulEquiv_steinbergKPCocycle_pushout S s he c hQ n hn hA hc ρ hρ

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
