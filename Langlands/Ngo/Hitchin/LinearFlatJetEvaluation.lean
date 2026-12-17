import Langlands.Ngo.Hitchin.LinearJetInterpolation
import Langlands.AlgebraicGeometry.AffinePointGluing
import Langlands.AlgebraicGeometry.Modules.CoherentLineBundle
import Langlands.AlgebraicGeometry.Picard.TensorRankOneProof

/-!
# Flatness of simultaneous jet evaluation

For a linear coefficient family, a bound for simultaneous interpolation also
gives flatness over the space of jets. We extend interpolation from the field
to the coordinate ring of that space and lift the universal jet. The resulting
section and subtraction on the parameter scheme identify evaluation with a
base change of the fibre over the jet of the zero section. The chosen disc
coordinates need only give bijections on points of the truncated discs.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AlgebraicGeometry.AffinePoints
open Langlands.Scheme.Modules

namespace Langlands.Ngo.Hitchin.JetFlat

section Splitting

variable {K : Type u} [Field K] {A Y : Over (Spec (CommRingCat.of K))}

/-- A split map is flat if subtraction identifies equality of images with membership
in the zero fibre. This criterion does not require linear coordinates on the target. -/
theorem flat_of_sub (f : A ⟶ Y) (s : Y ⟶ A) (hs : s ≫ f = 𝟙 Y)
    (D : ∀ {T : Over (Spec (CommRingCat.of K))}, (T ⟶ A) → (T ⟶ A) → (T ⟶ A))
    (z : ∀ T : Over (Spec (CommRingCat.of K)), T ⟶ A)
    (hn : ∀ {T T'} (g : T' ⟶ T) (x y : T ⟶ A), g ≫ D x y = D (g ≫ x) (g ≫ y))
    (hz : ∀ {T T'} (g : T' ⟶ T), g ≫ z T = z T')
    (hi : ∀ {T} (x y : T ⟶ A), D x (D x y) = y)
    (hker : ∀ (R : Type u) [CommRing R] [Algebra K R] (x y : specOver R ⟶ A),
      D x y ≫ f = z _ ≫ f ↔ x ≫ f = y ≫ f) : Flat f.left := by
  have ker {T} (x y : T ⟶ A) : D x y ≫ f = z T ≫ f ↔ x ≫ f = y ≫ f := by
    constructor <;> intro h <;> apply over_hom_ext <;> intro R _ _ g
    · have hh := congrArg (g ≫ ·) h
      rw [← Category.assoc, ← Category.assoc, hn, hz, hker] at hh
      simpa only [Category.assoc] using hh
    · rw [← Category.assoc, ← Category.assoc, hn, hz, hker, Category.assoc,
        Category.assoc, h]
  let p := D (f ≫ s) (𝟙 A)
  have hp {T} (x : T ⟶ A) : x ≫ p = D ((x ≫ f) ≫ s) x := by
    rw [show p = D (f ≫ s) (𝟙 A) from rfl, hn, Category.comp_id, Category.assoc]
  have hpb : IsPullback p f f (z Y ≫ f) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · rw [← Category.assoc, hz, show p = D (f ≫ s) (𝟙 A) from rfl, ker,
        Category.assoc, hs, Category.comp_id, Category.id_comp]
    · intro T x y h h'
      rw [hp, hp, h'] at h
      simpa only [hi] using congrArg (D ((y ≫ f) ≫ s)) h
    · intro T a b h
      rw [← Category.assoc, hz] at h
      have h' : D (b ≫ s) a ≫ f = b := by
        have := (ker (b ≫ s) (D (b ≫ s) a)).mp (by rw [hi, h])
        simpa only [Category.assoc, hs, Category.comp_id] using this.symm
      exact ⟨D (b ≫ s) a, by rw [hp, h', hi], h'⟩
  let z₀ := z (Over.mk (𝟙 (Spec (CommRingCat.of K))))
  have he : (z Y ≫ f).left = Y.hom ≫ (z₀ ≫ f).left := by
    let g : Y ⟶ Over.mk (𝟙 _) := Over.homMk Y.hom (by simp)
    change _ = (g ≫ z₀ ≫ f).left
    rw [← Category.assoc, hz]
  have H : IsPullback p.left f.left f.left (Y.hom ≫ (z₀ ≫ f).left) := by
    rw [← he]
    exact hpb.map (Over.forget _)
  exact MorphismProperty.of_isPullback (P := @Flat)
    (H.of_right' (IsPullback.of_hasPullback f.left (z₀ ≫ f).left)) (by infer_instance)

end Splitting

abbrev sp (R : Type u) [CommRing R] := Spec (CommRingCat.of R)
abbrev sm {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) : sp S ⟶ sp R :=
  Spec.map (CommRingCat.ofHom φ)

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

theorem sm_comp (f : R →+* S) (g : S →+* T) : sm g ≫ sm f = sm (g.comp f) := by
  rw [sm, sm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section Truncated
open PowerSeries

/-- Coordinate ring of the disc of length `N` with coefficients in `R`. -/
abbrev Tr (R : Type u) [CommRing R] (N : ℕ) :=
  PowerSeries R ⧸ Ideal.span {(X : PowerSeries R) ^ N}

def q (R : Type u) [CommRing R] (N : ℕ) : PowerSeries R →+* Tr R N :=
  Ideal.Quotient.mk _

def incl (R : Type u) [CommRing R] (N : ℕ) : R →+* Tr R N := (q R N).comp C

variable {N : ℕ}

theorem q_eq (x y : PowerSeries R) : q R N x = q R N y ↔
    ∀ m : Fin N, coeff m.val x = coeff m.val y := by
  rw [q, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero, Fin.forall_iff]

/-- Change coefficients while keeping the formal parameter fixed. -/
def tm (φ : R →+* S) (N : ℕ) : Tr R N →+* Tr S N :=
  Ideal.Quotient.lift _ ((q S N).comp (PowerSeries.map φ)) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [RingHom.comp_apply, map_mul, map_pow, map_X, q, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    exact dvd_mul_right _ _)

@[simp] theorem tm_q (φ : R →+* S) (x : PowerSeries R) :
    tm φ N (q R N x) = q S N (PowerSeries.map φ x) := rfl

theorem tm_incl (φ : R →+* S) : (tm φ N).comp (incl R N) = (incl S N).comp φ := by
  ext x
  simp [incl]

theorem tm_comp (φ : R →+* S) (ψ : S →+* T) :
    (tm ψ N).comp (tm φ N) = tm (ψ.comp φ) N := by
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change tm ψ N (tm φ N (q R N a)) = tm (ψ.comp φ) N (q R N a)
  rw [tm_q, tm_q, tm_q, PowerSeries.map_comp, RingHom.comp_apply]

/-- The first `N` coefficients determine a truncated series and can be prescribed freely. -/
def coeffs (R : Type u) [CommRing R] (N : ℕ) : Tr R N ≃ (Fin N → R) where
  toFun := Quotient.lift (fun x : PowerSeries R => fun m : Fin N => coeff m.val x)
    (fun a b h => funext ((q_eq a b).mp (Quotient.sound h)))
  invFun w := q R N (PowerSeries.mk fun m => if h : m < N then w ⟨m,h⟩ else 0)
  left_inv := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply (q_eq _ a).mpr
    intro m
    rw [coeff_mk, dite_eq_left m.isLt]
    rfl
  right_inv := by
    intro w
    funext m
    change coeff m.val (PowerSeries.mk fun l => if h : l < N then w ⟨l,h⟩ else 0) = _
    rw [coeff_mk, dite_eq_left m.isLt]

@[simp] theorem coeffs_q (x : PowerSeries R) (m : Fin N) :
    coeffs R N (q R N x) m = coeff m.val x := rfl

theorem coeffs_tm (φ : R →+* S) (x : Tr R N) (m : Fin N) :
    coeffs S N (tm φ N x) m = φ (coeffs R N x m) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact coeff_map φ m.val a

theorem expansion (φ : R →+* S) (x : Tr S N) :
    x = ∑ m : Fin N, incl S N (coeffs S N x m) * tm φ N (q R N (X ^ m.val)) := by
  apply (coeffs S N).injective
  funext j
  simp only [incl, RingHom.comp_apply, tm_q, map_pow (PowerSeries.map φ), map_X,
    ← map_mul (q S N)]
  rw [← map_sum, coeffs_q, map_sum]
  simp [Fin.val_inj]

end Truncated

section Coordinates

variable {J : Type u}

abbrev aff (S : Type u) [CommRing S] (J : Type u) : Over (sp S) :=
  Over.mk (sm (MvPolynomial.C (σ := J)))

def coord (x : sp R ⟶ sp (MvPolynomial J S)) (j : J) : R :=
  (Spec.preimage x).hom (MvPolynomial.X j)

theorem coord_change (φ : R →+* T) (x : sp R ⟶ sp (MvPolynomial J S)) (j : J) :
    coord (sm φ ≫ x) j = φ (coord x j) := by
  unfold coord
  have h : Spec.preimage (sm φ ≫ x) = Spec.preimage x ≫ CommRingCat.ofHom φ := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage]
  rw [h]; rfl

def spaceEquiv (J : Type u) (φ : S →+* R) :
    (Over.mk (sm φ) ⟶ aff S J) ≃ (J → R) where
  toFun x := coord x.left
  invFun w := Over.homMk (sm (MvPolynomial.eval₂Hom φ w)) (by
    change sm _ ≫ sm _ = sm _
    rw [sm_comp]
    congr 1
    ext r
    simp)
  right_inv w := by
    funext j
    change (Spec.preimage (sm (MvPolynomial.eval₂Hom φ w))).hom (MvPolynomial.X j) = _
    rw [sm, Spec.preimage_map]
    simp
  left_inv x := by
    ext1
    change sm _ = x.left
    have hw : x.left ≫ sm (MvPolynomial.C (σ := J)) = sm φ := Over.w x
    have h : MvPolynomial.eval₂Hom φ (coord x.left) = (Spec.preimage x.left).hom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [MvPolynomial.eval₂Hom_C]
        have he : (Spec.preimage x.left).hom.comp MvPolynomial.C = φ := by
          suffices hh : sm ((Spec.preimage x.left).hom.comp MvPolynomial.C) = sm φ from
            congrArg CommRingCat.Hom.hom (Spec.map_injective hh)
          rw [← sm_comp, sm, CommRingCat.ofHom_hom, Spec.map_preimage, hw]
        exact (DFunLike.congr_fun he r).symm
      · intro j
        simp [coord]
    rw [h, sm, CommRingCat.ofHom_hom, Spec.map_preimage]

end Coordinates

variable {k K : Type u} [Field k] [Field K] {X : Over (sp k)} {C : Over X.left}
    {t : sp K ⟶ sp k} {N n : ℕ} {J : Type u}

abbrev powerTo (φ : K →+* R) (N : ℕ) := (q R N).comp (PowerSeries.map φ)

/-- The truncated disc over `R`, viewed as a scheme over the original curve. -/
abbrev test (δ : FormalDisc X t) (φ : K →+* R) (N : ℕ) : Over X.left :=
  Over.mk (sm (powerTo φ N) ≫ δ.toCurve)

/-- Read the coordinates of a section on the truncated disc using `τ`. -/
def discEquiv (δ : FormalDisc X t) (τ : DiscTrivialization C δ J) (φ : K →+* R)
    (N : ℕ) : (test δ φ N ⟶ C) ≃ (J → Tr R N) :=
  let i : (Over.pullback δ.toCurve).obj C ≅ aff (PowerSeries K) J :=
    Over.isoMk τ.iso τ.over
  ((Over.mapPullbackAdj δ.toCurve).homEquiv (Over.mk (sm (powerTo φ N))) C).trans
    ((Iso.homCongr (Iso.refl _) i).trans (spaceEquiv J (powerTo φ N)))

theorem discEquiv_apply (δ : FormalDisc X t) (τ : DiscTrivialization C δ J)
    (φ : K →+* R) (x : test δ φ N ⟶ C) :
    discEquiv δ τ φ N x = coord (pullback.lift x.left (sm (powerTo φ N))
      (show x.left ≫ C.hom = _ from Over.w x) ≫ τ.iso.hom) := by
  change coord (𝟙 _ ≫ _ ≫ _) = _
  rw [Category.id_comp, Adjunction.homEquiv_unit]
  simp only [Over.comp_left, Over.mapPullbackAdj_unit_app, Over.homMk_left,
    Over.pullback_map_left, Over.map_obj_hom, Over.mk_hom, Over.isoMk_hom_left]
  congr 2
  apply pullback.hom_ext <;> simp

theorem tm_powerTo {φ : K →+* R} {ψ : K →+* S} (ρ : R →+* S) (h : ρ.comp φ = ψ) :
    (tm ρ N).comp (powerTo φ N) = powerTo ψ N := by
  subst ψ
  apply RingHom.ext
  intro a
  rw [powerTo, powerTo, RingHom.comp_apply, RingHom.comp_apply, tm_q,
    RingHom.comp_apply, PowerSeries.map_comp, RingHom.comp_apply]

def testMap (δ : FormalDisc X t) {φ : K →+* R} {ψ : K →+* S}
    (ρ : R →+* S) (h : ρ.comp φ = ψ) (N : ℕ) : test δ ψ N ⟶ test δ φ N :=
  Over.homMk (sm (tm ρ N)) (by
    change sm _ ≫ sm _ ≫ _ = sm _ ≫ _
    rw [← Category.assoc, sm_comp, tm_powerTo ρ h])

theorem discEquiv_change (δ : FormalDisc X t) (τ : DiscTrivialization C δ J)
    {φ : K →+* R} {ψ : K →+* S} (ρ : R →+* S) (h : ρ.comp φ = ψ)
    (x : test δ φ N ⟶ C) (j : J) :
    discEquiv δ τ ψ N (testMap δ ρ h N ≫ x) j = tm ρ N (discEquiv δ τ φ N x j) := by
  rw [discEquiv_apply, discEquiv_apply, ← coord_change, ← Category.assoc (sm (tm ρ N))]
  congr 3
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]; rfl
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, sm_comp, tm_powerTo ρ h]

section Restriction

variable {σ : sp R ⟶ sp k} {σ' : sp S ⟶ sp k}

/-- The map to the base changed curve along which a parameter is restricted. -/
def toFamily (δ : FormalDisc X t) (φ : K →+* R) (hσ : sm φ ≫ t = σ) (N : ℕ) :
    test δ φ N ⟶ family X (Over.mk σ) := by
  have hδ : δ.toCurve ≫ X.hom = sm PowerSeries.C ≫ t := by
    have h : (family X (Over.mk t)).hom ≫ X.hom = projection X (Over.mk t) ≫ t :=
      pullback.condition.symm
    rw [FormalDisc.toCurve, Category.assoc, h, ← Category.assoc, δ.over]
  have h : sm (incl R N) ≫ σ = (test δ φ N).hom ≫ X.hom := by
    change _ = (sm (powerTo φ N) ≫ δ.toCurve) ≫ _
    rw [Category.assoc, hδ, ← hσ, ← Category.assoc, sm_comp, ← Category.assoc, sm_comp]
    have he : (incl R N).comp φ = (powerTo φ N).comp PowerSeries.C := by
      ext a
      simp [incl, powerTo]
    rw [he]
  exact Over.homMk (pullback.lift _ _ h) (pullback.lift_snd _ _ _)

theorem toFamily_change (δ : FormalDisc X t) {φ : K →+* R} {ψ : K →+* S}
    (hσ : sm φ ≫ t = σ) (hσ' : sm ψ ≫ t = σ') (ρ : R →+* S) (h : ρ.comp φ = ψ)
    (h' : sm ρ ≫ σ = σ') (N : ℕ) :
    testMap δ ρ h N ≫ toFamily δ φ hσ N = toFamily δ ψ hσ' N ≫
      (Over.pullback X.hom).map (Over.homMk (sm ρ) h' : Over.mk σ' ⟶ Over.mk σ) := by
  ext1
  apply pullback.hom_ext
  · simp only [Over.comp_left, Over.pullback_map_left, toFamily, testMap, Over.homMk_left,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [sm_comp, sm_comp, tm_incl]
  · exact (Over.w _).trans (Over.w _).symm

abbrev idx (n : ℕ) (J : Type u) (N : ℕ) := Fin n × (J × Fin N)

/-- Coefficients of all restrictions in the chosen coordinates, over any `K`-algebra. -/
def jetEquiv (δ : Fin n → FormalDisc X t) (τ : ∀ i, DiscTrivialization C (δ i) J)
    (φ : K →+* R) (N : ℕ) : (∀ i, test (δ i) φ N ⟶ C) ≃ (idx n J N → R) where
  toFun a p := coeffs R N (discEquiv (δ p.1) (τ p.1) φ N (a p.1) p.2.1) p.2.2
  invFun w i := (discEquiv (δ i) (τ i) φ N).symm
    (fun j => (coeffs R N).symm fun m => w (i,j,m))
  left_inv a := by
    funext i
    apply (discEquiv (δ i) (τ i) φ N).injective
    rw [Equiv.apply_symm_apply]
    funext j
    apply (coeffs R N).injective
    rw [Equiv.apply_symm_apply]
  right_inv w := by funext ⟨i,j,m⟩; simp

theorem jetEquiv_change (δ : Fin n → FormalDisc X t) (τ : ∀ i, DiscTrivialization C (δ i) J)
    {φ : K →+* R} {ψ : K →+* S} (hσ : sm φ ≫ t = σ) (hσ' : sm ψ ≫ t = σ')
    (ρ : R →+* S) (h : ρ.comp φ = ψ) (h' : sm ρ ≫ σ = σ')
    (a : Parameter X C (Over.mk σ)) (p : idx n J N) :
    jetEquiv δ τ ψ N (fun i => toFamily (δ i) ψ hσ' N ≫
      (Over.pullback X.hom).map (Over.homMk (sm ρ) h' : Over.mk σ' ⟶ Over.mk σ) ≫ a) p =
    ρ (jetEquiv δ τ φ N (fun i => toFamily (δ i) φ hσ N ≫ a) p) := by
  change coeffs S N (discEquiv _ _ _ _ _ _) _ = ρ (coeffs R N (discEquiv _ _ _ _ _ _) _)
  dsimp only
  rw [← Category.assoc, ← toFamily_change _ hσ hσ' ρ h h', Category.assoc,
    discEquiv_change, coeffs_tm]

variable {Ω : Type u} [Field Ω] {σΩ : sp Ω ⟶ sp k}

/-- Over fields, restricting to the truncated discs gives the coefficients of `localArc`. -/
theorem jetEquiv_field (δ : Fin n → FormalDisc X t) (τ : ∀ i, DiscTrivialization C (δ i) J)
    (φ : K →+* Ω) (hσ : sm φ ≫ t = σΩ) (a : Parameter X C (Over.mk σΩ)) :
    jetEquiv δ τ φ N (fun i => toFamily (δ i) φ hσ N ≫ a) = jetTuple φ hσ δ τ a := by
  funext ⟨i,j,m⟩
  change coeffs Ω N (discEquiv (δ i) (τ i) φ N (toFamily (δ i) φ hσ N ≫ a) j) m =
    PowerSeries.coeff m.val (localArc φ (δ i) hσ (τ i) a j)
  rw [discEquiv_apply, ← coeffs_q (N := N)]
  change _ = coeffs Ω N (q Ω N (coord (_ ≫ (τ i).iso.hom) j)) m
  rw [← coord_change, ← Category.assoc (sm (q Ω N))]
  refine congrArg (fun y => coeffs Ω N (coord (y ≫ (τ i).iso.hom) j) m) ?_
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, Over.comp_left,
      ← Category.assoc (sm (q Ω N))]
    congr 1
    apply pullback.hom_ext
    · simp only [toFamily, Over.homMk_left, FormalDisc.extend, Category.assoc,
        pullback.lift_fst, sm_comp]
      rfl
    · simp only [toFamily, Over.homMk_left, FormalDisc.extend, Category.assoc,
        pullback.lift_snd, Over.mk_hom, test]
      rw [← Category.assoc (sm (q Ω N)), sm_comp]
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, sm_comp]

end Restriction


section Sections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {Y : Scheme.{u}} (M : Y.Modules) {U V : Over Y}

def res (g : U ⟶ V) : PulledSection M V →+ PulledSection M U where
  toFun := PulledSection.map M g
  map_zero' := by simp [PulledSection.map, sectionPullbackLE_zero]
  map_add' := by intro a b; simp [PulledSection.map, sectionPullbackLE_add]

theorem res_smul (g : U ⟶ V) (r : Γ(V.left, ⊤)) (x : PulledSection M V) :
    res M g (r • x) = g.left.appTop r • res M g x := by
  change PulledSection.map M g (r • x) = g.left.appTop r • PulledSection.map M g x
  simp only [PulledSection.map, sectionPullbackLE_smul, Scheme.Modules.Hom.app_smul]
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

open AlgebraicGeometry.Scheme.Modules in
/-- On affine schemes the pullbacks of sections generate after extension of scalars. -/
theorem affine_induction [M.IsQuasicoherent] [IsAffine U.left] [IsAffine V.left]
    (g : U ⟶ V) (P : PulledSection M U → Prop)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (ht : ∀ (r : Γ(U.left, ⊤)) (x : PulledSection M V), P (r • res M g x))
    (x : PulledSection M U) : P x := by
  let E := (AlgebraicGeometry.Scheme.Modules.pullback V.hom).obj M
  let e := (((pullbackComp g.left V.hom).hom ≫
    (pullbackCongr (Over.w g)).hom).app M).app ⊤
  have h : (⊤ : U.left.Opens) ≤ g.left ⁻¹ᵁ ⊤ := by simp
  have : E.IsQuasicoherent := by unfold E; infer_instance
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso e).surjective x
  obtain ⟨z, rfl⟩ := (pullbackTensorMap_bijective g.left E h
    (isAffineOpen_top _) (isAffineOpen_top _)).surjective y
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simpa only [map_add] using hadd _ _ hx hy
  | tmul r s =>
    unfold e
    rw [pullbackTensorMap_tmul, Scheme.Modules.Hom.app_smul]
    exact ht r s

end Sections

def scalar (r : R) : Γ(sp R, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).inv r

theorem app_scalar (φ : R →+* S) (r : R) :
    (sm φ).appTop (scalar r) = scalar (φ r) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm) r

open PowerSeries in
theorem scalar_expansion (φ : K →+* R) (a : Γ(sp (Tr R N), ⊤)) :
    ∃ c : Fin N → R, a = ∑ m : Fin N, scalar (incl R N (c m)) *
      (sm (tm φ N)).appTop (scalar (q K N (PowerSeries.X ^ m.val))) := by
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of (Tr R N))).inv).surjective a
  refine ⟨coeffs R N x, ?_⟩
  conv_lhs => rw [expansion φ x]
  simp only [app_scalar]
  simp only [scalar, map_sum, map_mul]

theorem sum_closed {ι M : Type*} [AddCommMonoid M] (P : M → Prop) (h0 : P 0)
    (ha : ∀ a b, P a → P b → P (a + b)) (s : Finset ι) (v : ι → M) (h : ∀ i, P (v i)) :
    P (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact ha _ _ (h i) ih

abbrev fromK (δ : FormalDisc X t) (φ : K →+* R) (N : ℕ) :
    test δ φ N ⟶ test δ (RingHom.id K) N := testMap δ φ (RingHom.comp_id φ) N

/-- Absorb the powers of the formal parameter into sections over the `K`-disc.
This leaves only scalars from `R`, which act on sections over the whole family. -/
theorem disc_induction (δ : FormalDisc X t) (φ : K →+* R) (N : ℕ)
    (M : X.left.Modules) [M.IsQuasicoherent] (P : PulledSection M (test δ φ N) → Prop)
    (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b))
    (ht : ∀ (r : R) x, P (scalar (incl R N r) • res M (fromK δ φ N) x))
    (x : PulledSection M (test δ φ N)) : P x := by
  have : IsAffine (test δ φ N).left := inferInstanceAs (IsAffine (sp (Tr R N)))
  have : IsAffine (test δ (RingHom.id K) N).left := inferInstanceAs (IsAffine (sp (Tr K N)))
  refine affine_induction M (fromK δ φ N) P ha ?_ x
  intro a y
  obtain ⟨c, hc⟩ := scalar_expansion (N := N) φ a
  rw [hc, Finset.sum_smul]
  refine sum_closed P h0 ha _ _ fun m => ?_
  rw [mul_smul]
  let b : Γ((test δ (RingHom.id K) N).left, ⊤) := scalar (q K N (PowerSeries.X ^ m.val))
  have he := ht (c m) (b • y)
  rw [res_smul M (fromK δ φ N) b y] at he
  exact he

variable {ι : Type u} {E : ι → X.left.Modules}

/-- On each sheaf, the liftable tuples form an additive subgroup closed under
scaling from the parameter ring. They contain all the pullbacks from `K`. -/
theorem lift_sections (δ : Fin n → FormalDisc X t) (N : ℕ) (φ : K →+* R)
    (M : X.left.Modules) [M.IsQuasicoherent]
    (hl : ∀ w : ∀ i, PulledSection M (test (δ i) (RingHom.id K) N),
      ∃ a : PulledSection M (family X (Over.mk (sm φ ≫ t))),
        ∀ i, res M (toFamily (δ i) φ rfl N) a = res M (fromK (δ i) φ N) (w i))
    (w : ∀ i, PulledSection M (test (δ i) φ N)) :
    ∃ a : PulledSection M (family X (Over.mk (sm φ ≫ t))),
      ∀ i, res M (toFamily (δ i) φ rfl N) a = w i := by
  let P := fun v : ∀ i, PulledSection M (test (δ i) φ N) =>
    ∃ a : PulledSection M (family X (Over.mk (sm φ ≫ t))),
      ∀ i, res M (toFamily (δ i) φ rfl N) a = v i
  have h0 : P 0 := ⟨0, fun i => map_zero _⟩
  have ha : ∀ x y, P x → P y → P (x + y) := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun i => by rw [map_add, ha, hb, Pi.add_apply]⟩
  have hw : w = ∑ i, Pi.single i (w i) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j, Pi.single_eq_same]
    · intro i _ hi
      exact Pi.single_eq_of_ne (Ne.symm hi) _
    · simp
  change P w
  rw [hw]
  refine sum_closed P h0 ha _ _ fun i => ?_
  refine disc_induction (δ i) φ N M (fun x => P (Pi.single i x)) ?_ ?_ ?_ (w i)
  · simpa using h0
  · intro x y hx hy
    rw [Pi.single_add]
    exact ha _ _ hx hy
  · intro r x
    obtain ⟨a, h⟩ := hl (Pi.single i x)
    refine ⟨(projection X (Over.mk (sm φ ≫ t))).appTop (scalar r) • a, ?_⟩
    intro j
    have he : (toFamily (δ j) φ rfl N).left ≫ projection X (Over.mk (sm φ ≫ t)) =
        sm (incl R N) := pullback.lift_fst _ _ _
    rw [res_smul, h, ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, he, app_scalar]
    by_cases hj : j = i
    · subst j; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, map_zero, smul_zero]

/-- Interpolation for the prescribed coordinates over the field implies surjectivity
of restriction to the actual truncated discs after every affine change of base. -/
theorem lift_parameters (δ : Fin n → FormalDisc X t) (τ : ∀ i, DiscTrivialization C (δ i) J)
    (N : ℕ) (φ : K →+* R) (L : LinearStructure C E) (hE : ∀ j, (E j).IsQuasicoherent)
    (hint : ∀ w : idx n J N → K, ∃ a : Parameter X C (Over.mk t),
      jetTuple (RingHom.id K) spec_id_comp δ τ a = w)
    (w : ∀ i, test (δ i) φ N ⟶ C) :
    ∃ a : Parameter X C (Over.mk (sm φ ≫ t)), ∀ i, toFamily (δ i) φ rfl N ≫ a = w i := by
  classical
  have hK (v : ∀ i, test (δ i) (RingHom.id K) N ⟶ C) :
      ∃ a : Parameter X C (Over.mk t), ∀ i,
        toFamily (δ i) (RingHom.id K) spec_id_comp N ≫ a = v i := by
    obtain ⟨a, ha⟩ := hint (jetEquiv δ τ (RingHom.id K) N v)
    rw [← jetEquiv_field] at ha
    exact ⟨a, fun i => congrFun ((jetEquiv δ τ (RingHom.id K) N).injective ha) i⟩
  have hl (j : ι) (v : ∀ i, PulledSection (E j) (test (δ i) (RingHom.id K) N)) :
      ∃ a : PulledSection (E j) (family X (Over.mk (sm φ ≫ t))),
        ∀ i, res (E j) (toFamily (δ i) φ rfl N) a = res (E j) (fromK (δ i) φ N) (v i) := by
    let b : ∀ i, test (δ i) (RingHom.id K) N ⟶ C := fun i =>
      (L.equiv _).symm (Pi.single j (v i))
    obtain ⟨a, ha⟩ := hK b
    let g : Over.mk (sm φ ≫ t) ⟶ Over.mk t := Over.homMk (sm φ) rfl
    refine ⟨L.equiv _ ((Over.pullback X.hom).map g ≫ a) j, fun i => ?_⟩
    have he : toFamily (δ i) φ rfl N ≫ (Over.pullback X.hom).map g ≫ a =
        fromK (δ i) φ N ≫ b i := by
      rw [← Category.assoc, ← toFamily_change (δ i) spec_id_comp rfl φ (RingHom.comp_id φ)
        rfl N, Category.assoc, ha]
    have hh := congrArg (fun x => L.equiv _ x j) he
    rw [L.natural, L.natural (fromK (δ i) φ N)] at hh
    unfold b at hh
    rw [Equiv.apply_symm_apply, Pi.single_eq_same] at hh
    exact hh
  have h (j : ι) := letI := hE j; lift_sections δ N φ (E j) (hl j) (fun i => L.equiv _ (w i) j)
  choose a ha using h
  refine ⟨(L.equiv _).symm a, fun i => (L.equiv _).injective ?_⟩
  funext j
  rw [L.natural, Equiv.apply_symm_apply]
  exact ha j i

section Represented

variable {A : Over (sp k)} (e : (schemeYoneda (sp k)).obj A ≅ base X C)

abbrev AK (A : Over (sp k)) (t : sp K ⟶ sp k) := (Over.pullback t).obj A

abbrev dom (X : Over (sp k)) (t : sp K ⟶ sp k) := Over.map t ⋙ Over.pullback X.hom

/-- Points of the representing scheme after base change correspond to parameters. -/
def params (T : Over (sp K)) : (T ⟶ AK A t) ≃ ((dom X t).obj T ⟶ C) :=
  ((Over.mapPullbackAdj t).homEquiv T A).symm.trans
    { toFun := fun a => (Over.pullback X.hom).map a ≫ evaluation X e
      invFun := fun a => classify X e a
      left_inv := classify_evaluation X e
      right_inv := evaluation_classify X e }

theorem params_nat {U V : Over (sp K)} (g : U ⟶ V) (x : V ⟶ AK A t) :
    params e U (g ≫ x) = (dom X t).map g ≫ params e V x := by
  simp only [params, Equiv.trans_apply, Equiv.coe_fn_mk,
    Adjunction.homEquiv_naturality_left_symm, dom, Functor.comp_map, Functor.map_comp,
    Category.assoc]

def linear (L : LinearStructure C E) (T : Over (sp K)) :
    (T ⟶ AK A t) ≃ (∀ j, PulledSection (E j) ((dom X t).obj T)) :=
  (params e T).trans (L.equiv _)

theorem linear_nat (L : LinearStructure C E) {U V : Over (sp K)} (g : U ⟶ V)
    (x : V ⟶ AK A t) (j : ι) :
    linear e L U (g ≫ x) j = res (E j) ((dom X t).map g) (linear e L V x j) := by
  simp only [linear, Equiv.trans_apply, params_nat, L.natural]; rfl

variable (L : LinearStructure C E)

def diff {T : Over (sp K)} (x y : T ⟶ AK A t) : T ⟶ AK A t :=
  (linear e L T).symm (linear e L T x - linear e L T y)

def origin (T : Over (sp K)) : T ⟶ AK A t := (linear e L T).symm 0

theorem diff_nat {U V : Over (sp K)} (g : U ⟶ V) (x y : V ⟶ AK A t) :
    g ≫ diff e L x y = diff e L (g ≫ x) (g ≫ y) := by
  apply (linear e L U).injective
  funext j
  rw [linear_nat, diff, diff, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Pi.sub_apply, Pi.sub_apply, map_sub, linear_nat, linear_nat]

theorem origin_nat {U V : Over (sp K)} (g : U ⟶ V) :
    g ≫ origin (t := t) e L V = origin e L U := by
  apply (linear e L U).injective
  funext j
  rw [linear_nat, origin, origin, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Pi.zero_apply, Pi.zero_apply, map_zero]

theorem diff_diff {T : Over (sp K)} (x y : T ⟶ AK A t) :
    diff e L x (diff e L x y) = y := by
  simp [diff]

theorem restrict_diff_iff {T : Over (sp K)} (x y : T ⟶ AK A t) {V : Over X.left}
    (g : V ⟶ (dom X t).obj T) :
    g ≫ params e T (diff e L x y) = g ≫ params e T (origin e L T) ↔
      g ≫ params e T x = g ≫ params e T y := by
  rw [← (L.equiv V).injective.eq_iff, ← (L.equiv V).injective.eq_iff
    (a := g ≫ params e T x)]
  have nat (b : T ⟶ AK A t) (j : ι) : L.equiv V (g ≫ params e T b) j =
      res (E j) g (linear e L T b j) := L.natural _ _ _
  simp only [funext_iff, nat, diff, origin, Equiv.apply_symm_apply,
    Pi.sub_apply, Pi.zero_apply, map_sub, map_zero, sub_eq_zero]

variable (δ : Fin n → FormalDisc X t) (τ : ∀ i, DiscTrivialization C (δ i) J) (N : ℕ)

def values (φ : K →+* R) (x : Over.mk (sm φ) ⟶ AK A t) : idx n J N → R :=
  jetEquiv δ τ φ N (fun i => toFamily (δ i) φ rfl N ≫ params e _ x)

def toSpace (φ : K →+* R) (x : Over.mk (sm φ) ⟶ AK A t) :
    Over.mk (sm φ) ⟶ aff K (idx n J N) :=
  (spaceEquiv _ φ).symm (values e δ τ N φ x)

/-- Glue the natural evaluation on affine points to a morphism of schemes. -/
theorem exists_map : ∃ f : AK A t ⟶ aff K (idx n J N),
    ∀ (R : Type u) [CommRing R] [Algebra K R] (x : specOver R ⟶ AK A t),
      x ≫ f = toSpace e δ τ N (algebraMap K R) x := by
  apply exists_over_hom (fun R _ _ => toSpace e δ τ N (algebraMap K R))
  intro R S _ _ _ _ ρ x
  apply (spaceEquiv _ (algebraMap K S)).injective
  rw [toSpace, Equiv.apply_symm_apply]
  funext p
  change _ = coord (sm ρ.toRingHom ≫ (toSpace e δ τ N (algebraMap K R) x).left) p
  rw [coord_change]
  change _ = ρ.toRingHom (spaceEquiv _ (algebraMap K R)
    (toSpace e δ τ N (algebraMap K R) x) p)
  rw [toSpace, Equiv.apply_symm_apply, values, values, params_nat]
  have he : ρ.toRingHom.comp (algebraMap K R) = algebraMap K S := RingHom.ext ρ.commutes
  have he' : sm ρ.toRingHom ≫ sm (algebraMap K R) ≫ t = sm (algebraMap K S) ≫ t := by
    rw [← Category.assoc, sm_comp, he]
  exact jetEquiv_change δ τ rfl rfl ρ.toRingHom he he' (params e _ x) p

/-- Equality of jets can be tested by subtracting parameters before evaluating. -/
theorem toSpace_diff (φ : K →+* R) (x y : Over.mk (sm φ) ⟶ AK A t) :
    toSpace e δ τ N φ (diff e L x y) = toSpace e δ τ N φ (origin e L _) ↔
      toSpace e δ τ N φ x = toSpace e δ τ N φ y := by
  simp only [toSpace, values, Equiv.apply_eq_iff_eq, funext_iff]
  exact forall_congr' fun i => restrict_diff_iff e L x y (toFamily (δ i) φ rfl N)

variable (f : AK A t ⟶ aff K (idx n J N))
    (hf : ∀ (R : Type u) [CommRing R] [Algebra K R] (x : specOver R ⟶ AK A t),
      x ≫ f = toSpace e δ τ N (algebraMap K R) x)
include hf

include L in
/-- Lift the identity point of the affine jet space to obtain a section of evaluation. -/
theorem split_map (hE : ∀ j, (E j).IsQuasicoherent)
    (hint : ∀ w : idx n J N → K, ∃ a : Parameter X C (Over.mk t),
      jetTuple (RingHom.id K) spec_id_comp δ τ a = w) :
    ∃ s, s ≫ f = 𝟙 _ := by
  let B := MvPolynomial (idx n J N) K
  let φ : K →+* B := MvPolynomial.C
  let w := (jetEquiv δ τ φ N).symm (spaceEquiv _ φ (𝟙 (aff K (idx n J N))))
  obtain ⟨a, ha⟩ := lift_parameters δ τ N φ L hE hint w
  let s : aff K (idx n J N) ⟶ AK A t := (params e _).symm a
  refine ⟨s, (hf B s).trans ?_⟩
  change toSpace e δ τ N φ ((params e _).symm a) = _
  simp only [toSpace, values, Equiv.apply_symm_apply, ha, w, Equiv.symm_apply_apply]

include L in
theorem map_flat (hE : ∀ j, (E j).IsQuasicoherent)
    (hint : ∀ w : idx n J N → K, ∃ a : Parameter X C (Over.mk t),
      jetTuple (RingHom.id K) spec_id_comp δ τ a = w) : Flat f.left := by
  obtain ⟨s, hs⟩ := split_map e L δ τ N f hf hE hint
  refine flat_of_sub f s hs (fun {_} => diff e L) (origin e L) (diff_nat e L)
    (origin_nat e L) (diff_diff e L) ?_
  intro R _ _ x y
  rw [hf, hf, hf, hf]
  exact toSpace_diff e L δ τ N _ x y

/-- Recover the prescribed formula on all field-valued points of the base change. -/
theorem map_field (Ω : Type u) [Field Ω] (φ : K →+* Ω) (b : sp Ω ⟶ A.left)
    (hb : b ≫ A.hom = sm φ ≫ t) :
    pullback.lift b (sm φ) hb ≫ f.left = sm (MvPolynomial.eval₂Hom φ
      (jetTuple (N := N) φ rfl δ τ (pointSection e b hb))) := by
  let := φ.toAlgebra
  let x : Over.mk (sm φ) ⟶ AK A t := Over.homMk (pullback.lift b (sm φ) hb)
    (pullback.lift_snd _ _ _)
  have h : params e _ x = pointSection e b hb := by
    have h' : ((Over.mapPullbackAdj t).homEquiv (Over.mk (sm φ)) A).symm x =
        (Over.homMk b hb : (Over.map t).obj (Over.mk (sm φ)) ⟶ A) := by
      ext1
      rw [Adjunction.homEquiv_counit]
      exact pullback.lift_fst _ _ _
    simp only [params, Equiv.trans_apply, Equiv.coe_fn_mk, h']
    rfl
  have hh : x ≫ f = toSpace e δ τ N φ x := hf Ω x
  have hv : values e δ τ N φ x = jetTuple (N := N) φ rfl δ τ (pointSection e b hb) := by
    rw [values, h]
    exact jetEquiv_field δ τ φ rfl (pointSection e b hb)
  rw [toSpace, hv] at hh
  exact congrArg CommaMorphism.left hh

end Represented

end Langlands.Ngo.Hitchin.JetFlat

namespace Langlands.Ngo.Hitchin

open JetFlat Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.Modules

/-- For a linear family any bound that works for simultaneous interpolation also
works for flat jet evaluation. -/
theorem flatJetEvaluation_of_interpolation {k : Type u} [Field k]
    {X : Over (Spec (CommRingCat.of k))} {c : LineBundle X.left → Over X.left}
    (hc : IsLinearCoefficientFamily X c) (hi : JetInterpolation X c) : FlatJetEvaluation X c := by
  obtain ⟨ι, _, F, r, e, hF, _, hL⟩ := hc
  intro p l
  obtain ⟨d, hd⟩ := hi p l
  refine ⟨d, ?_⟩
  intro D hD A a K _ _ t n hn δ hδ N hN J τ
  obtain ⟨L⟩ := hL D
  have hE (j : ι) : (tensorObj (F j) (tensorPow D.obj (e j))).IsQuasicoherent := by
    have := (hF j).isLocallyFree
    have := SheafOfModules.instIsQuasicoherentOfIsLocallyFree (F j)
    exact QuasicoherentLocal.isQuasicoherent_tensor_lineBundle _ _
      (tensorPow_isLocallyFreeRankOne X.left D (e j))
  obtain ⟨f, hf⟩ := exists_map a δ τ N
  exact ⟨f.left, map_flat a L δ τ N f hf hE (hd D hD K t n hn δ hδ N hN J τ),
    map_field a δ τ N f hf⟩

/-- In large degree, simultaneous jet evaluation for a linear coefficient family
on a smooth proper geometrically connected curve is flat. -/
theorem linearFlatJetEvaluation : LinearFlatJetEvaluationStatement.{u} := by
  intro k _ X _ _ _ c hc
  exact flatJetEvaluation_of_interpolation hc (linearJetInterpolation k X c hc)

end Langlands.Ngo.Hitchin
