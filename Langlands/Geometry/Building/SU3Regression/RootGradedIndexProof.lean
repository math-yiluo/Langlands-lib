import Langlands.Geometry.Building.SU3Regression.RootGradedIndex
import Langlands.Geometry.Building.SU3Regression.CoordinateBaseField
import Langlands.FieldTheory.HenselianSeparableResidueIndex
import Langlands.Geometry.Building.ChamberPositiveCollection

/-!
# The quasi-split `SU_3`: graded indices of the affine root groups (proof)

This module proves `SU3RootGradedIndexStatement` as `su3RootGradedIndex` (Kaletha–Prasad,
Lemma 3.2.5): for every valuation building datum of `G = HermitianRoot.SchemeModel.groupScheme
F E H w hw`, `[U_ψ : U_{ψ+}] = q ^ (e₁ + e₂)` with `q = #𝓀[F]`.

The proof works at the origin `x` of `SU_3` rank-one coordinates `C` for a relative root `b`,
on the quadratic tower `C.base ⊂ C.extension` with the prolonged valuation `w`:
* in the directions `±b`, the affine root group `U_ψ` is the image of the root filtration
  `{p | 2 ψ(x) ≤ w(p.second)}` of the quadratic root parameters, so `[U_ψ : U_{ψ+}]` is the
  graded index computed by `SU3Root.Parameters.relIndex_filtrationPlus`;
* in the directions `±2b`, `U_ψ` is the image of the central filtration, with graded index
  computed by `SU3Root.Parameters.relIndex_centralFiltrationPlus`;
* the jump conditions are affine-root membership of `ψ` and `2ψ`
  (`RootUnitaryCoordinates.mem_affineRoots_iff_coordinateDepthJump` and
  `RootUnitaryCoordinates.mem_affineRoots_double_iff_centralDepthJump`).

This gives `relIndex_affineRootGroupPlus_eq_residueIndex`. The residue indices are then
computed: the base of the tower is `F` (`AlgebraicSU3RootCoordinates.algebraMap_base_surjective`),
so `residueIndex (w|_{C.base}) = q`, and `residueIndex w = q²` in the unramified case and `q` in
the ramified case (`Langlands.FieldTheory.residueIndex_of_integer_values` and
`Langlands.FieldTheory.residueIndex_of_half_integer_values`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

/-! ### Affine root groups in coordinates -/

namespace KPApartmentData

variable {k : Type u} [Field k]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ω : kˣ → ℝ} (D : KPApartmentData i ω)

/-- **Affine root groups as images of the root filtration.** If quadratic root parameters
`e : Parameters c ≃* U_α(k)` have depth `depthA w` at `x`, then `[U_ψ : U_{ψ+}]` is the index of
the strict root filtration at `ψ(x)` in the root filtration at `ψ(x)`. -/
theorem relIndex_affineRootGroupPlus_eq_filtration {L : Type*} [Field L]
    {c : SU3Root.RingInvolution L} (α : relativeRoots i)
    (e : SU3Root.Parameters c ≃* rootGroupPoints i α)
    (w : AddValuation L (WithTop ℝ)) (hinv : ∀ z, w (c.bar z) = w z)
    (x : D.Apartment) (hdepth : ∀ p, x.val α (e p) = SU3Root.Parameters.depthA w p)
    {ψ : D.Apartment →ᵃ[ℝ] ℝ} (hlin : ψ.linear = rootForm i α) :
    (D.affineRootGroupPlus α ψ).relIndex (D.affineRootGroup α ψ) =
      (SU3Root.Parameters.filtrationPlus w hinv (ψ x)).relIndex
        (SU3Root.Parameters.filtration w hinv (ψ x)) := by
  let f : SU3Root.Parameters c →* rationalPoints G :=
    (rootGroupPoints i α).subtype.comp e.toMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hfe : ∀ p, f p = (e p : rationalPoints G) := fun _ => rfl
  have h1 : D.affineRootGroup α ψ = (SU3Root.Parameters.filtration w hinv (ψ x)).map f := by
    ext u
    rw [D.mem_affineRootGroup_iff hlin x, Subgroup.mem_map]
    constructor
    · rintro ⟨hu, hval⟩
      refine ⟨e.symm ⟨u, hu⟩, ?_, ?_⟩
      · rw [SU3Root.Parameters.mem_filtration_iff_depth, ← hdepth, MulEquiv.apply_symm_apply]
        exact hval
      · rw [hfe, MulEquiv.apply_symm_apply]
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(e p).property, ?_⟩
      rw [hfe, hdepth]
      exact (SU3Root.Parameters.mem_filtration_iff_depth w hinv _ p).mp hp
  have h2 : D.affineRootGroupPlus α ψ =
      (SU3Root.Parameters.filtrationPlus w hinv (ψ x)).map f := by
    ext u
    rw [D.mem_affineRootGroupPlus_iff hlin x, Subgroup.mem_map]
    constructor
    · rintro ⟨hu, hval⟩
      refine ⟨e.symm ⟨u, hu⟩, ?_, ?_⟩
      · rw [SU3Root.Parameters.mem_filtrationPlus_iff_depth, ← hdepth,
          MulEquiv.apply_symm_apply]
        exact hval
      · rw [hfe, MulEquiv.apply_symm_apply]
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(e p).property, ?_⟩
      rw [hfe, hdepth]
      exact (SU3Root.Parameters.mem_filtrationPlus_iff_depth w hinv _ p).mp hp
  rw [h1, h2, Subgroup.relIndex_map_map_of_injective _ _ hf]

/-- **Affine root groups of a doubled root as images of the central filtration.** If the
points of `U_α(k)` are the images under quadratic root parameters `e` of the central parameters,
with depth `depthDouble w` at `x`, then `[U_ψ : U_{ψ+}]` is the index of the strict central
filtration at `ψ(x)` in the central filtration at `ψ(x)`. -/
theorem relIndex_affineRootGroupPlus_eq_centralFiltration {L : Type*} [Field L]
    {c : SU3Root.RingInvolution L} {a : characterLattice S}
    (e : SU3Root.Parameters c ≃* rootGroupPoints i a) (α : relativeRoots i)
    (hdouble : ∀ g : rationalPoints G, g ∈ rootGroupPoints i α ↔
      ∃ p ∈ SU3Root.Parameters.central c, (e p : rationalPoints G) = g)
    (w : AddValuation L (WithTop ℝ)) (hinv : ∀ z, w (c.bar z) = w z)
    (x : D.Apartment)
    (hdepth : ∀ q : SU3Root.Parameters.central c,
      x.val α (e q.val) = SU3Root.Parameters.depthDouble w q)
    {ψ : D.Apartment →ᵃ[ℝ] ℝ} (hlin : ψ.linear = rootForm i α) :
    (D.affineRootGroupPlus α ψ).relIndex (D.affineRootGroup α ψ) =
      (SU3Root.Parameters.centralFiltrationPlus w hinv (ψ x)).relIndex
        (SU3Root.Parameters.centralFiltration w hinv (ψ x)) := by
  let f : SU3Root.Parameters c →* rationalPoints G :=
    (rootGroupPoints i a).subtype.comp e.toMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hfe : ∀ p, f p = (e p : rationalPoints G) := fun _ => rfl
  have h1 : D.affineRootGroup α ψ =
      (SU3Root.Parameters.centralFiltration w hinv (ψ x)).map f := by
    ext u
    rw [D.mem_affineRootGroup_iff hlin x, Subgroup.mem_map]
    constructor
    · rintro ⟨hu, hval⟩
      obtain ⟨p, hp, rfl⟩ := (hdouble u).mp hu
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      rw [hdepth ⟨p, hp⟩] at hval
      exact hval
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(hdouble _).mpr ⟨p, hp.1, rfl⟩, ?_⟩
      rw [hfe, hdepth ⟨p, hp.1⟩]
      exact hp.2
  have h2 : D.affineRootGroupPlus α ψ =
      (SU3Root.Parameters.centralFiltrationPlus w hinv (ψ x)).map f := by
    ext u
    rw [D.mem_affineRootGroupPlus_iff hlin x, Subgroup.mem_map]
    constructor
    · rintro ⟨hu, hval⟩
      obtain ⟨p, hp, rfl⟩ := (hdouble u).mp hu
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      rw [hdepth ⟨p, hp⟩] at hval
      exact hval
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(hdouble _).mpr ⟨p, hp.1, rfl⟩, ?_⟩
      rw [hfe, hdepth ⟨p, hp.1⟩]
      exact hp.2
  rw [h1, h2, Subgroup.relIndex_map_map_of_injective _ _ hf]

/-- Graded indices of affine root groups transport along the identification of the field
orders. -/
theorem relIndex_affineRootGroupPlus_of_reindexOrder {ω' : kˣ → ℝ} (h : ω = ω')
    (α : relativeRoots i) (f : Prop → Prop → ℕ)
    (hD : ∀ ψ : (D.reindexOrder h).Apartment →ᵃ[ℝ] ℝ, ψ.linear = rootForm i α →
      ((D.reindexOrder h).affineRootGroupPlus α ψ).relIndex
          ((D.reindexOrder h).affineRootGroup α ψ) =
        f (ψ ∈ (D.reindexOrder h).affineRoots)
          ((2 : ℝ) • ψ ∈ (D.reindexOrder h).affineRoots))
    (ψ : D.Apartment →ᵃ[ℝ] ℝ) (hψ : ψ.linear = rootForm i α) :
    (D.affineRootGroupPlus α ψ).relIndex (D.affineRootGroup α ψ) =
      f (ψ ∈ D.affineRoots) ((2 : ℝ) • ψ ∈ D.affineRoots) := by
  subst h
  exact hD ψ hψ

end KPApartmentData

/-- In a torsion-free additive group, four times `±b` is none of `±b`, `±2b` unless `b = 0`. -/
private theorem two_nsmul_two_nsmul_ne_of_roots {M : Type*} [AddCommGroup M]
    [IsAddTorsionFree M] {b : M} (hb : b ≠ 0) (y : M) (hy : y = b ∨ y = -b) (c : M)
    (hc : c = b ∨ c = -b ∨ c = 2 • b ∨ c = -(2 • b)) : 2 • (2 • y) ≠ c := by
  intro h
  apply hb
  have key : ∀ n : ℤ, n ≠ 0 → n • b = 0 → b = 0 := fun n hn h =>
    (IsAddTorsionFree.zsmul_eq_zero_iff_right hn).mp h
  have h' := sub_eq_zero.mpr h
  rcases hc with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl
  all_goals first
    | exact key 2 (by norm_num) (by rw [← h']; module)
    | exact key 3 (by norm_num) (by rw [← h']; module)
    | exact key 5 (by norm_num) (by rw [← h']; module)
    | exact key 6 (by norm_num) (by rw [← h']; module)
    | exact key (-2) (by norm_num) (by rw [← h']; module)
    | exact key (-3) (by norm_num) (by rw [← h']; module)
    | exact key (-5) (by norm_num) (by rw [← h']; module)
    | exact key (-6) (by norm_num) (by rw [← h']; module)

/-! ### Graded indices at the coordinate origin -/

namespace AlgebraicSU3RootCoordinates

variable {k : Type u} [Field k]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] [IsAffineHom G.X.hom]
  (Z : CentralizerDatum i) (hZ : IsTorus Z.Z) {b : characterLattice S}
  (C : AlgebraicSU3RootCoordinates (Z := Z.asTorus hZ) i Z.j Z.s b)
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  (A : KPApartmentData i (IntegerValuation.order v))

open scoped Classical in
/-- **Graded indices of the affine root groups in terms of residue indices.** For `SU_3`
rank-one coordinates of a relative root `b` whose relative roots are `±b, ±2b`, with a
conjugation-invariant norm-calibrated coordinate valuation `w`, and every relative root `c` and
affine function `ψ` with derivative `c`,
`[U_ψ : U_{ψ+}] = f₁ · f₂`, where `f₁ = 1` unless `ψ` is an affine root, in which case it is the
residue index of `w` if `2c` is a relative root and the residue index of the restriction of `w`
to the coordinate base otherwise, and `f₂` is the residue index of that restriction if `2c` is a
relative root and `2ψ` is an affine root, and `1` otherwise. -/
theorem relIndex_affineRootGroupPlus_eq_residueIndex [IsAffine S.toGrp.X.left]
    [IsAffine Z.Z.X.left]
    (hA : IntegerValuation.IsOmegaCompatible v A Z)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hb : b ∈ relativeRoots i) (h2b : 2 • b ∈ relativeRoots i)
    (hroots : ∀ c ∈ relativeRoots i, c = b ∨ c = -b ∨ c = 2 • b ∨ c = -(2 • b))
    (hn : C.rho (RankOneCoordinateMatrices.su3WeylPoint
      (SU3Root.fieldInvolution C.base C.extension)) ∈ normalizerPoints i)
    {w : AddValuation C.extension (WithTop ℝ)}
    (hw : IntegerValuation.IsNormCalibrated v w)
    (hbar : ∀ t, w ((SU3Root.fieldInvolution C.base C.extension).bar t) = w t)
    (c : relativeRoots i) (ψ : A.Apartment →ᵃ[ℝ] ℝ) (hψ : ψ.linear = rootForm i c) :
    (A.affineRootGroupPlus c ψ).relIndex (A.affineRootGroup c ψ) =
      (if ψ ∈ A.affineRoots then
          (if 2 • (c : characterLattice S) ∈ relativeRoots i then SU3Root.residueIndex w
            else SU3Root.residueIndex (w.comap (algebraMap C.base C.extension)))
        else 1) *
      (if 2 • (c : characterLattice S) ∈ relativeRoots i ∧ (2 : ℝ) • ψ ∈ A.affineRoots then
          SU3Root.residueIndex (w.comap (algebraMap C.base C.extension)) else 1) := by
  have hS := hi.1.1
  have : HasUniqueDiv (ℚ ⊗[ℤ] characterLattice S) := HasUniqueDiv.of_module_rat _
  have : IsAddTorsionFree (characterLattice S) :=
    hS.character_toRat_injective.isAddTorsionFree Langlands.LinearAlgebra.RationalSpan.toRat
  have hb0 : b ≠ 0 := hb.1
  have hnroot := C.weylNormalizer_root Z hZ hS hb0 hn
  have hmb : -b ∈ relativeRoots i := by
    rw [← hnroot]
    exact weylAction_mapsTo_relativeRoots i (C.weylNormalizer Z hZ hn) hb
  have hsm : ∀ (e : characterLattice S ≃ₗ[ℤ] characterLattice S) (y : characterLattice S),
      e (2 • y) = 2 • e y := fun e y => e.toLinearMap.toAddMonoidHom.map_nsmul 2 y
  have h2mb : 2 • (-b) ∈ relativeRoots i := by
    have hh := weylAction_mapsTo_relativeRoots i (C.weylNormalizer Z hZ hn) h2b
    simpa only [hsm, hnroot] using hh
  have hNo4 : ∀ y : characterLattice S, (y = b ∨ y = -b) → 2 • (2 • y) ∉ relativeRoots i :=
    fun y hy h4 => two_nsmul_two_nsmul_ne_of_roots hb0 y hy _ (hroots _ h4) rfl
  obtain ⟨hp, hm⟩ := C.coordinateOrigin_depths Z hZ A hA hG hi hb hn hw hbar
  obtain ⟨hp2, hm2⟩ := C.coordinateOrigin_double_depths Z hZ A hA hG hi hb h2b hn hw hbar
  set x := C.coordinateOrigin Z hZ A hn with hx
  -- One sign of the root at a time.
  have hsign : ∀ (a : characterLattice S) (ha : a ∈ relativeRoots i)
      (h2a : 2 • a ∈ relativeRoots i) (hNo : 2 • (2 • a) ∉ relativeRoots i)
      (R : RootUnitaryCoordinatesOn i Z.j Z.s a C.base C.extension)
      (hd : ∀ p, x.val a (R.equiv p) = SU3Root.Parameters.depthA w p)
      (hd2 : ∀ q : SU3Root.Parameters.central (SU3Root.fieldInvolution C.base C.extension),
        x.val (2 • a) (R.equiv q.val) = SU3Root.Parameters.depthDouble w q),
      (∀ φ : A.Apartment →ᵃ[ℝ] ℝ, φ.linear = rootForm i ⟨a, ha⟩ →
        (A.affineRootGroupPlus ((⟨a, ha⟩ : relativeRoots i) : characterLattice S) φ).relIndex
            (A.affineRootGroup ((⟨a, ha⟩ : relativeRoots i) : characterLattice S) φ) =
          (if φ ∈ A.affineRoots then SU3Root.residueIndex w else 1) *
            (if (2 : ℝ) • φ ∈ A.affineRoots then
              SU3Root.residueIndex (w.comap (algebraMap C.base C.extension)) else 1)) ∧
      (∀ φ : A.Apartment →ᵃ[ℝ] ℝ, φ.linear = rootForm i ⟨2 • a, h2a⟩ →
        (A.affineRootGroupPlus ((⟨2 • a, h2a⟩ : relativeRoots i) : characterLattice S)
            φ).relIndex
          (A.affineRootGroup ((⟨2 • a, h2a⟩ : relativeRoots i) : characterLattice S) φ) =
          if φ ∈ A.affineRoots then
            SU3Root.residueIndex (w.comap (algebraMap C.base C.extension)) else 1) := by
    intro a ha h2a hNo R hd hd2
    constructor
    · intro φ hφ
      have hmem : φ ∈ A.affineRoots ↔ φ x ∈ SU3Root.Parameters.quotientJumpValues
          (c := SU3Root.fieldInvolution C.base C.extension) w :=
        RootUnitaryCoordinates.mem_affineRoots_iff_coordinateDepthJump A hS ⟨a, ha⟩
          R.toRootUnitaryCoordinates h2a w x hd hφ
      have hφ2 : ((2 : ℝ) • φ).linear = rootForm i ⟨2 • a, h2a⟩ := by
        rw [AffineMap.smul_linear, hφ, rootForm_nsmul ha 2 h2a, Nat.cast_ofNat]
      have hmem2 : (2 : ℝ) • φ ∈ A.affineRoots ↔ ((2 : ℝ) • φ) x ∈
          SU3Root.Parameters.centralJumpValues
            (c := SU3Root.fieldInvolution C.base C.extension) w :=
        RootUnitaryCoordinates.mem_affineRoots_double_iff_centralDepthJump A hS ⟨a, ha⟩
          R.toRootUnitaryCoordinates h2a hNo w x hd hφ2
      have h2x : ((2 : ℝ) • φ) x = 2 * φ x := by
        rw [AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [h2x] at hmem2
      rw [A.relIndex_affineRootGroupPlus_eq_filtration ⟨a, ha⟩ R.equiv w hbar x hd hφ,
        SU3Root.Parameters.relIndex_filtrationPlus w hbar (φ x)]
      by_cases h1 : φ x ∈ SU3Root.Parameters.quotientJumpValues
          (c := SU3Root.fieldInvolution C.base C.extension) w <;>
        by_cases h2 : 2 * φ x ∈ SU3Root.Parameters.centralJumpValues
          (c := SU3Root.fieldInvolution C.base C.extension) w <;>
        simp only [h1, h2, hmem, hmem2, ↓reduceIte]
    · intro φ hφ
      have hmem : φ ∈ A.affineRoots ↔ φ x ∈ SU3Root.Parameters.centralJumpValues
          (c := SU3Root.fieldInvolution C.base C.extension) w :=
        RootUnitaryCoordinates.mem_affineRoots_double_iff_centralDepthJump A hS ⟨a, ha⟩
          R.toRootUnitaryCoordinates h2a hNo w x hd hφ
      rw [A.relIndex_affineRootGroupPlus_eq_centralFiltration R.equiv ⟨2 • a, h2a⟩ R.double
          w hbar x hd2 hφ,
        SU3Root.Parameters.relIndex_centralFiltrationPlus w hbar (φ x)]
      by_cases h1 : φ x ∈ SU3Root.Parameters.centralJumpValues
          (c := SU3Root.fieldInvolution C.base C.extension) w <;>
        simp only [h1, hmem, ↓reduceIte]
  rcases hroots c c.2 with h | h | h | h
  · obtain rfl : c = ⟨b, hb⟩ := Subtype.ext h
    have h2 : 2 • ((⟨b, hb⟩ : relativeRoots i) : characterLattice S) ∈ relativeRoots i := h2b
    rw [(hsign b hb h2b (hNo4 b (Or.inl rfl)) C.positive hp hp2).1 ψ hψ]
    by_cases hP : ψ ∈ A.affineRoots <;> by_cases hQ : (2 : ℝ) • ψ ∈ A.affineRoots <;>
      simp only [hP, hQ, h2, true_and, ↓reduceIte]
  · obtain rfl : c = ⟨-b, hmb⟩ := Subtype.ext h
    have h2 : 2 • ((⟨-b, hmb⟩ : relativeRoots i) : characterLattice S) ∈ relativeRoots i :=
      h2mb
    rw [(hsign (-b) hmb h2mb (hNo4 (-b) (Or.inr rfl)) C.negative hm hm2).1 ψ hψ]
    by_cases hP : ψ ∈ A.affineRoots <;> by_cases hQ : (2 : ℝ) • ψ ∈ A.affineRoots <;>
      simp only [hP, hQ, h2, true_and, ↓reduceIte]
  · obtain rfl : c = ⟨2 • b, h2b⟩ := Subtype.ext h
    have h4 : 2 • ((⟨2 • b, h2b⟩ : relativeRoots i) : characterLattice S) ∉ relativeRoots i :=
      hNo4 b (Or.inl rfl)
    rw [(hsign b hb h2b (hNo4 b (Or.inl rfl)) C.positive hp hp2).2 ψ hψ]
    by_cases hP : ψ ∈ A.affineRoots <;>
      simp only [hP, h4, false_and, ↓reduceIte, mul_one]
  · obtain rfl : c = ⟨2 • (-b), h2mb⟩ := Subtype.ext (h.trans (smul_neg 2 b).symm)
    have h4 : 2 • ((⟨2 • (-b), h2mb⟩ : relativeRoots i) : characterLattice S) ∉
        relativeRoots i :=
      hNo4 (-b) (Or.inr rfl)
    rw [(hsign (-b) hmb h2mb (hNo4 (-b) (Or.inr rfl)) C.negative hm hm2).2 ψ hψ]
    by_cases hP : ψ ∈ A.affineRoots <;>
      simp only [hP, h4, false_and, ↓reduceIte, mul_one]

end AlgebraicSU3RootCoordinates

/-! ### The graded indices -/

section Graded

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type u} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  [Algebra.IsSeparable F E]
  {H : HermitianRoot.DiagonalForm (SU3Root.fieldInvolution F E) Unit} {w : Unit → Eˣ}
  {hw : ∀ i, (w i : E) = H.weight i}

set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- **Graded indices of the affine root groups of `SU_3`** for every valuation building datum of
the weighted Hermitian `SU_3` (KP Lemma 3.2.5). -/
theorem su3RootGradedIndex_of_base
    (B : ValuationBuildingData (HermitianRoot.SchemeModel.groupScheme F E H w hw))
    (c : relativeRoots B.i) (ψ : B.Apartment →ᵃ[ℝ] ℝ) (hψ : ψ.linear = rootForm B.i c) :
    (B.apartment.affineRootGroupPlus c ψ).relIndex (B.affineRootGroup c ψ) =
      Nat.card 𝓀[F] ^
        ((if ψ ∈ B.affineRoots then
            (if 2 • (c : characterLattice B.S) ∈ relativeRoots B.i ∧
                IsUnramifiedLocalQuadratic F E then 2 else 1)
          else 0) +
         (if 2 • (c : characterLattice B.S) ∈ relativeRoots B.i ∧
             (2 : ℝ) • ψ ∈ B.affineRoots then 1 else 0)) := by
  have hG := B.isConnectedReductive
  have hi := B.isMaximalSplitTorus
  let Z := B.centralizer
  have : IsAffineHom B.S.toGrp.X.hom := hi.isSplitSubtorus.1.isAffineHom
  have : IsAffine B.S.toGrp.X.left := isAffine_of_isAffineHom B.S.toGrp.X.hom
  have : IsAffine (HermitianRoot.SchemeModel.groupScheme F E H w hw).X.left :=
    isAffine_of_isAffineHom (HermitianRoot.SchemeModel.groupScheme F E H w hw).X.hom
  have : IsClosedImmersion Z.j.hom.hom.left := Z.isClosedSubgroup
  have : IsAffine Z.Z.X.left := isAffine_of_isAffineHom Z.j.hom.hom.left
  have : FiniteDimensional F E :=
    .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]; decide)
  -- Conjugate `S` onto the split diagonal torus.
  obtain ⟨g, e, he⟩ := (maximalSplitTorusConjugacy F _ hG).1 B.S (Gm (Spec (CommRingCat.of F)))
    B.i (HermitianRoot.SchemeModel.cocharacter F E H w hw) hi
    (HermitianRoot.SchemeModel.isMaximalSplitTorus_cocharacter F E H w hw)
  have hZ : IsTorus Z.Z := HermitianRoot.SchemeModel.isTorus_of_isRepresentedBy_torusCentralizer
    (HermitianRoot.SchemeModel.isRepresentedBy_conj Z g e he)
  set b := HermitianRoot.SchemeModel.conjRoot e with hbdef
  -- The relative roots are `±b, ±2b`.
  let σ : B.S ≅ Gm (Spec (CommRingCat.of F)) :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  have hσ : B.i ≫ ((HermitianRoot.SchemeModel.groupScheme F E H w hw).innerIso g).hom =
      CommGroupScheme.groupHom σ.hom ≫ HermitianRoot.SchemeModel.cocharacter F E H w hw := he
  have himg := relativeRoots_image_of_transport σ _ hσ
  rw [HermitianRoot.SchemeModel.relativeRoots_cocharacter] at himg
  let cσ := characterLattice.congr σ
  have ha : cσ.symm (𝟙 (Gm (Spec (CommRingCat.of F)))) = -b := by
    change σ.hom ≫ 𝟙 _ = -(-(Additive.ofMul e.hom : rationalCharacters B.S.toGrp))
    rw [Category.comp_id, neg_neg]
  have hmem : ∀ χ : characterLattice B.S, χ ∈ relativeRoots B.i ↔
      χ = b ∨ χ = -b ∨ χ = 2 • b ∨ χ = -(2 • b) := by
    intro χ
    have h1 : χ ∈ relativeRoots B.i ↔ cσ χ ∈ cσ '' relativeRoots B.i :=
      (cσ.injective.mem_set_image).symm
    rw [h1, himg]
    have e' : ∀ ψ : characterLattice (Gm (Spec (CommRingCat.of F))),
        cσ χ = ψ ↔ χ = cσ.symm ψ := fun ψ => cσ.eq_symm_apply.symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e', map_neg, map_nsmul, ha, neg_neg,
      smul_neg]
    tauto
  have hb : b ∈ relativeRoots B.i := (hmem b).2 (Or.inl rfl)
  have h2b : 2 • b ∈ relativeRoots B.i := (hmem _).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hroots : ∀ c' ∈ relativeRoots B.i, c' = b ∨ c' = -b ∨ c' = 2 • b ∨ c' = -(2 • b) :=
    fun c' h => (hmem c').1 h
  have hcb : gmEndEquiv F (cσ b) = -1 := by
    rw [← neg_neg b, ← ha, map_neg, cσ.apply_symm_apply, map_neg, gmEndEquiv_id]
  have hind : b ∈ RelativeRoot.indivisibleRoots B.i := by
    refine ⟨hb, ?_⟩
    intro c' hc' m hm hmc
    have hv := congrArg (fun χ => gmEndEquiv F (cσ χ)) hmc
    simp only [map_nsmul, hcb, nsmul_eq_mul] at hv
    rcases hroots c' hc' with rfl | rfl | rfl | rfl <;>
      simp only [map_neg, map_nsmul, hcb, nsmul_eq_mul, smul_neg] at hv <;> omega
  -- Rank-one coordinates for `b`.
  have : IsAffine (Z.asTorus hZ).toGrp.X.left := ‹IsAffine Z.Z.X.left›
  obtain ⟨C, hn⟩ := algebraicSU3RootCoordinatesExistence F _ hG B.S (Z.asTorus hZ) B.i Z.j Z.s hi
    hZ Z.isRepresentedBy Z.comp_eq b hind h2b
  -- The coordinate valuation.
  set v := FML.normalizedMultiplicativeValuation F with hvdef
  have hH := normalizedMultiplicativeValuation_isHenselian F
  set wC := FieldTheory.henselianSeparableAddValuation v hH C.extension with hwCdef
  have hwc : IntegerValuation.IsNormCalibrated v wC :=
    IntegerValuation.isNormCalibrated_henselianSeparableAddValuation hH C.extension
  have hbar : ∀ t, wC ((SU3Root.fieldInvolution C.base C.extension).bar t) = wC t :=
    SU3Root.henselianSeparableAddValuation_quadratic_bar F C.base C.extension v hH
  let A := B.apartment.reindexOrder (IntegerValuation.order_normalized F).symm
  have hA : IntegerValuation.IsOmegaCompatible v A Z :=
    (KPApartmentData.isOmegaCompatible_normalized F B.apartment Z).2 B.isOmegaCompatible
  -- The values of the coordinate valuation through the character of the centralizer.
  set α := HermitianRoot.SchemeModel.conjCharacter Z g e he with hαdef
  have hα := HermitianRoot.SchemeModel.characterRestrict_conjCharacter Z g e he
  have hnorm : ∀ z : rationalPoints Z.Z, IntegerValuation.characterNormOrder v α z =
      ((Plancherel.fieldOrderUnits F (Units.map (Algebra.norm F : E →* F)
        (rationalCharacterEval α (GaloisPointComparison.rationalExtend F E Z.Z z)))).toAdd : ℝ) /
          2 := by
    intro z
    unfold IntegerValuation.characterNormOrder
    rw [IntegerValuation.order_normalized, Algebra.IsQuadraticExtension.finrank_eq_two F E]
    rfl
  have hcoroot : ∀ t : C.extensionˣ, wC (t : C.extension) =
      (IntegerValuation.characterNormOrder v α (C.corootPoint t) : WithTop ℝ) := by
    intro t
    refine (C.eval_corootPoint Z.bijective hwc hbar t).symm.trans ?_
    exact congrArg (fun r : ℝ => (r : WithTop ℝ))
      (IntegerValuation.characterNormOrder_eq_eval v Z.s Z.bijective hα _).symm
  have hchar : ∀ z : rationalPoints Z.Z,
      wC (rationalCharacterEval C.positive.character
        (GaloisPointComparison.rationalExtend F C.extension Z.Z z) : C.extension) =
      (IntegerValuation.characterNormOrder v α z : WithTop ℝ) := by
    intro z
    refine (hwc.apply_rationalCharacterEval C.positive.character z).trans ?_
    exact congrArg (fun r : ℝ => (r : WithTop ℝ))
      ((IntegerValuation.characterNormOrder_eq_eval v Z.s Z.bijective
        C.positive.restriction z).trans
          (IntegerValuation.characterNormOrder_eq_eval v Z.s Z.bijective hα z).symm)
  -- A uniformizer of `F` has coordinate value one.
  obtain ⟨ϖ, hϖ⟩ := exists_fieldOrderUnits_eq_one F
  have hϖL : wC (algebraMap F C.extension ϖ) = ((1 : ℝ) : WithTop ℝ) := by
    rw [FieldTheory.henselianSeparableAddValuation_base v hH C.extension ϖ.ne_zero, hϖ]
    norm_num
  have hunit : ∃ π : C.base, wC (algebraMap C.base C.extension π) = ((1 : ℝ) : WithTop ℝ) := by
    refine ⟨algebraMap F C.base ϖ, ?_⟩
    rw [← IsScalarTower.algebraMap_apply, hϖL]
  -- The base of the coordinate tower is `F`.
  have hϖ2 : (ϖ : F) ^ 2 ≠ 1 := by
    intro h
    have h1 := congrArg (fun t => wC (algebraMap F C.extension t)) h
    simp only [map_pow, map_one, AddValuation.map_one, AddValuation.map_pow, hϖL] at h1
    rw [← WithTop.coe_nsmul, ← WithTop.coe_zero, WithTop.coe_inj] at h1
    norm_num at h1
  have hsurj : Function.Surjective (algebraMap F C.base) :=
    AlgebraicSU3RootCoordinates.algebraMap_base_surjective Z g e he hZ C hi ϖ hϖ2
  have hfin : Module.finrank F C.extension = 2 := by
    have hbij : Function.Bijective (algebraMap F C.base) :=
      ⟨(algebraMap F C.base).injective, hsurj⟩
    have h1 : Module.finrank F C.base = 1 := by
      rw [← (AlgEquiv.ofBijective (Algebra.ofId F C.base) hbij).toLinearEquiv.finrank_eq,
        Module.finrank_self]
    rw [← Module.finrank_mul_finrank F C.base C.extension, h1, one_mul,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  -- The residue indices.
  have hv : Function.Surjective v := FML.normalizedMultiplicativeValuation_surjective F
  have hq : SU3Root.residueIndex (wC.comap (algebraMap F C.extension)) = Nat.card 𝓀[F] :=
    FieldTheory.residueIndex_comap_algebraMap_localField F hH C.extension
  have hK : SU3Root.residueIndex (wC.comap (algebraMap C.base C.extension)) =
      Nat.card 𝓀[F] := by
    rw [← SU3Root.residueIndex_comap_of_surjective _ hsurj, ← AddValuation.comap_comp,
      ← IsScalarTower.algebraMap_eq, hq]
  have hL : SU3Root.residueIndex wC =
      Nat.card 𝓀[F] ^ (if IsUnramifiedLocalQuadratic F E then 2 else 1) := by
    by_cases hU : IsUnramifiedLocalQuadratic F E
    · simp only [hU, ↓reduceIte]
      have hint : ∀ y : C.extension, y ≠ 0 → ∃ n : ℤ, wC y = ((n : ℝ) : WithTop ℝ) := by
        intro y hy
        obtain ⟨m, hm⟩ := hU (rationalCharacterEval α
          (GaloisPointComparison.rationalExtend F E Z.Z (C.corootPoint (Units.mk0 y hy))))
        refine ⟨m, ?_⟩
        rw [show y = ((Units.mk0 y hy : C.extensionˣ) : C.extension) from rfl, hcoroot, hnorm,
          hm]
        congr 1
        push_cast
        ring
      rw [FieldTheory.residueIndex_of_integer_values v hH C.extension hv hint, hfin, hq]
    · simp only [hU, ↓reduceIte, pow_one]
      have hR : IsRamifiedLocalQuadratic F E := by
        unfold IsUnramifiedLocalQuadratic at hU
        push Not at hU
        obtain ⟨z, hz⟩ := hU
        exact ⟨z, Int.not_even_iff_odd.mp hz⟩
      have hN : SU3Root.IsNormalizedQuadraticValuation C.base C.extension wC :=
        { conjugation_eq := hbar
          base_int := by
            intro a ha
            obtain ⟨d, hd⟩ := hsurj a
            have hd0 : d ≠ 0 := by
              rintro rfl
              exact ha (by rw [← hd, map_zero])
            refine ⟨-WithZero.log (v d), ?_⟩
            rw [← hd, ← IsScalarTower.algebraMap_apply,
              FieldTheory.henselianSeparableAddValuation_base v hH C.extension hd0]
          exists_one := hunit }
      rcases hN.integral_or_ramified with hint | hram
      · exfalso
        obtain ⟨y, k₀, hk₀⟩ := hR
        obtain ⟨z, hz⟩ := HermitianRoot.SchemeModel.exists_conjCharacter_eval_eq Z g e he y
        obtain ⟨m, hm⟩ := hint _ (rationalCharacterEval C.positive.character
          (GaloisPointComparison.rationalExtend F C.extension Z.Z z)).ne_zero
        rw [hchar, hnorm, hz, hk₀, WithTop.coe_inj] at hm
        push_cast at hm
        have h2 : ((2 * k₀ + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
          push_cast
          linarith
        have h3 : 2 * k₀ + 1 = 2 * m := by exact_mod_cast h2
        omega
      · obtain ⟨π, hπ⟩ := hram.exists_half
        rw [FieldTheory.residueIndex_of_half_integer_values v hH C.extension hv hfin
          (fun y hy => hram.exists_half_integer hy) ⟨π, hπ⟩, hq]
  -- The graded indices on the reindexed apartment.
  have hkey : ∀ ψ' : A.Apartment →ᵃ[ℝ] ℝ, ψ'.linear = rootForm B.i c →
      (A.affineRootGroupPlus c ψ').relIndex (A.affineRootGroup c ψ') =
        Nat.card 𝓀[F] ^
          ((if ψ' ∈ A.affineRoots then
              (if 2 • (c : characterLattice B.S) ∈ relativeRoots B.i ∧
                  IsUnramifiedLocalQuadratic F E then 2 else 1)
            else 0) +
           (if 2 • (c : characterLattice B.S) ∈ relativeRoots B.i ∧
               (2 : ℝ) • ψ' ∈ A.affineRoots then 1 else 0)) := by
    intro ψ' hψ'
    rw [AlgebraicSU3RootCoordinates.relIndex_affineRootGroupPlus_eq_residueIndex Z hZ C A hA hG
      hi hb h2b hroots hn hwc hbar c ψ' hψ', hL, hK, pow_add]
    congr 1
    · by_cases hP : ψ' ∈ A.affineRoots <;>
        by_cases hD : 2 • (c : characterLattice B.S) ∈ relativeRoots B.i <;>
        by_cases hU : IsUnramifiedLocalQuadratic F E <;>
        simp only [hP, hD, hU, and_true, and_false, ↓reduceIte, pow_one, pow_zero]
    · by_cases hD : 2 • (c : characterLattice B.S) ∈ relativeRoots B.i ∧
          (2 : ℝ) • ψ' ∈ A.affineRoots
      · simp only [hD, and_self, ↓reduceIte, pow_one]
      · simp only [hD, ↓reduceIte, pow_zero]
  exact KPApartmentData.relIndex_affineRootGroupPlus_of_reindexOrder B.apartment
    (IntegerValuation.order_normalized F).symm c
    (fun P Q => Nat.card 𝓀[F] ^
      ((if P then
          (if 2 • (c : characterLattice B.S) ∈ relativeRoots B.i ∧
              IsUnramifiedLocalQuadratic F E then 2 else 1)
        else 0) +
       (if 2 • (c : characterLattice B.S) ∈ relativeRoots B.i ∧ Q then 1 else 0)))
    hkey ψ hψ

end Graded

/-- **Graded indices of the affine root groups of `SU_3`** (`SU3RootGradedIndexStatement`,
KP Lemma 3.2.5). -/
theorem su3RootGradedIndex : SU3RootGradedIndexStatement.{u} := by
  intro F _ _ _ _ E _ _ _ _ H w hw B b ψ hψ
  exact su3RootGradedIndex_of_base B b ψ hψ

end Langlands.Geometry.Building
