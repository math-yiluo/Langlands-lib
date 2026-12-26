import Langlands.Endoscopy.Weighted.RaoGrading
import Langlands.Endoscopy.Weighted.TriangularOrbitProof
import Langlands.GroupScheme.Rational.GenericLieWeights
import Langlands.GroupScheme.GmBasePointCharacter
import Langlands.Representation.Exponents.RepresentedSameLeviNormalizerProof
import Langlands.Geometry.Building.KPParahoricContractionProof

/-! # Proof of the filtration statement for the orbit polynomial -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

universe t

namespace RaoGrading

section Graded

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
  {E : ℤ → Submodule F L} {h : L}

/-- The decreasing filtration step `n`: the sum of the spaces `E m` with `n ≤ m`. -/
def filt (E : ℤ → Submodule F L) (n : ℤ) : Submodule F L :=
  ⨆ m : ℤ, ⨆ (_ : n ≤ m), E m

theorem mem_filt_of_mem {n m : ℤ} (hnm : n ≤ m) {x : L} (hx : x ∈ E m) : x ∈ filt E n :=
  (le_iSup₂_of_le m hnm le_rfl : E m ≤ filt E n) hx

theorem filt_le_filt {n m : ℤ} (hnm : n ≤ m) : filt E m ≤ filt E n :=
  iSup₂_le fun k hk => le_iSup₂_of_le k (hnm.trans hk) le_rfl

variable (hE : ∀ (n : ℤ) (y : L), y ∈ E n ↔ ⁅h, y⁆ = (n : F) • y)
include hE

/-- The eigenspaces of `ad h` multiply additively. -/
theorem bracket_mem {p q : ℤ} {a b : L} (ha : a ∈ E p) (hb : b ∈ E q) :
    ⁅a, b⁆ ∈ E (p + q) := by
  rw [hE] at ha hb ⊢
  rw [leibniz_lie, ha, hb, smul_lie, lie_smul, Int.cast_add, add_smul]

/-- The filtration is multiplicative for the bracket. -/
theorem bracket_mem_filt {n m : ℤ} {a b : L} (ha : a ∈ filt E n) (hb : b ∈ filt E m) :
    ⁅a, b⁆ ∈ filt E (n + m) := by
  have h1 : ∀ q, m ≤ q → ∀ b ∈ E q, ∀ a ∈ filt E n, ⁅a, b⁆ ∈ filt E (n + m) := by
    intro q hq b hb
    have hle : filt E n ≤ (filt E (n + m)).comap (LieAlgebra.ad F L b) := by
      refine iSup₂_le fun p hp a ha => Submodule.mem_comap.mpr ?_
      rw [LieAlgebra.ad_apply]
      exact mem_filt_of_mem (show n + m ≤ q + p by omega) (bracket_mem hE hb ha)
    intro a ha
    rw [← lie_skew]
    exact neg_mem (by simpa only [Submodule.mem_comap, LieAlgebra.ad_apply] using hle ha)
  have hle : filt E m ≤ (filt E (n + m)).comap (LieAlgebra.ad F L a) := by
    refine iSup₂_le fun q hq b hb => Submodule.mem_comap.mpr ?_
    rw [LieAlgebra.ad_apply]
    exact h1 q hq b hb a ha
  simpa only [Submodule.mem_comap, LieAlgebra.ad_apply] using hle hb

variable [CharZero F] {β : LinearMap.BilinForm F L}

/-- An invariant form pairs the weights `a` and `b` trivially unless `a + b = 0`. -/
theorem pair_eq_zero (hβ : β.lieInvariant L) {a b : ℤ} (hab : a + b ≠ 0) {x y : L}
    (hx : x ∈ E a) (hy : y ∈ E b) : β x y = 0 := by
  have hinv := hβ h x y
  rw [(hE a x).mp hx, (hE b y).mp hy] at hinv
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hinv
  have h0 : ((a + b : ℤ) : F) * β x y = 0 := by
    push_cast
    linear_combination hinv
  exact (mul_eq_zero.mp h0).resolve_left (Int.cast_ne_zero.mpr hab)

/-- Sums of weight spaces with no opposite weights are orthogonal. -/
theorem pair_eq_zero_of_iSup (hβ : β.lieInvariant L) (P Q : ℤ → Prop)
    (hPQ : ∀ a b, P a → Q b → a + b ≠ 0) {x y : L} (hx : x ∈ ⨆ a, ⨆ (_ : P a), E a)
    (hy : y ∈ ⨆ b, ⨆ (_ : Q b), E b) : β x y = 0 := by
  have h1 : ∀ b, Q b → ∀ y ∈ E b, (⨆ a, ⨆ (_ : P a), E a) ≤ LinearMap.ker (LinearMap.flip β y) := by
    intro b hb y hy
    refine iSup₂_le fun a ha x hx => ?_
    rw [LinearMap.mem_ker, LinearMap.flip_apply]
    exact pair_eq_zero hE hβ (hPQ a b ha hb) hx hy
  have h2 : (⨆ b, ⨆ (_ : Q b), E b) ≤ LinearMap.ker (β x) := by
    refine iSup₂_le fun b hb y hy => ?_
    rw [LinearMap.mem_ker]
    have := h1 b hb y hy hx
    rwa [LinearMap.mem_ker, LinearMap.flip_apply] at this
  exact h2 hy

omit hE [CharZero F] in
/-- The whole space splits into the weights below `N` and the filtration step `N`. -/
theorem top_le_sup (htop : ⨆ n, E n = ⊤) (N : ℤ) :
    ⊤ ≤ (⨆ m, ⨆ (_ : m < N), E m) ⊔ filt E N := by
  rw [← htop]
  refine iSup_le fun m => ?_
  rcases lt_or_ge m N with hm | hm
  · exact le_sup_of_le_left (le_iSup₂_of_le m hm le_rfl)
  · exact le_sup_of_le_right (le_iSup₂_of_le m hm le_rfl)

/-- The orthogonal of the filtration step `n` is the step `1 - n`. -/
theorem orthogonal_filt (htop : ⨆ n, E n = ⊤) (hβ : β.lieInvariant L)
    (hnd : β.Nondegenerate) (n : ℤ) : β.orthogonal (filt E n) = filt E (1 - n) := by
  have hge : filt E (1 - n) ≤ β.orthogonal (filt E n) := fun y hy =>
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx =>
      pair_eq_zero_of_iSup hE hβ (fun a => n ≤ a) (fun b => 1 - n ≤ b)
        (fun a b ha hb => by omega) hx hy
  refine le_antisymm (fun y hy => ?_) hge
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (top_le_sup htop (1 - n) (Submodule.mem_top : y ∈ ⊤))
  have ha' : a ∈ β.orthogonal (filt E n) := by
    have := Submodule.sub_mem _ hy (hge hb)
    rwa [add_sub_cancel_right] at this
  have hatop : a ∈ β.orthogonal ⊤ := by
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x _ => ?_
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp (top_le_sup htop n (Submodule.mem_top : x ∈ ⊤))
    rw [map_add, LinearMap.add_apply, LinearMap.BilinForm.mem_orthogonal_iff.mp ha' d hd,
      add_zero]
    exact pair_eq_zero_of_iSup hE hβ (fun k => k < n) (fun m => m < 1 - n)
      (fun a b ha hb => by omega) hc ha
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot hnd, Submodule.mem_bot] at hatop
  rw [hatop, zero_add]
  exact hb

section Projection

variable (hint : DirectSum.IsInternal E)

/-- The projection to the weight `n` component. -/
def proj (n : ℤ) : L →ₗ[F] L := weightComponentProjection E hint n

omit hE [CharZero F] in
theorem proj_mem (n : ℤ) (x : L) : proj hint n x ∈ E n := by
  let := hint.chooseDecomposition
  exact (DirectSum.component F ℤ (fun j => E j) n (DirectSum.decomposeLinearEquiv E x)).property

omit [CharZero F] in
/-- The bracket with an element of weight two shifts the components by two. -/
theorem lie_proj {X : L} (hX : X ∈ E 2) (n : ℤ) (v : L) :
    ⁅X, proj hint n v⁆ = proj hint (n + 2) ⁅X, v⁆ := by
  have hv : v ∈ ⨆ m, E m := by rw [hint.submodule_iSup_eq_top]; exact Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem m x hx =>
    have hXx : ⁅X, x⁆ ∈ E (m + 2) := by rw [add_comm]; exact bracket_mem hE hX hx
    by_cases hm : m = n
    · subst hm
      rw [proj, proj, weightComponentProjection_of_mem E hint m hx,
        weightComponentProjection_of_mem E hint _ hXx]
    · rw [proj, proj, weightComponentProjection_of_mem_ne E hint n hx hm,
        weightComponentProjection_of_mem_ne E hint _ hXx (by omega), lie_zero]
  | zero => simp only [map_zero, lie_zero]
  | add x y _ _ hx hy => rw [map_add, lie_add, hx, hy, lie_add, map_add]

/-- Pairing against weight `d` only sees the component of weight `-d`. -/
theorem pair_proj (hβ : β.lieInvariant L) {d : ℤ} {y : L} (hy : y ∈ E d) (v : L) :
    β v y = β (proj hint (-d) v) y := by
  have hv : v ∈ ⨆ m, E m := by rw [hint.submodule_iSup_eq_top]; exact Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem m x hx =>
    by_cases hm : m = -d
    · subst hm
      rw [proj, weightComponentProjection_of_mem E hint _ hx]
    · rw [proj, weightComponentProjection_of_mem_ne E hint _ hx hm, map_zero,
        LinearMap.zero_apply]
      exact pair_eq_zero hE hβ (by omega) hx hy
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y' _ _ hx hy' => rw [map_add, LinearMap.add_apply, hx, hy', map_add, map_add,
      LinearMap.add_apply]

end Projection

/-- In the presence of an `sl₂`-triple through `h` (or in the zero case), every element of
positive weight `d` is a bracket with `X` of an element of weight `d - 2`. -/
theorem exists_lie_eq [Module.Finite F L] (hind : iSupIndep E) (htop : ⨆ n, E n = ⊤)
    (hβ : β.lieInvariant L) (hnd : β.Nondegenerate) {X : L}
    (hX : (∃ Y, IsSl2Triple h X Y) ∨ (X = 0 ∧ h = 0)) {d : ℤ} (hd : 1 ≤ d) {y : L}
    (hy : y ∈ E d) : ∃ z ∈ E (d - 2), ⁅X, z⁆ = y := by
  rcases hX with ⟨Y, t⟩ | ⟨rfl, rfl⟩
  swap
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    have h0 := (hE d y).mp hy
    rw [zero_lie] at h0
    have h1 := (smul_eq_zero.mp h0.symm).resolve_left (Int.cast_ne_zero.mpr (by omega))
    rw [lie_zero, h1]
  have hint : DirectSum.IsInternal E :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  have hX2 : X ∈ E 2 := (hE 2 X).mpr (by rw [t.lie_h_e_smul F]; norm_num)
  let _ : IsNoetherian F L := isNoetherian_of_isNoetherianRing_of_finite F L
  have prim : ∀ m : ℤ, m < 0 → ∀ z ∈ E m, ⁅X, z⁆ = 0 → z = 0 := by
    intro m hm z hz hXz
    by_contra hz0
    have P : t.HasPrimitiveVectorWith z (m : F) := ⟨hz0, (hE m z).mp hz, hXz⟩
    obtain ⟨k, hk⟩ := P.exists_nat
    have : m = k := by exact_mod_cast hk
    omega
  let T : L →ₗ[F] L := LieAlgebra.ad F L X
  have hTle : LinearMap.range T ≤ β.orthogonal (LinearMap.ker T) := by
    rintro _ ⟨w, rfl⟩
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr fun k hk => ?_
    rw [LinearMap.mem_ker] at hk
    have hinv := hβ X k w
    change β (T k) w = -β k (T w) at hinv
    rw [hk, map_zero, LinearMap.zero_apply] at hinv
    exact (neg_eq_zero.mp hinv.symm)
  have hTeq : LinearMap.range T = β.orthogonal (LinearMap.ker T) := by
    refine Submodule.eq_of_le_of_finrank_eq hTle ?_
    rw [LinearMap.BilinForm.finrank_orthogonal hnd, ← LinearMap.finrank_range_add_finrank_ker T]
    omega
  have hyorth : y ∈ β.orthogonal (LinearMap.ker T) := by
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr fun k hk => ?_
    rw [pair_proj hE hint hβ hy k]
    have hk0 : proj hint (-d) k = 0 := by
      refine prim (-d) (by omega) _ (proj_mem hint _ k) ?_
      rw [lie_proj hE hint hX2]
      have : ⁅X, k⁆ = 0 := hk
      rw [this, map_zero]
    rw [hk0, map_zero, LinearMap.zero_apply]
  rw [← hTeq] at hyorth
  obtain ⟨w, hw⟩ := hyorth
  refine ⟨proj hint (d - 2) w, proj_mem hint _ w, ?_⟩
  rw [lie_proj hE hint hX2, sub_add_cancel]
  change proj hint d (T w) = y
  rw [hw, proj, weightComponentProjection_of_mem E hint d hy]

/-- Bracket with `X` maps the filtration step `n ≥ -1` onto the step `n + 2`. -/
theorem image_filt [Module.Finite F L] (hind : iSupIndep E) (htop : ⨆ n, E n = ⊤)
    (hβ : β.lieInvariant L) (hnd : β.Nondegenerate) {X : L}
    (hX : (∃ Y, IsSl2Triple h X Y) ∨ (X = 0 ∧ h = 0)) (hX2 : X ∈ E 2) {n : ℤ} (hn : -1 ≤ n) :
    (fun a => ⁅X, a⁆) '' (filt E n : Set L) = filt E (n + 2) := by
  refine Set.Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨a, ha, rfl⟩
    rw [add_comm]
    exact bracket_mem_filt hE (mem_filt_of_mem le_rfl hX2) ha
  · have hle : filt E (n + 2) ≤ (filt E n).map (LieAlgebra.ad F L X) := by
      refine iSup₂_le fun d hd y hy => ?_
      obtain ⟨z, hz, hXz⟩ := exists_lie_eq hE hind htop hβ hnd hX (by omega) hy
      exact Submodule.mem_map.mpr ⟨z, mem_filt_of_mem (by omega) hz, by
        rw [LieAlgebra.ad_apply, hXz]⟩
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp (hle hy)
    exact ⟨a, ha, by rw [LieAlgebra.ad_apply]⟩

end Graded

section Concrete

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory Opposite

set_option backward.isDefEq.respectTransparency false

variable {F : Type t} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The weight spaces of the power characters along a cocharacter are independent. -/
theorem independent [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    iSupIndep (fun n : ℤ => weightSpace χ (Gm.powerHom (Spec (CommRingCat.of F)) n)) := by
  classical
  exact (isInternal_weightSpace_of_isSplitTorus F G _ isSplitTorus_gm χ).submodule_iSupIndep.comp
    (Gm.powerHom_injective F)

/-- The identity homomorphism acts trivially on Lie algebras. -/
theorem targetMapLinear_id [IsAffineHom G.X.hom] (v : RationalLie.Space G) :
    Lie.targetMapLinear (𝟙 G) F v = v := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change v.toMul.val ≫ (𝟙 G : G ⟶ G).hom.hom = v.toMul.val
  rw [Grp.id_hom_hom, Category.comp_id]

/-- The point `χ(c)` acts on a vector of weight two by `c ^ 2`. -/
theorem cocharacter_smul_of_mem [IsAffineHom G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) {c : F} (hc : c ≠ 0) {X : RationalLie.Space G}
    (hX : X ∈ weightSpace χ (Gm.powerHom _ 2)) :
    rationalPoints.map χ (gmBasePoint (Units.mk0 c hc)) • X = (c ^ 2) • X := by
  have hact : rationalPoints.map χ (gmBasePoint (Units.mk0 c hc)) • X =
      adjoint G F (AffineWeil.sectionsCoeffEquiv F _ (gmBasePoint (Units.mk0 c hc)) ≫ χ.hom.hom)
        X := by
    rw [← AffineWeil.sectionsCoeffEquiv_target]
    rfl
  have hw := mem_weightSpace.mp hX F (GroupScheme.constantPoint
    (Gm (Spec (CommRingCat.of F))).toGrp (gmBasePoint (Units.mk0 c hc))
      ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of (CommRingCat.of F) F))))
  have hid : lieKernelMapLinear G (Algebra.ofId F F) X = X :=
    congrArg Additive.ofMul (lieKernelMap_id G X.toMul)
  rw [hid, characterValue_powerHom_constantPoint_gmBasePoint,
    Langlands.Geometry.Building.constantPoint_eq_sectionsCoeffEquiv] at hw
  rw [hact, hw]
  congr 1

end Concrete

end RaoGrading

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
open RaoGrading in
/-- The filtration statement for the orbit polynomial. -/
theorem raoGrading : RaoGradingStatement.{t} := by
  intro F _ _ G _ _ χ X β _ hnd hβ hX W
  let E : ℤ → Submodule F (RationalLie.Space G) := fun n => weightSpace χ (Gm.powerHom _ n)
  have hE : ∀ (n : ℤ) (y : RationalLie.Space G),
      y ∈ E n ↔ ⁅Lie.cocharacterLieVector χ, y⁆ = (n : F) • y :=
    fun n y => Lie.mem_weightSpace_powerHom_iff χ n y
  have hind : iSupIndep E := independent χ
  have htop : ⨆ n, E n = ⊤ := Lie.iSup_weightSpace_powerHom_eq_top χ
  have hWE : ∀ n, W n = filt E n := fun n => rfl
  have hX2 : X ∈ E 2 := by
    rcases hX with ⟨Y, t⟩ | ⟨rfl, _⟩
    · exact (hE 2 X).mpr (by rw [t.lie_h_e_smul F]; norm_num)
    · exact Submodule.zero_mem _
  have claim5 : ∀ y ∈ W 3, ∃ u ∈ (Dynamic.unipotent χ).rationalPoints, u • X = X + y := by
    intro y hy
    have hgraded : (⊤ : Submodule F (RationalLie.Space G)) ≤
        ⨆ m : ℤ, ⊤ ⊓ weightSpace (χ ≫ 𝟙 G) (Gm.powerHom _ m) := by
      simp only [Category.comp_id, top_inf_eq]
      exact htop.ge
    have hdiff : ∀ i : ℤ, 1 ≤ i → ∀ y ∈ ⊤ ⊓ weightSpace (χ ≫ 𝟙 G) (Gm.powerHom _ (i + 2)),
        ∃ z ∈ weightSpace χ (Gm.powerHom _ i), ⁅Lie.targetMapLinear (𝟙 G) F z, X⁆ = y := by
      intro i hi y hy
      rw [Category.comp_id] at hy
      obtain ⟨z, hz, hXz⟩ := exists_lie_eq hE hind htop hβ hnd hX (d := i + 2) (by omega)
        (Submodule.neg_mem _ hy.2)
      rw [add_sub_cancel_right] at hz
      refine ⟨z, hz, ?_⟩
      rw [targetMapLinear_id, ← lie_skew, hXz, neg_neg]
    have hx : X ∈ weightSpace (χ ≫ 𝟙 G) (Gm.powerHom _ 2) := by
      rw [Category.comp_id]; exact hX2
    obtain ⟨u, hu, huX⟩ := RationalLie.triangularOrbit_of_graded (𝟙 G) χ ⊤ X Submodule.mem_top hx
      (fun _ _ _ => Submodule.mem_top) hgraded hdiff y
      ⟨Submodule.mem_top, by rw [Category.comp_id]; exact hy⟩
    refine ⟨u, hu, ?_⟩
    rwa [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] at huX
  refine ⟨hX2, fun n => ?_, fun n m a ha b hb => ?_, fun n hn => ?_, claim5, ?_⟩
  · rw [hWE, hWE]
    exact orthogonal_filt hE htop hβ hnd n
  · exact bracket_mem_filt hE ha hb
  · exact image_filt hE hind htop hβ hnd hX hX2 hn
  · intro c hc y hy
    let t : rationalPoints G := rationalPoints.map χ (gmBasePoint (Units.mk0 c hc))
    have htP : t ∈ (Dynamic.parabolic χ).rationalPoints :=
      Dynamic.centralizer_le_parabolic χ _ (Langlands.Aubert.General.RepresentedParabolic.cocharacter_point_mem_centralizer χ _)
    have htX : t • X = (c ^ 2) • X := cocharacter_smul_of_mem χ hc hX2
    obtain ⟨u, hu, huX⟩ := claim5 ((c ^ 2)⁻¹ • y) (Submodule.smul_mem _ _ hy)
    refine ⟨u * t, Subgroup.mul_mem _ (Dynamic.unipotent_le_parabolic χ _ hu) htP, ?_⟩
    rw [mul_smul, htX]
    change adjoint G F (AffineWeil.sectionsCoeffEquiv F G u) ((c ^ 2) • X) = _
    rw [map_smul]
    change (c ^ 2) • (u • X) = _
    rw [huX, smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hc), one_smul]

end Langlands.Endoscopy.Weighted.Unramified
