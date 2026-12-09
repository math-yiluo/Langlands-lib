import Langlands.Representation.Archimedean.FiniteCoverExponential
import Langlands.Representation.Archimedean.ParabolicRootDecomposition
import Langlands.Representation.RealReductive.IwasawaDecompositionProof
import Langlands.Representation.RealReductive.ParabolicLanglands

/-!
# Iwasawa coordinates on finite central covers

The split and unipotent coordinates lift by the exponential. The remaining
compact coordinate lies in the preimage of the maximal compact subgroup.
-/

namespace Langlands.RealReductive.RealReductiveGroup

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G)

/-- Iwasawa multiplication in the lifted exponential coordinates. -/
noncomputable def coverIwasawaMap (a : LieSubalgebra ℝ R.lieAlgebra) (H : a)
    (x : a × R.iwasawaNilpotentSpace (H : R.lieAlgebra) × R.coverMaximalCompact p) : E :=
  R.coverExp p (x.1 : R.lieAlgebra) * R.coverExp p (x.2.1 : R.lieAlgebra) * (x.2.2 : E)

/-- The Iwasawa homeomorphism of the linear group lifts to the cover. -/
theorem exists_coverIwasawaHomeomorph (hp : IsFiniteCentralCover p)
    (a : LieSubalgebra ℝ R.lieAlgebra) (ha : R.IsMaximalAbelianSubspace a)
    (H : a) (hH : R.IsRestrictedRegular a H) :
    ∃ Φ : (a × R.iwasawaNilpotentSpace (H : R.lieAlgebra) × R.coverMaximalCompact p) ≃ₜ E,
      ⇑Φ = R.coverIwasawaMap p a H := by
  obtain ⟨⟨Φ, hΦ⟩, _⟩ := iwasawaDecomposition 𝔸 G R a ha H hH
  let base (g : E) := Φ.symm (p g)
  let liftAN (g : E) :=
    R.coverExp p ((base g).1 : R.lieAlgebra) * R.coverExp p ((base g).2.1 : R.lieAlgebra)
  have hfact (g : E) : p (liftAN g) * ((base g).2.2 : G) = p g := by
    change p (R.coverExp p ((base g).1 : R.lieAlgebra) *
      R.coverExp p ((base g).2.1 : R.lieAlgebra)) * ((base g).2.2 : G) = p g
    rw [map_mul, R.project_coverExp p hp, R.project_coverExp p hp]
    change R.iwasawaMap a H (base g) = p g
    rw [← hΦ]
    exact Φ.apply_symm_apply _
  have hk (g : E) : (liftAN g)⁻¹ * g ∈ R.coverMaximalCompact p := by
    change p ((liftAN g)⁻¹ * g) ∈ R.maximalCompact
    rw [map_mul, map_inv, ← hfact g, inv_mul_cancel_left]
    exact (base g).2.2.property
  let invMap (g : E) : a × R.iwasawaNilpotentSpace (H : R.lieAlgebra) × R.coverMaximalCompact p :=
    ((base g).1, (base g).2.1, ⟨(liftAN g)⁻¹ * g, hk g⟩)
  have hbase : Continuous base := Φ.symm.continuous.comp hp.isLocalHomeomorph.continuous
  have hexp := R.continuous_coverExp p hp
  refine ⟨{
    toFun := R.coverIwasawaMap p a H
    invFun := invMap
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, rfl⟩
  · intro x
    have hmem : p (x.2.2 : E) ∈ R.maximalCompact := x.2.2.property
    have hbase_lift : base (R.coverIwasawaMap p a H x) = (x.1, x.2.1, ⟨p x.2.2, hmem⟩) := by
      apply Φ.injective
      change Φ (Φ.symm (p (R.coverIwasawaMap p a H x))) = _
      rw [Φ.apply_symm_apply, show ∀ y, Φ y = R.iwasawaMap a H y from congrFun hΦ]
      simp only [coverIwasawaMap, iwasawaMap, map_mul, R.project_coverExp p hp]
    refine Prod.ext ?_ ?_
    · have hfst := congrArg Prod.fst hbase_lift
      exact hfst
    · refine Prod.ext ?_ ?_
      · have hsnd := congrArg (fun y => y.2.1) hbase_lift
        exact hsnd
      · apply Subtype.ext
        change (R.coverExp p ((base (R.coverIwasawaMap p a H x)).1 : R.lieAlgebra) *
          R.coverExp p ((base (R.coverIwasawaMap p a H x)).2.1 : R.lieAlgebra))⁻¹ *
          R.coverIwasawaMap p a H x = (x.2.2 : E)
        rw [hbase_lift]
        exact inv_mul_cancel_left _ _
  · intro g
    change liftAN g * ((liftAN g)⁻¹ * g) = g
    exact mul_inv_cancel_left _ _
  · exact ((hexp.comp (continuous_subtype_val.comp continuous_fst)).mul
      (hexp.comp (continuous_subtype_val.comp continuous_snd.fst))).mul
      (continuous_subtype_val.comp continuous_snd.snd)
  · have hAN : Continuous liftAN :=
      (hexp.comp (continuous_subtype_val.comp hbase.fst)).mul
      (hexp.comp (continuous_subtype_val.comp hbase.snd.fst))
    exact hbase.fst.prodMk (hbase.snd.fst.prodMk ((hAN.inv.mul continuous_id).subtype_mk hk))

end Langlands.RealReductive.RealReductiveGroup

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean
open scoped Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G)

/-- The parabolic nilradical viewed as a submodule of the Lie algebra of the group. -/
noncomputable abbrev nilradicalLieSpace : Submodule ℝ R.lieAlgebra :=
  P.nilradical.comap R.lieAlgebra.toSubmodule.subtype

private def splitLieProjection : P.splitLieSubalgebra →ₗ[ℝ] P.splitPart where
  toFun H := ⟨((H : R.lieAlgebra) : 𝔸), H.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def splitLieHomeomorph : P.splitPart ≃ₜ P.splitLieSubalgebra where
  toFun H := ⟨P.splitLieInclusion H, H.property⟩
  invFun := P.splitLieProjection
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private noncomputable def nilradicalHomeomorph :
    P.nilradicalLieSpace ≃ₜ R.iwasawaNilpotentSpace P.splitRegular :=
  Homeomorph.setCongr (congrArg (fun S : Submodule ℝ R.lieAlgebra => (S : Set R.lieAlgebra))
    P.nilradical_comap_eq_iwasawaNilpotentSpace)

private theorem splitExp_mem_leviSubgroup (X : P.splitPart) :
    R.exp (P.splitLieInclusion X) ∈ P.leviSubgroup :=
  P.splitSubgroup_le_leviSubgroup (P.exp_mem_splitSubgroup X.property)

private noncomputable def reverseNilradical (X : P.splitPart) (Y : P.nilradicalLieSpace) :
    P.nilradicalLieSpace :=
  ⟨-R.adjoint (R.exp (P.splitLieInclusion X)) (Y : R.lieAlgebra),
    P.nilradical.neg_mem (P.adjoint_mem_nilradical (P.splitExp_mem_leviSubgroup X) Y.property)⟩

private theorem reverseNilradical_neg_apply (X : P.splitPart) (Y : P.nilradicalLieSpace) :
    P.reverseNilradical (-X) (P.reverseNilradical X Y) = Y := by
  apply Subtype.ext
  change -R.adjoint (R.exp (P.splitLieInclusion (-X)))
    (-R.adjoint (R.exp (P.splitLieInclusion X)) (Y : R.lieAlgebra)) = Y
  rw [map_neg P.splitLieInclusion, R.exp_neg, map_neg, neg_neg, ← LinearEquiv.mul_apply,
    ← map_mul, inv_mul_cancel, map_one]
  rfl

private theorem continuous_reverseNilradical :
    Continuous (fun x : P.splitPart × P.nilradicalLieSpace => P.reverseNilradical x.1 x.2) := by
  let := moduleNormedRing 𝔸
  let f : P.splitPart × P.nilradicalLieSpace → 𝔸ˣ := fun z =>
    R.toUnits (R.exp (P.splitLieInclusion z.1))
  have hf : Continuous f :=
    R.isEmbedding.continuous.comp (R.continuous_exp.comp
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _))
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  change Continuous (fun z : P.splitPart × P.nilradicalLieSpace =>
    -((R.adjoint (R.exp (P.splitLieInclusion z.1)) z.2 : R.lieAlgebra) : 𝔸))
  simp_rw [R.coe_adjoint_apply]
  change Continuous (fun z : P.splitPart × P.nilradicalLieSpace =>
    -((f z : 𝔸) * ((z.2 : R.lieAlgebra) : 𝔸) * (f z)⁻¹))
  exact (((Units.continuous_val.comp hf).mul (continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_snd))).mul (Units.continuous_val.comp hf.inv)).neg

set_option maxHeartbeats 600000 in
private noncomputable def reverseIwasawaFactors :
    (R.coverMaximalCompact p × P.splitPart × P.nilradicalLieSpace) ≃ₜ
      (P.splitPart × P.nilradicalLieSpace × R.coverMaximalCompact p) := by
  let := moduleNormedRing 𝔸
  exact
    { toFun := fun x => (-x.2.1, P.reverseNilradical x.2.1 x.2.2, x.1⁻¹)
      invFun := fun x => (x.2.2⁻¹, -x.1, P.reverseNilradical x.1 x.2.1)
      left_inv := fun x => by simp [P.reverseNilradical_neg_apply]
      right_inv := fun x => by simp [P.reverseNilradical_neg_apply]
      continuous_toFun := continuous_snd.fst.neg.prodMk
        ((P.continuous_reverseNilradical.comp continuous_snd).prodMk continuous_fst.inv)
      continuous_invFun := by
        let D := P.splitPart × P.nilradicalLieSpace × R.coverMaximalCompact p
        have hAN : Continuous (fun x : D => (x.1, x.2.1)) :=
          continuous_fst.prodMk continuous_snd.fst
        have hK : Continuous (fun x : D => x.2.2⁻¹) := continuous_snd.snd.inv
        have hA : Continuous (fun x : D => -x.1) := continuous_fst.neg
        have hN : Continuous (fun x : D => P.reverseNilradical x.1 x.2.1) := by
          change Continuous ((fun z : P.splitPart × P.nilradicalLieSpace =>
            P.reverseNilradical z.1 z.2) ∘ (fun x : D => (x.1, x.2.1)))
          exact P.continuous_reverseNilradical.comp hAN
        exact hK.prodMk (hA.prodMk hN) }

/-- Multiplication of the lifted compact, split, and nilpotent coordinates in that order. -/
noncomputable def coverKANMap
    (x : R.coverMaximalCompact p × P.splitPart × P.nilradicalLieSpace) : E :=
  (x.1 : E) * P.coverA p x.2.1 * R.coverExp p (x.2.2 : R.lieAlgebra)

private theorem coverKANMap_inv (hp : IsFiniteCentralCover p)
    (x : R.coverMaximalCompact p × P.splitPart × P.nilradicalLieSpace) :
    R.coverExp p (P.splitLieInclusion (-x.2.1)) *
        R.coverExp p (P.reverseNilradical x.2.1 x.2.2 : R.lieAlgebra) * (x.1 : E)⁻¹ =
      (P.coverKANMap p x)⁻¹ := by
  change R.coverExp p (P.splitLieInclusion (-x.2.1)) *
    R.coverExp p (-R.adjoint (R.exp (P.splitLieInclusion x.2.1)) (x.2.2 : R.lieAlgebra)) *
    (x.1 : E)⁻¹ = _
  rw [map_neg P.splitLieInclusion, R.coverExp_neg p hp, R.coverExp_neg p hp,
    ← R.project_coverExp p hp (P.splitLieInclusion x.2.1), R.coverExp_adjoint p hp]
  change (R.coverExp p (P.splitLieInclusion x.2.1))⁻¹ *
    (R.coverExp p (P.splitLieInclusion x.2.1) * R.coverExp p (x.2.2 : R.lieAlgebra) *
      (R.coverExp p (P.splitLieInclusion x.2.1))⁻¹)⁻¹ * (x.1 : E)⁻¹ =
    ((x.1 : E) * R.coverExp p (P.splitLieInclusion x.2.1) *
      R.coverExp p (x.2.2 : R.lieAlgebra))⁻¹
  group

/-- Every minimal parabolic pair gives compact-first Iwasawa coordinates on the cover. -/
theorem exists_coverKANHomeomorph (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P) :
    ∃ Φ : (R.coverMaximalCompact p × P.splitPart × P.nilradicalLieSpace) ≃ₜ E,
      ⇑Φ = P.coverKANMap p := by
  obtain ⟨Φ, hΦ⟩ := R.exists_coverIwasawaHomeomorph p hp P.splitLieSubalgebra
    (P.isMaximalAbelianSubspace_splitLieSubalgebra hP) P.splitRegular P.isRestrictedRegular_splitRegular
  let changeCoordinates := P.splitLieHomeomorph.prodCongr
    (P.nilradicalHomeomorph.prodCongr (Homeomorph.refl (R.coverMaximalCompact p)))
  let Ψ := (P.reverseIwasawaFactors p).trans (changeCoordinates.trans Φ)
  let invE : E ≃ₜ E :=
    { toFun := Inv.inv
      invFun := Inv.inv
      left_inv := inv_inv
      right_inv := inv_inv
      continuous_toFun := continuous_inv
      continuous_invFun := continuous_inv }
  refine ⟨Ψ.trans invE, funext fun x => ?_⟩
  change (Φ (changeCoordinates (P.reverseIwasawaFactors p x)))⁻¹ = P.coverKANMap p x
  rw [congrFun hΦ]
  change (R.coverExp p (P.splitLieInclusion (-x.2.1)) *
    R.coverExp p (P.reverseNilradical x.2.1 x.2.2 : R.lieAlgebra) * (x.1 : E)⁻¹)⁻¹ = _
  rw [P.coverKANMap_inv p hp, inv_inv]

theorem exists_coverKAN (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P) (g : E) :
    ∃ (k : R.coverMaximalCompact p) (X : P.splitPart) (n : P.coverN p),
      g = (k : E) * P.coverA p X * (n : E) := by
  obtain ⟨Φ, hΦ⟩ := P.exists_coverKANHomeomorph p hp hP
  obtain ⟨⟨k, X, Y⟩, h⟩ := Φ.surjective g
  let n : P.coverN p := ⟨R.coverExp p Y, Subgroup.subset_closure ⟨Y, Y.property, rfl⟩⟩
  refine ⟨k, X, n, ?_⟩
  rw [← h, congrFun hΦ]
  rfl

private theorem exists_exp_mul_exp_nilradical (hP : IsMinimalParabolicPair P)
    (X Y : P.nilradicalLieSpace) :
    ∃ Z : P.nilradicalLieSpace, R.exp (Z : R.lieAlgebra) =
      R.exp (X : R.lieAlgebra) * R.exp (Y : R.lieAlgebra) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let ha := P.isMaximalAbelianSubspace_splitLieSubalgebra hP
  let H := P.splitRegular
  have hmem (W : P.nilradicalLieSpace) :
      R.toUnits (R.exp (W : R.lieAlgebra)) ∈ R.iwasawaN H := by
    rw [R.toUnits_exp]
    exact R.expUnit_mem_iwasawaN ha H (P.nilradicalHomeomorph W)
  have hprod := (R.iwasawaN H).mul_mem (hmem X) (hmem Y)
  obtain ⟨_, ⟨Z, hZ, rfl⟩, e⟩ := (R.bijOn_expUnit_iwasawaN ha H).surjOn hprod
  refine ⟨P.nilradicalHomeomorph.symm ⟨Z, hZ⟩, R.isEmbedding.injective ?_⟩
  rw [map_mul, R.toUnits_exp]
  exact e

private theorem exists_coverExp_mul_coverExp_nilradical (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (X Y : P.nilradicalLieSpace) :
    ∃ Z : P.nilradicalLieSpace, R.coverExp p (Z : R.lieAlgebra) =
      R.coverExp p (X : R.lieAlgebra) * R.coverExp p (Y : R.lieAlgebra) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  obtain ⟨Φ, hΦ⟩ := (iwasawaDecomposition 𝔸 G R P.splitLieSubalgebra
    (P.isMaximalAbelianSubspace_splitLieSubalgebra hP) P.splitRegular
    P.isRestrictedRegular_splitRegular).1
  let logN (g : G) : P.nilradicalLieSpace := P.nilradicalHomeomorph.symm (Φ.symm g).2.1
  have hlogN (Z : P.nilradicalLieSpace) : logN (R.exp (Z : R.lieAlgebra)) = Z := by
    have h : Φ (0, P.nilradicalHomeomorph Z, 1) = R.exp (Z : R.lieAlgebra) := by
      rw [congrFun hΦ, RealReductiveGroup.iwasawaMap]
      change R.exp 0 * R.exp (Z : R.lieAlgebra) * 1 = _
      rw [R.exp_zero, one_mul, mul_one]
    change P.nilradicalHomeomorph.symm (Φ.symm (R.exp (Z : R.lieAlgebra))).2.1 = Z
    rw [← h, Φ.symm_apply_apply]
    exact P.nilradicalHomeomorph.symm_apply_apply Z
  have hc : Continuous logN :=
    P.nilradicalHomeomorph.symm.continuous.comp Φ.symm.continuous.snd.fst
  let f : C(ℝ, G) := ⟨fun t => R.exp (t • (X : R.lieAlgebra)) * R.exp (t • (Y : R.lieAlgebra)),
    (R.continuous_exp.comp (continuous_id.smul continuous_const)).mul
      (R.continuous_exp.comp (continuous_id.smul continuous_const))⟩
  have hf (t : ℝ) : R.exp (logN (f t) : R.lieAlgebra) = f t := by
    obtain ⟨Z, hZ⟩ := P.exists_exp_mul_exp_nilradical hP (t • X) (t • Y)
    change R.exp (Z : R.lieAlgebra) = f t at hZ
    rw [← hZ, hlogN]
  let F : C(ℝ, E) := ⟨fun t =>
    R.coverExp p (t • (X : R.lieAlgebra)) * R.coverExp p (t • (Y : R.lieAlgebra)),
      ((R.continuous_coverExp p hp).comp (continuous_id.smul continuous_const)).mul
        ((R.continuous_coverExp p hp).comp (continuous_id.smul continuous_const))⟩
  let L : C(ℝ, E) := ⟨fun t => R.coverExp p (logN (f t) : R.lieAlgebra),
    (R.continuous_coverExp p hp).comp (continuous_subtype_val.comp (hc.comp f.continuous))⟩
  have hf0 : f 0 = 1 := by
    change R.exp (0 • (X : R.lieAlgebra)) * R.exp (0 • (Y : R.lieAlgebra)) = 1
    simp [R.exp_zero]
  have hF0 : F 0 = 1 := by
    change R.coverExp p (0 • (X : R.lieAlgebra)) * R.coverExp p (0 • (Y : R.lieAlgebra)) = 1
    simp [R.coverExp_zero p hp]
  have hL0 : L 0 = 1 := by
    change R.coverExp p (logN (f 0) : R.lieAlgebra) = 1
    rw [hf0, ← R.exp_zero, ← show ((0 : P.nilradicalLieSpace) : R.lieAlgebra) = 0 from rfl,
      hlogN]
    exact R.coverExp_zero p hp
  have hF : (p : E → G) ∘ F = f := by
    funext t
    change p (R.coverExp p (t • (X : R.lieAlgebra)) * R.coverExp p (t • (Y : R.lieAlgebra))) = f t
    rw [map_mul, R.project_coverExp p hp, R.project_coverExp p hp]
    rfl
  have hL : (p : E → G) ∘ L = f := by
    funext t
    change p (R.coverExp p (logN (f t) : R.lieAlgebra)) = f t
    rw [R.project_coverExp p hp, hf]
  have h := hp.isCoveringMap.existsUnique_continuousMap_lifts f 0 (1 : E) (by rw [map_one, hf0])
  have he := DFunLike.congr_fun (h.unique ⟨hL0, hL⟩ ⟨hF0, hF⟩) (1 : ℝ)
  exact ⟨logN (f 1), by simpa only [L, F, ContinuousMap.coe_mk, one_smul] using he⟩

/-- In a minimal pair the subgroup generated by the lifted nilradical exponentials is their
image. Multiplication lifts from the linear nilradical by uniqueness of path lifting. -/
theorem mem_coverN_iff_exists_coverExp_of_minimal (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) {n : E} :
    n ∈ P.coverN p ↔ ∃ Y : P.nilradicalLieSpace, R.coverExp p (Y : R.lieAlgebra) = n := by
  let N : Subgroup E :=
    { carrier := Set.range (fun Y : P.nilradicalLieSpace => R.coverExp p (Y : R.lieAlgebra))
      one_mem' := ⟨0, R.coverExp_zero p hp⟩
      mul_mem' := by
        rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
        exact P.exists_coverExp_mul_coverExp_nilradical p hp hP X Y
      inv_mem' := by
        rintro _ ⟨Y, rfl⟩
        exact ⟨-Y, R.coverExp_neg p hp (Y : R.lieAlgebra)⟩ }
  refine ⟨fun hn => ?_, ?_⟩
  · have hle : P.coverN p ≤ N := by
      refine (Subgroup.closure_le N).mpr ?_
      rintro _ ⟨Y, hY, rfl⟩
      exact ⟨⟨Y, hY⟩, rfl⟩
    exact hle hn
  · rintro ⟨Y, rfl⟩
    exact Subgroup.subset_closure ⟨Y, Y.property, rfl⟩

theorem coverA_zero (hp : IsFiniteCentralCover p) : P.coverA p 0 = 1 := by
  change R.coverExp p (P.splitLieInclusion 0) = 1
  rw [map_zero, R.coverExp_zero p hp]

theorem coverA_add (hp : IsFiniteCentralCover p) (X Y : P.splitPart) :
    P.coverA p (X + Y) = P.coverA p X * P.coverA p Y := by
  change R.coverExp p (P.splitLieInclusion (X + Y)) =
    R.coverExp p (P.splitLieInclusion X) * R.coverExp p (P.splitLieInclusion Y)
  rw [map_add]
  exact R.coverExp_add_of_commute p hp (P.commute X X.property Y Y.property)

theorem project_coverA_mem_leviSubgroup (hp : IsFiniteCentralCover p) (X : P.splitPart) :
    p (P.coverA p X) ∈ P.leviSubgroup := by
  change p (R.coverExp p (P.splitLieInclusion X)) ∈ P.leviSubgroup
  rw [R.project_coverExp p hp]
  exact P.splitExp_mem_leviSubgroup X

theorem commute_coverA_of_project_mem_levi (hp : IsFiniteCentralCover p)
    {g : E} (hg : p g ∈ P.leviSubgroup) (X : P.splitPart) :
    Commute g (P.coverA p X) := by
  have hX : R.adjoint (p g) (P.splitLieInclusion X) = P.splitLieInclusion X := by
    apply Subtype.ext
    rw [R.coe_adjoint_apply, ← R.ad_apply]
    exact hg X X.property
  have h := R.coverExp_adjoint p hp g (P.splitLieInclusion X)
  rw [hX] at h
  exact (eq_mul_inv_iff_mul_eq.mp h).symm

theorem conj_mem_coverN_of_project_mem_levi (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) {g n : E} (hg : p g ∈ P.leviSubgroup)
    (hn : n ∈ P.coverN p) : g * n * g⁻¹ ∈ P.coverN p := by
  obtain ⟨Y, rfl⟩ := (P.mem_coverN_iff_exists_coverExp_of_minimal p hp hP).mp hn
  refine (P.mem_coverN_iff_exists_coverExp_of_minimal p hp hP).mpr ?_
  exact ⟨⟨R.adjoint (p g) Y, P.adjoint_mem_nilradical hg Y.property⟩,
    R.coverExp_adjoint p hp g Y⟩

/-- The compact-first Iwasawa homeomorphism of a lifted minimal pair. -/
noncomputable def coverKANHomeomorph (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P) :
    (R.coverMaximalCompact p × P.splitPart × P.nilradicalLieSpace) ≃ₜ E :=
  (P.exists_coverKANHomeomorph p hp hP).choose

theorem coverKANHomeomorph_eq (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P) :
    ⇑(P.coverKANHomeomorph p hp hP) = P.coverKANMap p :=
  (P.exists_coverKANHomeomorph p hp hP).choose_spec

/-- The lifted exponential identifies the nilradical Lie space of a minimal pair with
its lifted unipotent subgroup. -/
noncomputable def coverNilradicalExpHomeomorph (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) : P.nilradicalLieSpace ≃ₜ P.coverN p := by
  let e (Y : P.nilradicalLieSpace) : P.coverN p :=
    ⟨R.coverExp p (Y : R.lieAlgebra),
      (P.mem_coverN_iff_exists_coverExp_of_minimal p hp hP).2 ⟨Y, rfl⟩⟩
  let logN (n : P.coverN p) := ((P.coverKANHomeomorph p hp hP).symm (n : E)).2.2
  have he (Y : P.nilradicalLieSpace) :
      P.coverKANHomeomorph p hp hP (1, 0, Y) = (e Y : E) := by
    rw [P.coverKANHomeomorph_eq p hp hP]
    simp [coverKANMap, P.coverA_zero p hp, e]
  have hleft (Y : P.nilradicalLieSpace) : logN (e Y) = Y := by
    change ((P.coverKANHomeomorph p hp hP).symm (e Y : E)).2.2 = Y
    rw [← he, Homeomorph.symm_apply_apply]
  refine
    { toFun := e
      invFun := logN
      left_inv := hleft
      right_inv := ?_
      continuous_toFun := ((R.continuous_coverExp p hp).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_snd.comp continuous_snd).comp
        ((P.coverKANHomeomorph p hp hP).symm.continuous.comp continuous_subtype_val) }
  intro n
  obtain ⟨Y, hY⟩ := (P.mem_coverN_iff_exists_coverExp_of_minimal p hp hP).1 n.property
  have hn : e Y = n := Subtype.ext hY
  rw [← hn, hleft]

/-- Projection is injective on the lifted unipotent subgroup of a minimal pair. -/
theorem injective_project_coverN_of_minimal (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) : Function.Injective (fun n : P.coverN p => p (n : E)) := by
  let e := P.coverNilradicalExpHomeomorph p hp hP
  let e₀ := P.coverNilradicalExpHomeomorph (MonoidHom.id G) (isFiniteCentralCover_id G) hP
  intro n m h
  obtain ⟨X, rfl⟩ := e.surjective n
  obtain ⟨Y, rfl⟩ := e.surjective m
  apply congrArg e
  apply e₀.injective
  apply Subtype.ext
  change p (R.coverExp p (X : R.lieAlgebra)) = p (R.coverExp p (Y : R.lieAlgebra)) at h
  change (MonoidHom.id G) (R.coverExp (MonoidHom.id G) (X : R.lieAlgebra)) =
    (MonoidHom.id G) (R.coverExp (MonoidHom.id G) (Y : R.lieAlgebra))
  rwa [R.project_coverExp (MonoidHom.id G) (isFiniteCentralCover_id G),
    R.project_coverExp (MonoidHom.id G) (isFiniteCentralCover_id G),
    ← R.project_coverExp p hp, ← R.project_coverExp p hp]

/-- The compact factor in the compact-first Iwasawa decomposition. -/
noncomputable def coverCompactCoordinate (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (g : E) : R.coverMaximalCompact p :=
  ((P.coverKANHomeomorph p hp hP).symm g).1

theorem continuous_coverCompactCoordinate (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) : Continuous (P.coverCompactCoordinate p hp hP) :=
  continuous_fst.comp (P.coverKANHomeomorph p hp hP).symm.continuous

theorem coverCompactCoordinate_coverKAN (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
    (k : R.coverMaximalCompact p) (X : P.splitPart) (n : P.coverN p) :
    P.coverCompactCoordinate p hp hP ((k : E) * P.coverA p X * n) = k := by
  obtain ⟨Y, hY⟩ := (P.mem_coverN_iff_exists_coverExp_of_minimal p hp hP).mp n.property
  rw [← hY]
  change ((P.coverKANHomeomorph p hp hP).symm (P.coverKANMap p (k, X, Y))).1 = k
  rw [← P.coverKANHomeomorph_eq p hp hP, Homeomorph.symm_apply_apply]

/-- The logarithmic split coordinate in the compact-first Iwasawa decomposition. -/
noncomputable def coverSplitCoordinate (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
    (g : E) : P.splitPart :=
  ((P.coverKANHomeomorph p hp hP).symm g).2.1

theorem coverSplitCoordinate_coverKAN (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
    (k : R.coverMaximalCompact p) (X : P.splitPart) (n : P.coverN p) :
    P.coverSplitCoordinate p hp hP ((k : E) * P.coverA p X * n) = X := by
  obtain ⟨Y, hY⟩ := (P.mem_coverN_iff_exists_coverExp_of_minimal p hp hP).mp n.property
  rw [← hY]
  change ((P.coverKANHomeomorph p hp hP).symm (P.coverKANMap p (k, X, Y))).2.1 = X
  rw [← P.coverKANHomeomorph_eq p hp hP, Homeomorph.symm_apply_apply]

/-- On the lifted maximal compact the lifted compact coordinate is the identity. -/
theorem coverCompactCoordinate_compact (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
    (k : R.coverMaximalCompact p) : P.coverCompactCoordinate p hp hP k = k := by
  simpa only [P.coverA_zero p hp, Subgroup.coe_one, mul_one] using
    P.coverCompactCoordinate_coverKAN p hp hP k 0 1

/-- The lifted logarithmic split coordinate vanishes on the lifted maximal compact. -/
theorem coverSplitCoordinate_compact (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
    (k : R.coverMaximalCompact p) : P.coverSplitCoordinate p hp hP k = 0 := by
  simpa only [P.coverA_zero p hp, Subgroup.coe_one, mul_one] using
    P.coverSplitCoordinate_coverKAN p hp hP k 0 1

/-- Projection of the lifted compact coordinate and the lifted logarithmic split
coordinate are pullbacks of smooth coordinates on the base. -/
theorem exists_coverKANCoordinates_base (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    ∃ (B : G → R.maximalCompact) (H : G → P.splitPart),
      ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ (fun g => (B g : G)) ∧
      ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, P.splitPart) ∞ H ∧
      (∀ g, p (P.coverCompactCoordinate p hp hP g : E) = (B (p g) : G)) ∧
      P.coverSplitCoordinate p hp hP = H ∘ p := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.compactChartedSpace
  let := R.lieGroup ∞
  obtain ⟨Φ, hΦ⟩ := (iwasawaDecomposition 𝔸 G R P.splitLieSubalgebra
    (P.isMaximalAbelianSubspace_splitLieSubalgebra hP) P.splitRegular
    P.isRestrictedRegular_splitRegular).2
  let H₀ (g : G) : P.splitPart := P.splitLieProjection (Φ.symm g).1
  have hH₀ : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, P.splitPart) ∞ H₀ :=
    P.splitLieProjection.toContinuousLinearMap.contDiff.contMDiff.comp
      (contMDiff_fst.comp Φ.symm.contMDiff)
  let Ψ := (cartanDecomposition 𝔸 G R).2.choose
  have hΨ : ⇑Ψ = R.cartanMap := (cartanDecomposition 𝔸 G R).2.choose_spec
  have hsub : ContMDiff 𝓘(ℝ, R.compactLieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞
      (fun k : R.maximalCompact => (k : G)) := by
    have hzero (k : R.maximalCompact) : Ψ (k, 0) = (k : G) := by
      rw [congrFun hΨ]
      change (k : G) * R.exp 0 = (k : G)
      rw [R.exp_zero, mul_one]
    have h := Ψ.contMDiff.comp (contMDiff_id.prodMk
      (contMDiff_const (c := (0 : R.pSpace))))
    simpa only [Function.comp_def, id_eq, hzero] using! h
  let B (g : G) := (Φ.symm g⁻¹).2.2⁻¹
  have hB : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ (fun g => (B g : G)) := by
    change ContMDiff _ _ _ (fun g => ((Φ.symm g⁻¹).2.2 : G)⁻¹)
    exact (hsub.comp (contMDiff_snd.comp (contMDiff_snd.comp
      (Φ.symm.contMDiff.comp (contMDiff_inv _ _))))).inv
  have hcoordinates (g : E) :
      p (P.coverCompactCoordinate p hp hP g : E) = (B (p g) : G) ∧
      P.coverSplitCoordinate p hp hP g = -H₀ (p g)⁻¹ := by
    let x := (P.coverKANHomeomorph p hp hP).symm g
    have hg : P.coverKANMap p x = g := by
      rw [← P.coverKANHomeomorph_eq p hp hP]
      exact (P.coverKANHomeomorph p hp hP).apply_symm_apply g
    let k : R.maximalCompact := ⟨p (x.1 : E), x.1.property⟩
    let y := (P.splitLieHomeomorph (-x.2.1), P.nilradicalHomeomorph
      (P.reverseNilradical x.2.1 x.2.2), k⁻¹)
    have hy : Φ y = (p g)⁻¹ := by
      rw [congrFun hΦ]
      change R.exp (P.splitLieInclusion (-x.2.1)) *
        R.exp (P.reverseNilradical x.2.1 x.2.2 : R.lieAlgebra) * (p (x.1 : E))⁻¹ = _
      rw [← R.project_coverExp p hp (P.splitLieInclusion (-x.2.1)),
        ← R.project_coverExp p hp (P.reverseNilradical x.2.1 x.2.2 : R.lieAlgebra),
        ← map_inv, ← map_mul, ← map_mul, P.coverKANMap_inv p hp, hg, map_inv]
    have hΦy : Φ.symm ((p g)⁻¹) = y := hy ▸ Φ.symm_apply_apply y
    constructor
    · change p (x.1 : E) = ((Φ.symm ((p g)⁻¹)).2.2 : G)⁻¹
      rw [hΦy]
      exact (inv_inv (p (x.1 : E))).symm
    · change x.2.1 = -P.splitLieProjection (Φ.symm ((p g)⁻¹)).1
      rw [hΦy]
      change x.2.1 = - -x.2.1
      rw [neg_neg]
  exact ⟨B, fun g => -H₀ g⁻¹, hB, (hH₀.comp (contMDiff_inv _ _)).neg,
    fun g => (hcoordinates g).1, funext fun g => (hcoordinates g).2⟩

/-- The lifted logarithmic split coordinate is the pullback of a smooth coordinate on the base. -/
theorem exists_coverSplitCoordinate_base (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    ∃ B : G → P.splitPart, ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, P.splitPart) ∞ B ∧
      P.coverSplitCoordinate p hp hP = B ∘ p := by
  obtain ⟨_, H, _, hH, _, he⟩ := P.exists_coverKANCoordinates_base p hp hP
  exact ⟨H, hH, he⟩

/-- In a minimal pair the zero Levi subgroup is contained in the maximal compact. -/
theorem zeroLeviSubgroup_le_maximalCompact_of_minimal (hP : IsMinimalParabolicPair P) :
    P.zeroLeviSubgroup ≤ R.maximalCompact := by
  intro m hm
  let z : P.leviSubgroup := ⟨m, hm.1⟩
  have hz := P.leviLog_mem_leviLie z
  have hsplit : P.leviLog z ∈ P.splitPart :=
    hP ⟨P.leviLog z, hz.1⟩ (P.dagger_leviLog z) (fun H hH => (hz.2 H hH).eq)
  have hcoord := congrArg Subtype.val (P.splitCoord_of_mem (m := z) hm)
  change P.splitProj (P.leviLog z) = 0 at hcoord
  rw [P.splitProj_of_mem hsplit] at hcoord
  have hlog : P.leviLogLie z = 0 := Subtype.ext hcoord
  have hcompact := P.mul_leviExp_inv_mem_maximalCompact z
  rw [hlog, P.leviExp_zero, inv_one, mul_one] at hcompact
  exact hcompact

/-- In a minimal pair the zero Levi is the compact part of the centralizer of the split torus. -/
theorem zeroLeviSubgroup_eq_inf_of_minimal (hP : IsMinimalParabolicPair P) :
    P.zeroLeviSubgroup = P.leviSubgroup ⊓ R.maximalCompact := by
  ext m
  change m ∈ P.zeroLeviSubgroup ↔ m ∈ P.leviSubgroup ∧ m ∈ R.maximalCompact
  exact ⟨fun hm => ⟨hm.1, P.zeroLeviSubgroup_le_maximalCompact_of_minimal hP hm⟩,
    fun hm => ⟨hm.1, fun χ hχ => P.sq_eq_one_of_mem_maximalCompact χ hχ ⟨m, hm.1⟩ hm.2⟩⟩

/-- A finite cover of the zero Levi of a minimal pair is compact. -/
theorem isCompact_coverM_of_minimal (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) : IsCompact (P.coverM p : Set E) := by
  have hM : IsCompact (P.zeroLeviSubgroup : Set G) := by
    rw [P.zeroLeviSubgroup_eq_inf_of_minimal hP]
    exact R.isCompact_maximalCompact.inter_left P.isClosed_leviSubgroup
  exact hp.isProperMap.isCompact_preimage hM

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- In a minimal pair the lifted zero Levi is a subgroup of the lifted maximal compact. -/
theorem coverM_le_coverMaximalCompact_of_minimal (hP : IsMinimalParabolicPair P) :
    P.coverM p ≤ R.coverMaximalCompact p :=
  fun _ hm => P.zeroLeviSubgroup_le_maximalCompact_of_minimal hP hm

/-- Right multiplication by \(m\tilde a_X n\) right translates the compact
coordinate by \(m\) and adds \(X\) to the split coordinate. -/
theorem coverKANCoordinates_mul (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
    (g : E) (m : P.coverM p) (X : P.splitPart) (n : P.coverN p) :
    P.coverCompactCoordinate p hp hP (g * m * P.coverA p X * n) =
      P.coverCompactCoordinate p hp hP g *
        Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP) m ∧
    P.coverSplitCoordinate p hp hP (g * m * P.coverA p X * n) =
      P.coverSplitCoordinate p hp hP g + X := by
  obtain ⟨k, Y, n₀, rfl⟩ := P.exists_coverKAN p hp hP g
  let mk : R.coverMaximalCompact p :=
    ⟨m, P.coverM_le_coverMaximalCompact_of_minimal p hP m.property⟩
  let b : E := (m : E) * P.coverA p X
  have hm : p (m : E) ∈ P.leviSubgroup := m.property.1
  have hb : p b⁻¹ ∈ P.leviSubgroup := by
    rw [map_inv, show p b = p m * p (P.coverA p X) from map_mul p _ _]
    exact P.leviSubgroup.inv_mem
      (P.leviSubgroup.mul_mem hm (P.project_coverA_mem_leviSubgroup p hp X))
  let n' : P.coverN p := ⟨b⁻¹ * (n₀ : E) * b * (n : E), P.coverN p |>.mul_mem
    (by simpa only [inv_inv] using
      P.conj_mem_coverN_of_project_mem_levi p hp hP hb n₀.property) n.property⟩
  have hfactor :
      ((k : E) * P.coverA p Y * (n₀ : E)) * (m : E) * P.coverA p X * (n : E) =
        ((k * mk : R.coverMaximalCompact p) : E) * P.coverA p (Y + X) * (n' : E) := by
    rw [P.coverA_add p hp]
    change _ = (k : E) * (m : E) * (P.coverA p Y * P.coverA p X) * (n' : E)
    calc
      _ = (k : E) * (P.coverA p Y * (m : E)) * P.coverA p X * (n' : E) := by
        dsimp only [n', b]
        group
      _ = _ := by
        rw [← (P.commute_coverA_of_project_mem_levi p hp hm Y).eq]
        simp only [mul_assoc]
  rw [hfactor]
  constructor
  · rw [P.coverCompactCoordinate_coverKAN p hp hP, P.coverCompactCoordinate_coverKAN p hp hP]
    rfl
  · rw [P.coverSplitCoordinate_coverKAN p hp hP, P.coverSplitCoordinate_coverKAN p hp hP]

/-- Right multiplication by \(m\tilde a_X n\) adds \(X\) to the split coordinate. -/
theorem coverSplitCoordinate_mul (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
    (g : E) (m : P.coverM p) (X : P.splitPart) (n : P.coverN p) :
    P.coverSplitCoordinate p hp hP (g * m * P.coverA p X * n) =
      P.coverSplitCoordinate p hp hP g + X :=
  (P.coverKANCoordinates_mul p hp hP g m X n).2

/-- Compact restrictions determine normalized smooth induced sections for a minimal pair. -/
theorem inducedCompactRestriction_injective_of_minimal (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (σ : P.coverM p →* (V →L[ℂ] V)) (ν : P.ComplexDual) :
    Function.Injective (inducedCompactRestriction p P σ ν) := by
  intro F F' h
  apply Subtype.ext
  funext g
  obtain ⟨k, X, n, rfl⟩ := P.exists_coverKAN p hp hP g
  have hk : F.val k = F'.val k := congrFun h k
  have hF := F.property.2 (k : E) 1 X n
  have hF' := F'.property.2 (k : E) 1 X n
  simp only [Subgroup.coe_one, mul_one, inv_one, map_one] at hF hF'
  rw [hF, hF', hk]

end Langlands.RealReductive.ParabolicPair
