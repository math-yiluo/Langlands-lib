import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Blocks
import Langlands.BaseChange.Unitary.PrincipalSeriesUnitaryComponents
import Langlands.BaseChange.Unitary.SimilitudeJacquet
import Langlands.BaseChange.Unitary.SimilitudeElementaryTrace
import Langlands.BaseChange.LeviNormDescent
import Langlands.Group.GL.BlockLeviPart
import Langlands.Group.GL.TriangularParabolic
import Langlands.Group.GL.UpperBruhatCells
import Langlands.HarmonicAnalysis.ClosedSubgroupProductModulus
import Langlands.BaseChange.Unitary.PrincipalSeriesLeviRestriction
import Langlands.Representation.Aubert.General.SubgroupOfModulus

/-! # Levi decomposition of the unipotent radical of a similitude group -/

noncomputable section

set_option autoImplicit false

open Topology
open scoped NNReal

namespace Langlands.GeneralLinear.BlockShape

variable {n : ℕ} (B : BlockShape n)

variable (R : Type*) [CommRing R]

theorem mem_parabolic_iff_coordinateBlock (g : GeneralLinear n R) :
    g ∈ B.parabolic R ↔ ∀ x y, B.coordinateBlock y < B.coordinateBlock x → g x y = 0 := by
  rw [B.mem_parabolic_iff]
  constructor
  · intro h x y hxy
    obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
    rw [coordinateBlock_indexEquiv, coordinateBlock_indexEquiv] at hxy
    exact h i j a b hxy
  · intro h i j a b hij
    refine h _ _ ?_
    change B.coordinateBlock (B.indexEquiv ⟨j, b⟩) < B.coordinateBlock (B.indexEquiv ⟨i, a⟩)
    rw [coordinateBlock_indexEquiv, coordinateBlock_indexEquiv]
    exact hij

theorem mem_unipotentSubgroup_iff_coordinateBlock (g : GeneralLinear n R) :
    g ∈ B.unipotentSubgroup R ↔
      (∀ x y, B.coordinateBlock y < B.coordinateBlock x → g x y = 0) ∧
        ∀ x y, B.coordinateBlock x = B.coordinateBlock y → g x y = if x = y then 1 else 0 := by
  rw [mem_unipotentSubgroup_iff, mem_parabolic_iff_coordinateBlock]
  refine and_congr Iff.rfl ⟨fun h x y hxy => ?_, fun h i a b => ?_⟩
  · obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
    rw [coordinateBlock_indexEquiv, coordinateBlock_indexEquiv] at hxy
    change i = j at hxy
    subst hxy
    have h1 := h i a b
    change g (B.indexEquiv ⟨i, a⟩) (B.indexEquiv ⟨i, b⟩) = _ at h1
    rw [h1]
    congr 1
    exact propext ⟨fun hab => hab ▸ rfl, fun he => by
      have := B.indexEquiv.injective he
      exact eq_of_heq (Sigma.mk.inj_iff.mp this).2⟩
  · have h1 := h (B.index i a) (B.index i b) (by
      change B.coordinateBlock (B.indexEquiv ⟨i, a⟩) = B.coordinateBlock (B.indexEquiv ⟨i, b⟩)
      rw [coordinateBlock_indexEquiv, coordinateBlock_indexEquiv])
    rw [h1]
    congr 1
    exact propext (B.index i).injective.eq_iff

theorem mem_leviSubgroup_iff_coordinateBlock (g : GeneralLinear n R) :
    g ∈ B.leviSubgroup R ↔
      ∀ x y, B.coordinateBlock x ≠ B.coordinateBlock y → g x y = 0 :=
  ⟨fun hg _ _ h => B.apply_eq_zero_of_mem_leviSubgroup hg h, B.mem_leviSubgroup_of_apply_eq_zero⟩

/-- An upper unipotent matrix lies in every standard block parabolic. -/
theorem upperUnipotent_le_parabolic : upperUnipotent n R ≤ B.parabolic R := fun g hg =>
  B.mem_parabolic_of_isUpperTriangular g hg.1

/-- The block unipotent radical and the block diagonal subgroup meet trivially. -/
theorem unipotentSubgroup_inf_leviSubgroup : B.unipotentSubgroup R ⊓ B.leviSubgroup R = ⊥ := by
  refine eq_bot_iff.mpr fun g hg => ?_
  obtain ⟨hU, hL⟩ := Subgroup.mem_inf.mp hg
  rw [mem_unipotentSubgroup_iff_coordinateBlock] at hU
  rw [mem_leviSubgroup_iff_coordinateBlock] at hL
  rw [Subgroup.mem_bot]
  apply Units.ext
  ext x y
  rw [Units.val_one, Matrix.one_apply]
  by_cases h : B.coordinateBlock x = B.coordinateBlock y
  · exact hU.2 x y h
  · rw [hL x y h, ite_eq_right (by rintro rfl; exact h rfl)]

/-- The block diagonal part of an upper unipotent matrix is upper unipotent. -/
theorem leviPart_mem_upperUnipotent (g : B.parabolic R)
    (hg : (g : GeneralLinear n R) ∈ upperUnipotent n R) :
    B.leviPart R g ∈ upperUnipotent n R := by
  rw [mem_upperUnipotent_iff] at hg ⊢
  refine ⟨fun i j hji => ?_, fun i => ?_⟩
  · rw [leviPart_apply]
    split_ifs
    · exact hg.1 i j hji
    · rfl
  · rw [leviPart_apply, ite_eq_left rfl]
    exact hg.2 i

/-- The block diagonal part of an element of the block unipotent radical is trivial. -/
theorem leviPart_eq_one_of_mem_unipotentSubgroup (g : B.parabolic R)
    (hg : (g : GeneralLinear n R) ∈ B.unipotentSubgroup R) : B.leviPart R g = 1 := by
  obtain ⟨x, hx, hxg⟩ := hg
  have hx' : x = g := Subtype.ext hxg
  subst hx'
  change B.leviEmbedding R (B.leviProjection R x) = 1
  rw [show B.leviProjection R x = 1 from hx, map_one]

/-- The block diagonal part of a block diagonal matrix is the matrix itself. -/
theorem leviPart_eq_self_of_mem_leviSubgroup (g : B.parabolic R)
    (hg : (g : GeneralLinear n R) ∈ B.leviSubgroup R) : B.leviPart R g = g := by
  rw [mem_leviSubgroup_iff_coordinateBlock] at hg
  apply Units.ext
  ext x y
  rw [leviPart_apply]
  split_ifs with h
  · rfl
  · exact (hg x y h).symm

/-- The block diagonal part of a product `u m` of a block unipotent `u` and a block diagonal
`m` is `m`. -/
theorem leviPart_mul_eq (g h : B.parabolic R) (hg : (g : GeneralLinear n R) ∈ B.unipotentSubgroup R)
    (hh : (h : GeneralLinear n R) ∈ B.leviSubgroup R) : B.leviPart R (g * h) = h := by
  rw [map_mul, B.leviPart_eq_one_of_mem_unipotentSubgroup R g hg,
    B.leviPart_eq_self_of_mem_leviSubgroup R h hh, one_mul]

/-- Removing the block diagonal part leaves an element of the block unipotent radical. -/
theorem mul_inv_leviPart_mem_unipotentSubgroup (g : B.parabolic R) :
    (g : GeneralLinear n R) * (B.leviPart R g)⁻¹ ∈ B.unipotentSubgroup R :=
  ⟨B.unipotentPart R g, (B.unipotentPart R g).2, rfl⟩

end Langlands.GeneralLinear.BlockShape

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

open Langlands.Group.RelativeWeyl

/-- A subgroup of a nonarchimedean group is nonarchimedean. -/
theorem _root_.Subgroup.nonarchimedeanGroup {G : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] (H : Subgroup G) : NonarchimedeanGroup H :=
  { (inferInstance : IsTopologicalGroup H) with
    is_nonarchimedean := fun V hV => by
      rw [nhds_subtype, Filter.mem_comap] at hV
      obtain ⟨V', hV', hsub⟩ := hV
      obtain ⟨W, hW⟩ := NonarchimedeanGroup.is_nonarchimedean V' hV'
      exact ⟨W.comap H.subtype continuous_subtype_val, fun x hx => hsub (hW hx)⟩ }

section RadicalComplement

variable {G : Type*} [Group G] [TopologicalSpace G] (B : BorelData G) (H : Subgroup G)

/-- A complement of the Levi part in the unipotent radical `U` of Borel data: a closed subgroup
`A ≤ U` normalized by the subgroup `H` such that `(a, v) ↦ a v⁻¹` is a homeomorphism
`A × (U ⊓ H) ≃ U`. For a standard Levi subgroup `H`, `A` is the unipotent radical of the
standard parabolic subgroup. -/
structure RadicalComplement where
  /-- The complementary subgroup. -/
  A : Subgroup G
  isClosed : IsClosed (A : Set G)
  le_radical : A ≤ B.borel.U
  le_normalizer : H ≤ Subgroup.normalizer (A : Set G)
  /-- The product decomposition of the unipotent radical. -/
  equiv : A × ↥(B.borel.U ⊓ H) ≃ₜ B.borel.U
  equiv_apply (p : A × ↥(B.borel.U ⊓ H)) : (equiv p : G) = p.1 * (p.2 : G)⁻¹

variable {B H} (hH : IsClosed (H : Set G)) (hM : B.borel.M ≤ H)

/-- A complement of the Levi part gives the decomposition of the unipotent radical used to
restrict Jacquet modules to `H`. -/
theorem RadicalComplement.unipotentDecomposition (D : B.RadicalComplement H) :
    (B.restrictEmbedding H hH hM).UnipotentDecomposition := by
  intro u
  set p := D.equiv.symm u with hp
  have hu : (u : G) = p.1 * (p.2 : G)⁻¹ := by
    rw [← D.equiv_apply, hp, Homeomorph.apply_symm_apply]
  refine ⟨⟨(p.2 : G)⁻¹, H.inv_mem p.2.2.2⟩, (p.2 : G) * p.1 * (p.2 : G)⁻¹, ?_, ?_,
    fun x => ?_⟩
  · change (u : G) = (p.2 : G)⁻¹ * ((p.2 : G) * p.1 * (p.2 : G)⁻¹)
    rw [hu]
    group
  · change (p.2 : G)⁻¹ ∈ B.borel.U
    exact B.borel.U.inv_mem (Subgroup.mem_inf.mp p.2.2).1
  · change (x : G) * ((p.2 : G) * p.1 * (p.2 : G)⁻¹) * (x : G)⁻¹ ∈ B.borel.U
    apply D.le_radical
    have hy : (x : G) * (p.2 : G) ∈ H := H.mul_mem x.2 p.2.2.2
    have h := (Subgroup.mem_normalizer_iff.mp (D.le_normalizer hy) (p.1 : G)).mp p.1.2
    have he : (x : G) * ((p.2 : G) * p.1 * (p.2 : G)⁻¹) * (x : G)⁻¹ =
        (x : G) * (p.2 : G) * p.1 * ((x : G) * (p.2 : G))⁻¹ := by group
    rw [he]
    exact h

omit [TopologicalSpace G] in
theorem mem_normalizer_inf {X Y : Subgroup G} {g : G} (hX : g ∈ Subgroup.normalizer (X : Set G))
    (hY : g ∈ Subgroup.normalizer (Y : Set G)) : g ∈ Subgroup.normalizer ((X ⊓ Y : Subgroup G) : Set G) :=
  Subgroup.mem_normalizer_iff.mpr fun x => by
    rw [Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mem_normalizer_iff.mp hX x,
      Subgroup.mem_normalizer_iff.mp hY x]

theorem closedNormalizerCharacter_congr [IsTopologicalGroup G] [LocallyCompactSpace G]
    {X Y : Subgroup G} (h : X = Y) (hX : IsClosed (X : Set G)) (hY : IsClosed (Y : Set G))
    (g : G) (hgX : g ∈ Subgroup.normalizer (X : Set G)) (hgY : g ∈ Subgroup.normalizer (Y : Set G)) :
    HaarModulus.closedNormalizerCharacter X hX ⟨g, hgX⟩ =
      HaarModulus.closedNormalizerCharacter Y hY ⟨g, hgY⟩ := by
  subst h
  rfl

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [T2Space G]
  [SecondCountableTopology G] [LocallyCompactSpace H] [NonarchimedeanGroup H]

/-- With a complement `A` of the Levi part in a unimodular unipotent radical, the ratio of the
half moduli of `G` and `H` on the torus is the half modulus of `A` under conjugation by `H`. -/
theorem RadicalComplement.halfModulusRatio_apply (D : B.RadicalComplement H)
    (hunimod : Aubert.General.IsUnimodularModulus B.borel.U B.borel.closed_U)
    (t : (B.restrict H hH hM).borel.M) :
    (B.restrictEmbedding H hH hM).halfModulusRatio t =
      HaarModulus.closedHalfCharacter D.A D.isClosed H D.le_normalizer (t : H) := by
  have hV : IsClosed ((B.borel.U ⊓ H : Subgroup G) : Set G) := B.borel.closed_U.inter hH
  have hMV : B.borel.M ≤ Subgroup.normalizer ((B.borel.U ⊓ H : Subgroup G) : Set G) :=
    fun g hg => mem_normalizer_inf (B.borel.normalizes hg) (Subgroup.le_normalizer (hM hg))
  have hMA : B.borel.M ≤ Subgroup.normalizer (D.A : Set G) := hM.trans D.le_normalizer
  let m : B.borel.M := ⟨((t : H) : G), t.2⟩
  have hprod := HarmonicAnalysis.closedRestrictCharacter_eq_mul_of_decomposition
    B.borel.closed_U D.isClosed hV D.le_radical inf_le_left B.borel.normalizes hMA hMV hunimod
    D.equiv D.equiv_apply m
  have hsub : (B.borel.U ⊓ H).subgroupOf H = B.borel.U.comap H.subtype := by
    ext x
    simp [Subgroup.mem_subgroupOf]
  have hBL := Aubert.General.closedNormalizerCharacter_subgroupOf hH hV inf_le_right (t : H)
    (hMV m.2)
  have hBL' : HaarModulus.closedNormalizerCharacter (B.borel.U.comap H.subtype)
      (B.restrict H hH hM).borel.closed_U ⟨(t : H), (B.restrict H hH hM).borel.normalizes t.2⟩ =
      HaarModulus.closedRestrictCharacter (B.borel.U ⊓ H) hV B.borel.M hMV m :=
    (closedNormalizerCharacter_congr hsub.symm _ _ _ _ _).trans hBL
  have hne : (((NNReal.sqrt (HaarModulus.closedRestrictCharacter (B.borel.U ⊓ H) hV B.borel.M
      hMV m : ℝ≥0)) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, NNReal.coe_ne_zero, Ne, NNReal.sqrt_eq_zero]
    exact Units.ne_zero _
  apply Units.ext
  rw [BorelEmbedding.halfModulusRatio, MonoidHom.mul_apply, MonoidHom.inv_apply,
    MonoidHom.comp_apply, Units.val_mul, Units.val_inv_eq_inv_val,
    ClosedSemidirect.Triple.halfModulus_apply, ClosedSemidirect.Triple.halfModulus_apply,
    HaarModulus.closedHalfCharacter, Jacquet.complexCharacter_apply,
    Jacquet.positiveHalfCharacter_apply]
  change ((NNReal.sqrt (HaarModulus.closedRestrictCharacter B.borel.U B.borel.closed_U B.borel.M
      B.borel.normalizes m : ℝ≥0) : ℝ) : ℂ) *
      (((NNReal.sqrt (HaarModulus.closedNormalizerCharacter (B.borel.U.comap H.subtype)
        (B.restrict H hH hM).borel.closed_U
        ⟨(t : H), (B.restrict H hH hM).borel.normalizes t.2⟩ : ℝ≥0) : ℝ) : ℂ))⁻¹ =
      ((NNReal.sqrt (HaarModulus.closedRestrictCharacter D.A D.isClosed B.borel.M hMA m : ℝ≥0) :
        ℝ) : ℂ)
  rw [hBL', hprod, NNReal.sqrt_mul, NNReal.coe_mul, Complex.ofReal_mul,
    mul_inv_cancel_right₀ hne]

/-- The half-modulus ratio of `H` in `G` is invariant under the Weyl group of `H`. -/
theorem RadicalComplement.halfModulusRatio_torusAction (D : B.RadicalComplement H)
    (hunimod : Aubert.General.IsUnimodularModulus B.borel.U B.borel.closed_U)
    (w : (B.restrict H hH hM).W) (t : (B.restrict H hH hM).borel.M) :
    (B.restrictEmbedding H hH hM).halfModulusRatio (torusAction _ w t) =
      (B.restrictEmbedding H hH hM).halfModulusRatio t := by
  rw [D.halfModulusRatio_apply hH hM hunimod, D.halfModulusRatio_apply hH hM hunimod]
  induction w using QuotientGroup.induction_on with
  | H n =>
    rw [torusAction_mk_apply, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

end RadicalComplement

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

open Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)
  (P : StandardLeviShape C.unitary)

/-- Block diagonal upper unipotent elements of `∏_w GL_n(B_w)`. -/
def piLeviUpper : Subgroup (∀ w, GeneralLinear n (C.unitary.B w)) :=
  Subgroup.pi Set.univ fun w =>
    upperUnipotent n (C.unitary.B w) ⊓ (P.blocks w).leviSubgroup (C.unitary.B w)

/-- Block unipotent elements of `∏_w GL_n(B_w)`. -/
def piRadical : Subgroup (∀ w, GeneralLinear n (C.unitary.B w)) :=
  Subgroup.pi Set.univ fun w => (P.blocks w).unipotentSubgroup (C.unitary.B w)

theorem piLeviUpper_le_piUpper : C.piLeviUpper P ≤ piUpper n C.unitary.B := fun _ hy =>
  (Subgroup.mem_pi _).mpr fun w _ => ((Subgroup.mem_pi _).mp hy w trivial).1

theorem piRadical_le_piUpper : C.piRadical P ≤ piUpper n C.unitary.B := fun _ hy =>
  (Subgroup.mem_pi _).mpr fun w _ =>
    (P.blocks w).unipotentSubgroup_le_upperUnipotent ((Subgroup.mem_pi _).mp hy w trivial)

theorem piRadical_inf_piLeviUpper : C.piRadical P ⊓ C.piLeviUpper P = ⊥ := by
  refine eq_bot_iff.mpr fun y hy => ?_
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.mp hy
  rw [Subgroup.mem_bot]
  funext w
  have hw : y w ∈ (P.blocks w).unipotentSubgroup (C.unitary.B w) ⊓
      (P.blocks w).leviSubgroup (C.unitary.B w) :=
    ⟨(Subgroup.mem_pi _).mp h1 w trivial, ((Subgroup.mem_pi _).mp h2 w trivial).2⟩
  rw [BlockShape.unipotentSubgroup_inf_leviSubgroup, Subgroup.mem_bot] at hw
  exact hw

theorem twistPi_mem_piRadical {y : ∀ w, GeneralLinear n (C.unitary.B w)}
    (hy : y ∈ C.piRadical P) : C.twistPi y ∈ C.piRadical P := by
  refine (Subgroup.mem_pi _).mpr fun w _ => ?_
  have hm : (y (C.unitary.bar w))⁻¹ ∈
      (P.blocks (C.unitary.bar w)).unipotentSubgroup (C.unitary.B (C.unitary.bar w)) :=
    inv_mem ((Subgroup.mem_pi _).mp hy _ trivial)
  rw [P.reverseBlocks, BlockShape.mem_unipotentSubgroup_iff_coordinateBlock] at hm
  rw [BlockShape.mem_unipotentSubgroup_iff_coordinateBlock]
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · change (C.twistPi y w).val i j = 0
    rw [twistPi_entry]
    have h := hm.1 j.rev i.rev (by
      rw [BlockShape.coordinateBlock_reverse_rev, BlockShape.coordinateBlock_reverse_rev]
      exact Fin.rev_lt_rev.mpr hij)
    change ((y (C.unitary.bar w))⁻¹).val j.rev i.rev = 0 at h
    rw [h, map_zero]
  · change (C.twistPi y w).val i j = if i = j then 1 else 0
    rw [twistPi_entry]
    have h := hm.2 j.rev i.rev ((BlockShape.coordinateBlock_reverse_rev_eq_iff _ _ _).mpr hij.symm)
    change ((y (C.unitary.bar w))⁻¹).val j.rev i.rev = _ at h
    rw [h]
    by_cases hij' : i = j
    · subst hij'
      simp
    · rw [ite_eq_right (fun h' => hij' (Fin.rev_injective h').symm), ite_eq_right hij', map_zero]

theorem twistPi_mem_piLeviUpper {y : ∀ w, GeneralLinear n (C.unitary.B w)}
    (hy : y ∈ C.piLeviUpper P) : C.twistPi y ∈ C.piLeviUpper P := by
  have hU := C.twistPi_mem_piUpper (C.piLeviUpper_le_piUpper P hy)
  refine (Subgroup.mem_pi _).mpr fun w _ => ⟨(Subgroup.mem_pi _).mp hU w trivial, ?_⟩
  have hm : (y (C.unitary.bar w))⁻¹ ∈
      (P.blocks (C.unitary.bar w)).leviSubgroup (C.unitary.B (C.unitary.bar w)) :=
    inv_mem ((Subgroup.mem_pi _).mp hy _ trivial).2
  rw [P.reverseBlocks, BlockShape.mem_leviSubgroup_iff_coordinateBlock] at hm
  refine (BlockShape.mem_leviSubgroup_iff_coordinateBlock _ _ _).mpr fun i j hij => ?_
  change (C.twistPi y w).val i j = 0
  rw [twistPi_entry]
  have h := hm j.rev i.rev (fun h' =>
    hij ((BlockShape.coordinateBlock_reverse_rev_eq_iff _ _ _).mp h').symm)
  change ((y (C.unitary.bar w))⁻¹).val j.rev i.rev = 0 at h
  rw [h, map_zero]

theorem mem_parabolic_of_mem_piUpper {y : ∀ w, GeneralLinear n (C.unitary.B w)}
    (hy : y ∈ piUpper n C.unitary.B) (w : C.unitary.W) :
    y w ∈ (P.blocks w).parabolic (C.unitary.B w) :=
  (P.blocks w).upperUnipotent_le_parabolic _ ((Subgroup.mem_pi _).mp hy w trivial)

/-- The componentwise block diagonal part of an element of `∏_w` upper unipotent. -/
def piLeviPart (y : piUpper n C.unitary.B) : ∀ w, GeneralLinear n (C.unitary.B w) := fun w =>
  (P.blocks w).leviPart (C.unitary.B w)
    ⟨(y : ∀ w, GeneralLinear n (C.unitary.B w)) w, C.mem_parabolic_of_mem_piUpper P y.2 w⟩

theorem piLeviPart_mem (y : piUpper n C.unitary.B) : C.piLeviPart P y ∈ C.piLeviUpper P :=
  (Subgroup.mem_pi _).mpr fun w _ =>
    ⟨BlockShape.leviPart_mem_upperUnipotent _ _ _ ((Subgroup.mem_pi _).mp y.2 w trivial),
      BlockShape.leviPart_mem_leviSubgroup _ _ _⟩

theorem mul_inv_piLeviPart_mem (y : piUpper n C.unitary.B) :
    (y : ∀ w, GeneralLinear n (C.unitary.B w)) * (C.piLeviPart P y)⁻¹ ∈ C.piRadical P :=
  (Subgroup.mem_pi _).mpr fun w _ => (P.blocks w).mul_inv_leviPart_mem_unipotentSubgroup
    (C.unitary.B w) ⟨(y : ∀ w, GeneralLinear n (C.unitary.B w)) w, C.mem_parabolic_of_mem_piUpper P y.2 w⟩

/-- The componentwise block diagonal part of `a m` is `m` for `a` block unipotent and `m` block
diagonal upper unipotent. -/
theorem piLeviPart_mul_eq {a m : ∀ w, GeneralLinear n (C.unitary.B w)} (ha : a ∈ C.piRadical P)
    (hm : m ∈ C.piLeviUpper P) (ham : a * m ∈ piUpper n C.unitary.B) :
    C.piLeviPart P ⟨a * m, ham⟩ = m := by
  funext w
  have ha' := (Subgroup.mem_pi _).mp ha w trivial
  have hm' := (Subgroup.mem_pi _).mp hm w trivial
  exact (P.blocks w).leviPart_mul_eq (C.unitary.B w)
    ⟨a w, (P.blocks w).upperUnipotent_le_parabolic _
      ((Subgroup.mem_pi _).mp (C.piRadical_le_piUpper P ha) w trivial)⟩
    ⟨m w, (P.blocks w).upperUnipotent_le_parabolic _ hm'.1⟩ ha' hm'.2

theorem twistPi_piLeviPart {u : C.G} (hu : u ∈ C.N) :
    C.twistPi (C.piLeviPart P ⟨C.toPi u, (C.mem_N_iff_toPi_mem_piUpper u).mp hu⟩) =
      C.piLeviPart P ⟨C.toPi u, (C.mem_N_iff_toPi_mem_piUpper u).mp hu⟩ := by
  set y : piUpper n C.unitary.B := ⟨C.toPi u, (C.mem_N_iff_toPi_mem_piUpper u).mp hu⟩
  have hfix : C.twistPi ((y : ∀ w, GeneralLinear n (C.unitary.B w)) * (C.piLeviPart P y)⁻¹ *
      C.piLeviPart P y) = (y : ∀ w, GeneralLinear n (C.unitary.B w)) * (C.piLeviPart P y)⁻¹ *
      C.piLeviPart P y := by
    rw [inv_mul_cancel_right]
    exact C.twistPi_toPi_of_mem_N hu
  exact (NormalFormFixed.fixed_of_factorization (C.piRadical_inf_piLeviUpper P) C.twistPi
    (fun x hx => C.twistPi_mem_piRadical P hx) (fun x hx => C.twistPi_mem_piLeviUpper P hx)
    (C.mul_inv_piLeviPart_mem P y) (C.piLeviPart_mem P y) hfix).2

/-- The Levi component of an element of the unipotent radical, as an element of the similitude
group of multiplier one. -/
def leviComponent (u : C.N) : C.G :=
  ⟨(MulEquiv.piUnits.symm (C.piLeviPart P ⟨C.toPi u, (C.mem_N_iff_toPi_mem_piUpper u).mp u.2⟩), 1),
    C.mem_similitudes_of_twistPi (by
      rw [inv_one, map_one, map_one, one_mul]
      exact C.twistPi_piLeviPart P u.2)⟩

theorem toPi_leviComponent (u : C.N) :
    C.toPi (C.leviComponent P u) = C.piLeviPart P ⟨C.toPi u, (C.mem_N_iff_toPi_mem_piUpper u).mp u.2⟩ :=
  MulEquiv.apply_symm_apply MulEquiv.piUnits _

theorem leviComponent_mem_N (u : C.N) : C.leviComponent P u ∈ C.N := by
  rw [C.mem_N_iff_toPi_mem_piUpper, C.toPi_leviComponent]
  exact C.piLeviUpper_le_piUpper P (C.piLeviPart_mem P _)

theorem leviComponent_mem_standardLevi (u : C.N) :
    C.leviComponent P u ∈ C.standardLevi P := by
  rw [C.mem_standardLevi_iff]
  intro w
  have h := (Subgroup.mem_pi _).mp (C.piLeviPart_mem P ⟨C.toPi u, (C.mem_N_iff_toPi_mem_piUpper u).mp u.2⟩) w
    trivial
  rw [← C.toPi_leviComponent] at h
  exact h.2

theorem mem_standardRadical_iff_toPi (g : C.G) :
    g ∈ C.standardRadical P ↔ C.toPi g ∈ C.piRadical P :=
  Iff.rfl

theorem standardRadical_le_N : C.standardRadical P ≤ C.N := fun g hg =>
  (C.mem_N_iff_toPi_mem_piUpper g).mpr (C.piRadical_le_piUpper P hg)

theorem mul_inv_leviComponent_mem_standardRadical (u : C.N) :
    (u : C.G) * (C.leviComponent P u)⁻¹ ∈ C.standardRadical P := by
  rw [mem_standardRadical_iff_toPi, map_mul, map_inv, C.toPi_leviComponent]
  exact C.mul_inv_piLeviPart_mem P ⟨C.toPi u, (C.mem_N_iff_toPi_mem_piUpper u).mp u.2⟩

theorem toPi_mem_piLeviUpper {v : C.G} (hv : v ∈ C.N ⊓ C.standardLevi P) :
    C.toPi v ∈ C.piLeviUpper P :=
  (Subgroup.mem_pi _).mpr fun w _ =>
    ⟨(Subgroup.mem_pi _).mp ((C.mem_N_iff_toPi_mem_piUpper v).mp hv.1) w trivial,
      (C.mem_standardLevi_iff P v).mp hv.2 w⟩

section Topology

theorem continuous_piLeviPart : Continuous (C.piLeviPart P) :=
  continuous_pi fun w =>
    ((P.blocks w).leviEmbeddingContinuous (C.unitary.B w)).continuous.comp
      (((P.blocks w).leviProjectionContinuous (C.unitary.B w)).continuous.comp
        (((continuous_apply w).comp continuous_subtype_val).subtype_mk _))

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- The Levi component of `a v` is `v` for `a` in the unipotent radical of the standard parabolic
and `v` in the unipotent radical of the standard Levi subgroup. -/
theorem leviComponent_mul_eq {a v : C.G} (ha : a ∈ C.standardRadical P)
    (hv : v ∈ C.N ⊓ C.standardLevi P) (hav : a * v ∈ C.N) :
    C.leviComponent P ⟨a * v, hav⟩ = v := by
  apply C.toPi_injective
  rw [C.toPi_leviComponent]
  have hy : (⟨C.toPi (a * v), (C.mem_N_iff_toPi_mem_piUpper _).mp hav⟩ : piUpper n C.unitary.B) =
      ⟨C.toPi a * C.toPi v, by rw [← map_mul]; exact (C.mem_N_iff_toPi_mem_piUpper _).mp hav⟩ :=
    Subtype.ext (map_mul _ _ _)
  rw [hy]
  exact C.piLeviPart_mul_eq P ha (C.toPi_mem_piLeviUpper P hv) _

theorem continuous_leviComponent : Continuous (C.leviComponent P) := by
  rw [C.isClosedEmbedding_toPi.isEmbedding.continuous_iff]
  have h : (C.toPi ∘ C.leviComponent P) =
      fun u : C.N => C.piLeviPart P ⟨C.toPi u, (C.mem_N_iff_toPi_mem_piUpper u).mp u.2⟩ :=
    funext (C.toPi_leviComponent P)
  rw [h]
  exact (C.continuous_piLeviPart P).comp
    ((C.isClosedEmbedding_toPi.continuous.comp continuous_subtype_val).subtype_mk _)

/-- The product decomposition `N = N_P (N ∩ M_P)` of the upper unipotent radical, along the
unipotent radical `N_P` of a standard parabolic subgroup and the upper unipotent radical of its
standard Levi subgroup `M_P`. -/
def radicalComplementEquiv : C.standardRadical P × ↥(C.N ⊓ C.standardLevi P) ≃ₜ C.N where
  toFun p := ⟨p.1 * (p.2 : C.G)⁻¹,
    mul_mem (C.standardRadical_le_N P p.1.2) (inv_mem (Subgroup.mem_inf.mp p.2.2).1)⟩
  invFun u := (⟨u * (C.leviComponent P u)⁻¹, C.mul_inv_leviComponent_mem_standardRadical P u⟩,
    ⟨(C.leviComponent P u)⁻¹, Subgroup.mem_inf.mpr ⟨inv_mem (C.leviComponent_mem_N P u),
      inv_mem (C.leviComponent_mem_standardLevi P u)⟩⟩)
  left_inv p := by
    have hm := C.leviComponent_mul_eq P p.1.2 (inv_mem p.2.2)
      (mul_mem (C.standardRadical_le_N P p.1.2) (inv_mem (Subgroup.mem_inf.mp p.2.2).1))
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (p.1 : C.G) * (p.2 : C.G)⁻¹ * (C.leviComponent P _)⁻¹ = p.1
      rw [hm, inv_inv, inv_mul_cancel_right]
    · change (C.leviComponent P _)⁻¹ = (p.2 : C.G)
      rw [hm, inv_inv]
  right_inv u := Subtype.ext (by
    change (u : C.G) * (C.leviComponent P u)⁻¹ * ((C.leviComponent P u)⁻¹)⁻¹ = u
    rw [inv_inv, inv_mul_cancel_right])
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd).inv).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.mul (C.continuous_leviComponent P).inv).subtype_mk _).prodMk
      ((C.continuous_leviComponent P).inv.subtype_mk _)

/-- The unipotent radical of a standard parabolic subgroup is a complement of its standard Levi
subgroup in the upper unipotent radical. -/
def radicalComplement : C.principalSeriesBorel.RadicalComplement (C.standardLevi P) where
  A := C.standardRadical P
  isClosed := C.isClosed_standardRadical P
  le_radical := C.standardRadical_le_N P
  le_normalizer := C.standardLevi_le_normalizer P
  equiv := C.radicalComplementEquiv P
  equiv_apply _ := rfl

/-- The upper unipotent radical is the product of the unipotent radical of the standard Levi
subgroup and elements normalized into it by the standard Levi subgroup. -/
theorem standardLevi_unipotentDecomposition :
    (C.principalSeriesBorel.restrictEmbedding (C.standardLevi P) (C.isClosed_standardLevi P)
      (C.torus_le_standardLevi P)).UnipotentDecomposition :=
  (C.radicalComplement P).unipotentDecomposition _ _

/-- The ratio of the half moduli of the similitude group and of a standard Levi subgroup is
invariant under the Weyl group of the standard Levi subgroup. -/
theorem standardLevi_halfModulusRatio_torusAction (h2 : IsUnit (2 : S))
    (w : (C.standardLeviPrincipalSeriesBorel P).W)
    (t : (C.standardLeviPrincipalSeriesBorel P).borel.M) :
    (C.principalSeriesBorel.restrictEmbedding (C.standardLevi P) (C.isClosed_standardLevi P)
      (C.torus_le_standardLevi P)).halfModulusRatio
        (Langlands.Group.RelativeWeyl.torusAction _ w t) =
      (C.principalSeriesBorel.restrictEmbedding (C.standardLevi P) (C.isClosed_standardLevi P)
        (C.torus_le_standardLevi P)).halfModulusRatio t :=
  (C.radicalComplement P).halfModulusRatio_torusAction _ _
    (Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ _
      (C.principalSeriesBorel_isLimitOfCompactSubgroups h2)) w t

section LeviInLevi

variable {P} {P' : StandardLeviShape C.unitary}

/-- The inclusion of a standard Levi subgroup into a larger one, as an embedding of the
principal-series Borel data. -/
def standardLeviEmbedding (hle : C.standardLevi P' ≤ C.standardLevi P) :
    (C.standardLeviPrincipalSeriesBorel P').BorelEmbedding
      (C.standardLeviPrincipalSeriesBorel P) where
  hom := Subgroup.inclusion hle
  continuous_hom := continuous_subtype_val.subtype_mk _
  torusEquiv :=
    { toFun t := ⟨Subgroup.inclusion hle t, t.2⟩
      invFun t := ⟨⟨(t : C.standardLevi P), C.torus_le_standardLevi P' t.2⟩, t.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl }
  torusEquiv_apply _ := rfl
  map_unipotent _ h := h
  map_level _ h := h

/-- The upper unipotent radical of a standard Levi subgroup decomposes along a smaller standard
Levi subgroup. -/
theorem standardLeviEmbedding_unipotentDecomposition
    (hle : C.standardLevi P' ≤ C.standardLevi P) :
    (C.standardLeviEmbedding hle).UnipotentDecomposition := by
  intro u
  have huN : ((u : C.standardLevi P) : C.G) ∈ C.N := u.2
  set v := C.leviComponent P' ⟨((u : C.standardLevi P) : C.G), huN⟩ with hv
  have hvL : v ∈ C.standardLevi P' := C.leviComponent_mem_standardLevi P' _
  have hrad : v⁻¹ * ((u : C.standardLevi P) : C.G) ∈ C.standardRadical P' := by
    have h1 := C.mul_inv_leviComponent_mem_standardRadical P' ⟨_, huN⟩
    have h2 := (Subgroup.mem_normalizer_iff.mp (C.standardLevi_le_normalizer P' (inv_mem hvL))
      _).mp h1
    rwa [inv_inv, ← hv, mul_assoc, inv_mul_cancel_right] at h2
  refine ⟨⟨v, hvL⟩, ⟨v⁻¹ * ((u : C.standardLevi P) : C.G),
    mul_mem (inv_mem (hle hvL)) (u : C.standardLevi P).2⟩, ?_, C.leviComponent_mem_N P' _, ?_⟩
  · exact Subtype.ext (mul_inv_cancel_left v _).symm
  · intro x
    have h := (Subgroup.mem_normalizer_iff.mp (C.standardLevi_le_normalizer P' x.2) _).mp hrad
    exact C.standardRadical_le_N P' h

theorem standardLeviEmbedding_halfModulusRatio (hle : C.standardLevi P' ≤ C.standardLevi P)
    (t : (C.standardLeviPrincipalSeriesBorel P').borel.M) :
    (C.standardLeviEmbedding hle).halfModulusRatio t =
      (C.principalSeriesBorel.restrictEmbedding (C.standardLevi P') (C.isClosed_standardLevi P')
        (C.torus_le_standardLevi P')).halfModulusRatio t *
      ((C.principalSeriesBorel.restrictEmbedding (C.standardLevi P) (C.isClosed_standardLevi P)
        (C.torus_le_standardLevi P)).halfModulusRatio
          ((C.standardLeviEmbedding hle).torusEquiv t))⁻¹ := by
  have hcomm : ∀ a b c : ℂˣ, c * b⁻¹ = a * b⁻¹ * (a * c⁻¹)⁻¹ := fun a b c => by
    rw [mul_inv_rev, inv_inv, mul_comm (a * b⁻¹), mul_assoc, inv_mul_cancel_left]
  simp only [PrincipalSeries.BorelData.BorelEmbedding.halfModulusRatio, MonoidHom.mul_apply,
    MonoidHom.comp_apply, MonoidHom.inv_apply, MulEquiv.coe_toMonoidHom]
  exact hcomm _ _ _

/-- The ratio of the half moduli of two nested standard Levi subgroups is invariant under the
Weyl group of the smaller one. -/
theorem standardLeviEmbedding_halfModulusRatio_torusAction (h2 : IsUnit (2 : S))
    (hle : C.standardLevi P' ≤ C.standardLevi P) (w : (C.standardLeviPrincipalSeriesBorel P').W)
    (t : (C.standardLeviPrincipalSeriesBorel P').borel.M) :
    (C.standardLeviEmbedding hle).halfModulusRatio
        (Langlands.Group.RelativeWeyl.torusAction _ w t) =
      (C.standardLeviEmbedding hle).halfModulusRatio t := by
  have hP := C.standardLevi_halfModulusRatio_torusAction P h2
    ((C.standardLeviEmbedding hle).weylMap w) ((C.standardLeviEmbedding hle).torusEquiv t)
  have hP' := C.standardLevi_halfModulusRatio_torusAction P' h2 w t
  rw [C.standardLeviEmbedding_halfModulusRatio hle, C.standardLeviEmbedding_halfModulusRatio hle,
    (C.standardLeviEmbedding hle).torusEquiv_torusAction]
  exact congrArg₂ (fun a b => a * b⁻¹) hP' hP

end LeviInLevi

end Topology

end SimilitudeModel

end Langlands.BaseChange.Unitary
