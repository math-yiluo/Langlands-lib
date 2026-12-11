import Langlands.Representation.RealReductive.CartanLeviCoverWeyl
import Langlands.Representation.RealReductive.EllipticCartanPhase
import Langlands.Representation.RealReductive.InducedCharacterFullLeviTrace

/-! # The elliptic Cartan cover of a parabolic with central split part -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Classical RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (hLie : ZeroLeviLieAlgebraStatement.{u, v})

include h𝔥 hSplit in
/-- The attaching Cartan is elliptic when the parabolic split part is central. -/
theorem isEllipticCartan_of_splitLiePart_eq
    (hP : P.splitLiePart.toSubmodule = R.lieSplitComponent) : R.IsEllipticCartan 𝔥 := by
  refine ⟨h𝔥, ?_⟩
  have he : P.splitLiePart.toSubmodule = 𝔥.toSubmodule ⊓ R.pSpace := by
    ext X
    change (X : 𝔸) ∈ P.splitPart ↔ X ∈ 𝔥.toSubmodule ⊓ R.pSpace
    rw [hSplit, Submodule.mem_map]
    exact ⟨fun ⟨Y, hY, hYX⟩ => Subtype.ext hYX ▸ hY, fun hX => ⟨X, hX, rfl⟩⟩
  rw [splitRank, ← he, hP, Nat.sub_self]

variable (hI : R.IsInnerType) (hEll : R.IsEllipticCartan 𝔥) {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}
  (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)

local notation "M" => P.zeroLevi
local notation "𝔟" => P.zeroLeviCartan hLie 𝔥
local notation "Ψ" => P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ
local notation "ΦI" => Φ.filter (R.IsImaginaryCartanRoot 𝔥)

include hEll hΦ in
private theorem filter_imaginary_eq : ΦI = Φ :=
  Finset.filter_eq_self.mpr fun α hα => hEll.isImaginaryCartanRoot ((hΦ.1 α).mpr (Or.inl hα))

private def ellipticCompactCoverEquiv (S Q : Finset (𝔥 →ₗ[ℝ] ℂ)) (hSQ : S = Q) :
    R.rhoCoverCompactPart 𝔥 S ≃ₜ* R.rhoCover 𝔥 Q := by
  subst Q
  have h (x : R.rhoCover 𝔥 S) : x ∈ R.rhoCoverCompactPart 𝔥 S := by
    change (x.val.1 : R.zeroGroup) ∈ R.cartanCompactPart 𝔥
    rw [← cartanSubgroup_eq_cartanCompactPart_of_isEllipticCartan hI hEll]
    exact x.val.1.property
  exact
    { toFun := Subtype.val
      invFun := fun x => ⟨x, h x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }

private theorem ellipticCompactCoverEquiv_val (S Q : Finset (𝔥 →ₗ[ℝ] ℂ)) (hSQ : S = Q)
    (x : R.rhoCoverCompactPart 𝔥 S) :
    (ellipticCompactCoverEquiv hI hEll S Q hSQ x).val = x.val.val := by
  subst Q
  rfl

local notation "k" => Classical.choose (P.exists_zeroLeviCartanRhoCover_equiv hLie h𝔥 hSplit Φ)

/-- For an elliptic Cartan, the compact zero-Levi cover identifies with the entire ambient cover. -/
def centralLeviCartanCoverEquiv : (M).rhoCover 𝔟 Ψ ≃ₜ* R.rhoCover 𝔥 Φ :=
  (k).trans (ellipticCompactCoverEquiv hI hEll ΦI Φ (filter_imaginary_eq hEll hΦ))

local notation "E" => P.centralLeviCartanCoverEquiv h𝔥 hSplit hLie hI hEll hΦ

private theorem centralLeviCartanCoverEquiv_val (x : (M).rhoCover 𝔟 Ψ) :
    (E x).val = (k x).val.val :=
  ellipticCompactCoverEquiv_val hI hEll ΦI Φ (filter_imaginary_eq hEll hΦ) (k x)

theorem centralLeviCartanCoverEquiv_coe (x : (M).rhoCover 𝔟 Ψ) :
    ((E x).val.1 : G) = (x.val.1 : G) ∧ (E x).val.2 = x.val.2 := by
  rw [P.centralLeviCartanCoverEquiv_val h𝔥 hSplit hLie hI hEll hΦ]
  obtain ⟨hBase, hLift⟩ := (P.exists_zeroLeviCartanRhoCover_equiv hLie h𝔥 hSplit Φ).choose_spec x
  exact ⟨hBase.symm, hLift.symm⟩

variable (hP : P.leviSubgroup = ⊤)

local notation "e" => P.fullLeviSliceEquiv hP
local notation "H" => R.cartanSubgroup 𝔥
local notation "H₀" => RealReductiveGroup.cartanSubgroup M 𝔟
local notation "NG" => Subgroup.normalizer (H : Set R.zeroGroup)
local notation "NM" => Subgroup.normalizer (H₀ : Set (RealReductiveGroup.zeroGroup M))

include h𝔥 hSplit hI hEll in
private theorem centralLeviCartan_mem_iff (g : R.zeroGroup) : e g ∈ H₀ ↔ g ∈ H := by
  obtain ⟨j, hj⟩ := P.exists_zeroLeviCartanGroup_equiv hLie h𝔥 hSplit
  have hH := cartanSubgroup_eq_cartanCompactPart_of_isEllipticCartan hI hEll
  constructor
  · intro hm
    let m : H₀ := ⟨e g, hm⟩
    have he : (j m : R.zeroGroup) = g := Subtype.ext (hj m).symm
    rw [hH, ← he]
    exact (j m).property
  · intro hg
    let b : R.cartanCompactPart 𝔥 := ⟨g, hH ▸ hg⟩
    let m := j.symm b
    have he : (m : (M).zeroGroup) = e g := by
      apply Subtype.ext
      apply Subtype.ext
      change (m : G) = (g : G)
      rw [hj m, show j m = b from j.apply_symm_apply b]
    exact he ▸ m.property

include h𝔥 hSplit hI hEll in
private theorem centralLeviCartan_map : (H).map (e).toMulEquiv.toMonoidHom = H₀ :=
  Subgroup.ext fun m => by
    rw [Subgroup.mem_map_equiv, ← P.centralLeviCartan_mem_iff h𝔥 hSplit hLie hI hEll hP]
    exact Iff.of_eq (congrArg (· ∈ H₀) ((e).apply_symm_apply m))

/-- The ambient normalizer identifies with the compact Cartan normalizer in the full zero Levi. -/
def centralLeviCartanNormalizerEquiv : NG ≃* NM :=
  ((e).toMulEquiv.subgroupMap NG).trans (MulEquiv.subgroupCongr
    ((Subgroup.map_equiv_normalizer_eq H (e).toMulEquiv).trans
      (congrArg (fun K : Subgroup (M).zeroGroup => Subgroup.normalizer (K : Set (M).zeroGroup))
        (P.centralLeviCartan_map h𝔥 hSplit hLie hI hEll hP))))

local notation "N" => P.centralLeviCartanNormalizerEquiv h𝔥 hSplit hLie hI hEll hP

@[simp] theorem coe_centralLeviCartanNormalizerEquiv (n : NG) :
    ((N n : NM) : (M).zeroGroup) = e (n : R.zeroGroup) := rfl

/-- The normalizer identification induces an equivalence of the two Weyl groups. -/
def centralLeviCartanWeylGroupEquiv : R.cartanWeylGroup 𝔥 ≃* (M).cartanWeylGroup 𝔟 :=
  QuotientGroup.congr ((H).subgroupOf NG) ((H₀).subgroupOf NM) (N) (by
    ext m
    simp only [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf]
    have he := P.centralLeviCartan_mem_iff h𝔥 hSplit hLie hI hEll hP ((N).symm m : R.zeroGroup)
    change e ((N).symm m : R.zeroGroup) ∈ H₀ ↔ _ at he
    rw [← P.coe_centralLeviCartanNormalizerEquiv h𝔥 hSplit hLie hI hEll hP,
      MulEquiv.apply_symm_apply] at he
    exact he.symm)

@[simp] theorem centralLeviCartanWeylGroupEquiv_mk (n : NG) :
    P.centralLeviCartanWeylGroupEquiv h𝔥 hSplit hLie hI hEll hP (n : R.cartanWeylGroup 𝔥) =
      (N n : (M).cartanWeylGroup 𝔟) := rfl

variable (hM : P.zeroLevi.IsInnerType)

local notation "h𝔟" => IsCompactCartan.isThetaStableCartan M
  (P.zeroLeviCartan_isCompactCartan hLie h𝔥 hSplit)
local notation "hΨ" => P.zeroLeviPositiveSystem_isCartanPositiveSystem hLie h𝔥 hSplit hΦ
local notation "liftN" => P.zeroLeviCartanNormalizer hLie h𝔥 hSplit hM hI

include h𝔥 hSplit hM in
private theorem centralLeviCartanNormalizerEquiv_lift (n : NM) : liftN n = (N).symm n :=
  Subtype.ext (Subtype.ext rfl)

include hΦ in
/-- Corresponding normalizer elements have the same imaginary signature. -/
theorem centralLeviImaginarySignature_eq (n : NM) :
    (M).imaginarySignature 𝔟 Ψ ((Ψ).image ((M).normalizerTransport hM h𝔟 n)) =
      R.imaginarySignature 𝔥 Φ (Φ.image (R.normalizerTransport hI h𝔥 ((N).symm n))) := by
  have hs := P.zeroLeviImaginarySignature_eq hLie h𝔥 hSplit hM hI hΦ n
  rw [P.centralLeviCartanNormalizerEquiv_lift h𝔥 hSplit hLie hI hEll hP hM n,
    filter_imaginary_eq hEll hΦ] at hs
  exact hs

include hM in
/-- The compact Levi and ambient Weyl lifts agree on corresponding cover elements. -/
theorem centralLeviCartanCoverEquiv_rhoCoverWeylHom (n : NM) (x : (M).rhoCover 𝔟 Ψ) :
    E (rhoCoverWeylHom hM h𝔟 hΨ n x) = rhoCoverWeylHom hI h𝔥 hΦ ((N).symm n) (E x) := by
  have hw := P.imaginaryRhoCoverWeylHom_zeroLeviCartanRhoCover hLie h𝔥 hSplit hM hI hΦ k
    (P.exists_zeroLeviCartanRhoCover_equiv hLie h𝔥 hSplit Φ).choose_spec n x
  have hh := congrArg Subtype.val hw
  apply Subtype.ext
  rw [P.centralLeviCartanCoverEquiv_val h𝔥 hSplit hLie hI hEll hΦ,
    coe_rhoCoverWeylHom, P.centralLeviCartanCoverEquiv_val h𝔥 hSplit hLie hI hEll hΦ]
  rw [coe_imaginaryRhoCoverWeylHom,
    P.centralLeviCartanNormalizerEquiv_lift h𝔥 hSplit hLie hI hEll hP hM n] at hh
  change R.weylConjHom 𝔥 ((N).symm n) ΦI ((ΦI).image (R.normalizerTransport hI h𝔥 ((N).symm n)))
    (k x).val.val = _ at hh
  exact hh.symm.trans (congrArg (fun S =>
    R.weylConjHom 𝔥 ((N).symm n) S (S.image (R.normalizerTransport hI h𝔥 ((N).symm n))) (k x).val.val)
    (filter_imaginary_eq hEll hΦ))

/-- The denominators agree under the elliptic cover identification. -/
theorem centralLeviWeylDenominator_eq (x : (M).rhoCover 𝔟 Ψ) :
    (M).weylDenominator 𝔟 Ψ x = R.weylDenominator 𝔥 Φ (E x) := by
  have hd := P.zeroLeviWeylDenominator_eq hLie h𝔥 hSplit Φ x (k x).val
    ((P.exists_zeroLeviCartanRhoCover_equiv hLie h𝔥 hSplit Φ).choose_spec x).1
    ((P.exists_zeroLeviCartanRhoCover_equiv hLie h𝔥 hSplit Φ).choose_spec x).2
  simp only [weylDenominator, P.centralLeviCartanCoverEquiv_val h𝔥 hSplit hLie hI hEll hΦ]
  simpa only [weylDenominator, filter_imaginary_eq hEll hΦ] using hd

end Langlands.RealReductive.ParabolicPair
